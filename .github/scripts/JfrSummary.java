// Probe only: summarizes a JFR recording of the tests (java JfrSummary.java FILE.jfr)
import java.nio.file.*;
import java.time.Duration;
import java.util.*;
import java.util.stream.*;
import jdk.jfr.consumer.*;

public class JfrSummary {
  // Areas, by the prefix of the class of a frame; a sample counts for every area on its stack
  static final String[][] AREAS = {
    {"dotty frontend (dotty.tools)", "dotty.tools."},
    {"stainless.frontend", "stainless.frontend."},
    {"stainless.extraction", "stainless.extraction."},
    {"stainless.verification", "stainless.verification."},
    {"stainless.termination", "stainless.termination."},
    {"stainless.equivchk", "stainless.equivchk."},
    {"stainless.genc", "stainless.genc."},
    {"stainless.evaluators", "stainless.evaluators."},
    {"inox.solvers.unrolling", "inox.solvers.unrolling."},
    {"inox.solvers.smtlib", "inox.solvers.smtlib."},
    {"inox.solvers (other)", "inox.solvers."},
    {"inox.evaluators", "inox.evaluators."},
    {"inox.transformers", "inox.transformers."},
    {"inox.ast", "inox.ast."},
    {"inox.utils", "inox.utils."},
    {"princess (ap.)", "ap."},
    {"smtlib parser/printer (smtlib.)", "smtlib."},
    {"scalatest", "org.scalatest."},
    {"sbt", "sbt."},
  };

  public static void main(String[] args) throws Exception {
    Path file = Path.of(args[0]);
    long samples = 0, native_ = 0;
    Map<String, Long> area = new HashMap<>(), self = new HashMap<>(), selfPkg = new HashMap<>(), incl = new HashMap<>();
    Map<String, Long> threads = new HashMap<>();
    double cpuMachine = 0, cpuJvm = 0; long cpuN = 0;
    Duration gc = Duration.ZERO; long gcN = 0;
    Map<String, Long> alloc = new HashMap<>();
    try (RecordingFile rf = new RecordingFile(file)) {
      while (rf.hasMoreEvents()) {
        RecordedEvent e = rf.readEvent();
        String t = e.getEventType().getName();
        switch (t) {
          case "jdk.ExecutionSample" -> {
            samples++;
            RecordedStackTrace st = e.getStackTrace();
            if (st == null) continue;
            List<RecordedFrame> fs = st.getFrames();
            if (fs.isEmpty()) continue;
            RecordedThread th = e.getThread("sampledThread");
            if (th != null) threads.merge(String.valueOf(th.getJavaName()).replaceAll("\\d+", "N"), 1L, Long::sum);
            String leaf = name(fs.get(0));
            self.merge(leaf, 1L, Long::sum);
            selfPkg.merge(pkg(fs.get(0)), 1L, Long::sum);
            Set<String> seenA = new HashSet<>(), seenM = new HashSet<>();
            for (RecordedFrame f : fs) {
              String cls = f.getMethod().getType().getName();
              for (String[] a : AREAS) if (cls.startsWith(a[1]) && seenA.add(a[0])) area.merge(a[0], 1L, Long::sum);
              if (cls.startsWith("stainless.") || cls.startsWith("inox.") || cls.startsWith("ap.")) {
                String m = name(f);
                if (seenM.add(m)) incl.merge(m, 1L, Long::sum);
              }
            }
          }
          case "jdk.NativeMethodSample" -> native_++;
          case "jdk.CPULoad" -> { cpuMachine += e.getFloat("machineTotal"); cpuJvm += e.getFloat("jvmUser") + e.getFloat("jvmSystem"); cpuN++; }
          case "jdk.GarbageCollection" -> { gc = gc.plus(e.getDuration("sumOfPauses")); gcN++; }
          case "jdk.ObjectAllocationSample" -> {
            var c = e.getClass("objectClass");
            if (c != null) alloc.merge(c.getName(), e.getLong("weight"), Long::sum);
          }
          default -> {}
        }
      }
    }
    final long n = Math.max(samples, 1);
    System.out.printf("### Profile of %s%n%n", file.getFileName());
    System.out.printf("%d execution samples, %d native-method samples (threads blocked in native code, e.g. reading a solver's output)%n%n", samples, native_);
    if (cpuN > 0) System.out.printf("CPU load: machine %.0f%%, this JVM %.0f%% (averages of %d readings)%n%n", 100 * cpuMachine / cpuN, 100 * cpuJvm / cpuN, cpuN);
    System.out.printf("GC: %d collections, %.1f s of pauses%n%n", gcN, gc.toMillis() / 1000.0);
    table("Areas (share of samples with the area on the stack)", area, n, 30);
    table("Leaf packages (self time)", selfPkg, n, 25);
    table("Leaf methods (self time)", self, n, 30);
    table("Inclusive methods of Stainless, Inox and Princess", incl, n, 50);
    table("Sampled threads", threads, n, 10);
    long allocTotal = alloc.values().stream().mapToLong(Long::longValue).sum();
    System.out.printf("#### Allocation (sampled weight, %.1f GB in total)%n%n| class | GB |%n|---|---:|%n", allocTotal / 1e9);
    alloc.entrySet().stream().sorted(Map.Entry.<String, Long>comparingByValue().reversed()).limit(15)
      .forEach(en -> System.out.printf("| `%s` | %.2f |%n", en.getKey(), en.getValue() / 1e9));
    System.out.println();
  }

  static String name(RecordedFrame f) { return f.getMethod().getType().getName() + "." + f.getMethod().getName(); }
  static String pkg(RecordedFrame f) {
    String[] p = f.getMethod().getType().getName().split("\\.");
    return String.join(".", Arrays.copyOf(p, Math.min(3, Math.max(1, p.length - 1))));
  }
  static void table(String title, Map<String, Long> m, long n, int k) {
    System.out.printf("#### %s%n%n| | share |%n|---|---:|%n", title);
    m.entrySet().stream().sorted(Map.Entry.<String, Long>comparingByValue().reversed()).limit(k)
      .forEach(e -> System.out.printf("| `%s` | %.1f%% |%n", e.getKey().replace("|", "\\|"), 100.0 * e.getValue() / n));
    System.out.println();
  }
}
