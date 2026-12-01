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
    {"VerificationCache (VC cache)", "stainless.verification.VerificationCache"},
    {"Canonization", "stainless.utils.Canonization"},
    {"stainless Serializer", "stainless.utils.Serializ"},
    {"inox Serializer", "inox.utils.Serializ"},
    {"MessageDigest", "java.security.MessageDigest"},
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
    Map<String, Long> monitorMs = new HashMap<>();
    double cpuMachine = 0, cpuJvm = 0; long cpuN = 0;
    Duration gc = Duration.ZERO; long gcN = 0;
    Map<String, Long> alloc = new HashMap<>(), owner = new HashMap<>(), hashOwner = new HashMap<>(), allocOwner = new HashMap<>();
    long hashSamples = 0;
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
            String own = firstOwn(fs);
            owner.merge(own, 1L, Long::sum);
            if (leaf.startsWith("scala.runtime.Statics.anyHash") || leaf.startsWith("scala.runtime.BoxesRunTime.equals")
                || leaf.startsWith("scala.util.hashing.") || leaf.endsWith(".hashCode") || leaf.endsWith(".equals")) {
              hashSamples++;
              hashOwner.merge(own, 1L, Long::sum);
            }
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
          case "jdk.JavaMonitorEnter", "jdk.ThreadPark" -> {
            RecordedStackTrace mst = e.getStackTrace();
            String where = (mst == null || mst.getFrames().isEmpty()) ? "?" : firstOwn(mst.getFrames());
            monitorMs.merge(t.substring(4) + " " + where, e.getDuration().toMillis(), Long::sum);
          }
          case "jdk.CPULoad" -> { cpuMachine += e.getFloat("machineTotal"); cpuJvm += e.getFloat("jvmUser") + e.getFloat("jvmSystem"); cpuN++; }
          case "jdk.GarbageCollection" -> { gc = gc.plus(e.getDuration("sumOfPauses")); gcN++; }
          case "jdk.ObjectAllocationSample" -> {
            var c = e.getClass("objectClass");
            if (c != null) alloc.merge(c.getName(), e.getLong("weight"), Long::sum);
            RecordedStackTrace ast = e.getStackTrace();
            if (ast != null && !ast.getFrames().isEmpty()) allocOwner.merge(firstOwn(ast.getFrames()), e.getLong("weight"), Long::sum);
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
    System.out.printf("#### Blocked time (monitor enter and park events over the threshold, seconds, by first Stainless/Inox caller)%n%n| | s |%n|---|---:|%n");
    monitorMs.entrySet().stream().sorted(Map.Entry.<String, Long>comparingByValue().reversed()).limit(25)
      .forEach(en -> System.out.printf("| `%s` | %.1f |%n", en.getKey(), en.getValue() / 1000.0));
    System.out.println();
    table("Time by the first Stainless/Inox/Princess method from the leaf (library code charged to its caller)", owner, n, 60);
    System.out.printf("Hashing and equality (anyHash, equals, hashCode leaves): %.1f%% of samples%n%n", 100.0 * hashSamples / n);
    table("Hashing and equality by their first Stainless/Inox caller (share of all samples)", hashOwner, n, 30);
    long allocAll = allocOwner.values().stream().mapToLong(Long::longValue).sum();
    table("Allocation by the first Stainless/Inox/Princess method (share of allocated bytes)", allocOwner, Math.max(allocAll, 1), 30);
    long allocTotal = alloc.values().stream().mapToLong(Long::longValue).sum();
    System.out.printf("#### Allocation (sampled weight, %.1f GB in total)%n%n| class | GB |%n|---|---:|%n", allocTotal / 1e9);
    alloc.entrySet().stream().sorted(Map.Entry.<String, Long>comparingByValue().reversed()).limit(15)
      .forEach(en -> System.out.printf("| `%s` | %.2f |%n", en.getKey(), en.getValue() / 1e9));
    System.out.println();
  }

  static String firstOwn(List<RecordedFrame> fs) {
    for (RecordedFrame f : fs) {
      String cls = f.getMethod().getType().getName();
      if ((cls.startsWith("stainless.") || cls.startsWith("inox.") || cls.startsWith("ap.") || cls.startsWith("dotty.") || cls.startsWith("smtlib."))
          && !cls.contains("$$Lambda")) return name(f);
    }
    return "(other) " + name(fs.get(0));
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
