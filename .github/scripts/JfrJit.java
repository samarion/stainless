import jdk.jfr.consumer.*;
import java.nio.file.*;
import java.util.*;
public class JfrJit {
  public static void main(String[] a) throws Exception {
    Map<String, double[]> m = new HashMap<>(); long n = 0; double tot = 0;
    Map<String, double[]> byType = new HashMap<>(); RecordedEvent lastStats = null;
    try (RecordingFile rf = new RecordingFile(Path.of(a[0]))) {
      while (rf.hasMoreEvents()) {
        RecordedEvent e = rf.readEvent();
        String t = e.getEventType().getName();
        if (t.equals("jdk.CompilerStatistics") ) { lastStats = e; continue; }
        if (!t.equals("jdk.Compilation")) continue;
        n++;
        double d = e.getDuration().toNanos() / 1e9; tot += d;
        RecordedMethod me = e.getValue("method");
        String cls = me.getType().getName();
        String pkg = cls.replaceAll("\\.[^.]*$", "");
        String key = pkg.startsWith("dotty") ? "dotty" : pkg;
        m.computeIfAbsent(key, k -> new double[2]); m.get(key)[0] += d; m.get(key)[1]++;
        String lvl = "tier" + e.getValue("compileLevel");
        byType.computeIfAbsent(lvl, k -> new double[2]); byType.get(lvl)[0] += d; byType.get(lvl)[1]++;
      }
    }
    if (lastStats != null) System.out.printf("JIT: %d compilations, %d OSR, %s total compile time, %s of nmethods%n", lastStats.getLong("compileCount"), lastStats.getLong("osrCompileCount"), lastStats.getDuration("totalTimeSpent"), lastStats.getLong("nmethodsSize") / 1000000 + " MB");
    System.out.printf("compilations (recorded): %d, %.0f s%n", n, tot);
    byType.forEach((k,v)->System.out.printf("  %s: %.0f s, %d%n", k, v[0], (long)v[1]));
    m.entrySet().stream().sorted((x,y)->Double.compare(y.getValue()[0],x.getValue()[0])).limit(15).forEach(en -> System.out.printf("%7.0f s %6d  %s%n", en.getValue()[0], (long)en.getValue()[1], en.getKey()));
  }
}
