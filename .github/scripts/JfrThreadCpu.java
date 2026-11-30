import jdk.jfr.consumer.*;
import java.nio.file.*;
import java.util.*;
// CPU seconds by thread group from jdk.ThreadCPULoad (fractions of one core... per period)
public class JfrThreadCpu {
  public static void main(String[] a) throws Exception {
    Map<String, Double> m = new TreeMap<>(); Map<Long, java.time.Instant> last = new HashMap<>();
    int ncpu = Runtime.getRuntime().availableProcessors();
    try (RecordingFile rf = new RecordingFile(Path.of(a[0]))) {
      while (rf.hasMoreEvents()) {
        RecordedEvent e = rf.readEvent();
        if (!e.getEventType().getName().equals("jdk.ThreadCPULoad")) continue;
        RecordedThread th = e.getThread(); if (th == null) continue;
        long id = th.getId(); java.time.Instant t = e.getStartTime();
        java.time.Instant p = last.put(id, t); if (p == null) continue;
        double s = (e.getFloat("user") + e.getFloat("system")) * ncpu * java.time.Duration.between(p, t).toMillis() / 1000.0;
        String n = th.getOSName() == null ? "?" : th.getOSName().replaceAll("[0-9]+", "N");
        m.merge(n, s, Double::sum);
      }
    }
    m.entrySet().stream().sorted((x,y)->Double.compare(y.getValue(),x.getValue())).limit(15).forEach(en -> System.out.printf("%7.0f s  %s%n", en.getValue(), en.getKey()));
  }
}
