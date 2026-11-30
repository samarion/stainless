import jdk.jfr.consumer.*;
import java.nio.file.*;
// JVM CPU seconds from jdk.CPULoad events (jvmUser + jvmSystem, fractions of all cores)
public class JfrCpu {
  public static void main(String[] a) throws Exception {
    int ncpu = Runtime.getRuntime().availableProcessors();
    double cpu = 0; java.time.Instant prev = null;
    try (RecordingFile rf = new RecordingFile(Path.of(a[0]))) {
      while (rf.hasMoreEvents()) {
        RecordedEvent e = rf.readEvent();
        if (!e.getEventType().getName().equals("jdk.CPULoad")) continue;
        java.time.Instant t = e.getStartTime();
        if (prev != null) cpu += (e.getFloat("jvmUser") + e.getFloat("jvmSystem")) * ncpu * java.time.Duration.between(prev, t).toMillis() / 1000.0;
        prev = t;
      }
    }
    System.out.printf("JVM CPU: %.0f s%n", cpu);
  }
}
