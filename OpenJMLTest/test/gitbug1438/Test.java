// A loop without a loop frame that calls a library method without specs (#1438): this crashed.
// If StampedLock gets specs, use another method without specs.
import java.util.concurrent.locks.StampedLock;

public class Test {
  static void forLoop(StampedLock lock) {
    for (int i = 0; i < 3; i++) { lock.asWriteLock(); }
  }
  static void whileLoop(StampedLock lock) {
    while (true) { lock.asWriteLock(); }
  }
  static void enhancedLoop(StampedLock lock, int[] a) {
    for (int k: a) { lock.asWriteLock(); }
  }
}
