// A loop without a loop frame that calls a library method without specs (#1438): this crashed.
// If java.util.logging.Handler gets specs, use another method without specs.
import java.util.logging.Handler;

public class Test {
  static void forLoop(Handler handler) {
    for (int i = 0; i < 3; i++) { handler.flush(); }
  }
  static void whileLoop(Handler handler) {
    while (true) { handler.flush(); }
  }
  static void enhancedLoop(Handler handler, int[] a) {
    for (int k: a) { handler.flush(); }
  }
}
