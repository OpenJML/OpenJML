// A generic method call as a statement, with T fixed by a Class<T> argument and a lambda argument,
// as with JUnit's assertThrows, once failed type checking with incompatible equality constraints (#1169)
import java.io.IOException;

public class TestJava {
  interface Executable { void execute() throws Throwable; }

  static <T extends Throwable> /*@ nullable */ T assertThrows(Class<T> c, Executable e) { return null; }

  public void m() {
    assertThrows(IOException.class, () -> { throw new IOException(); });
  }
}
