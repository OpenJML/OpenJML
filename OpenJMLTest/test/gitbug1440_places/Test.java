// Line annotations have an effect in every kind of class, also before a nested class (#1440)
public class Test {
  public int f;
  static void before(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
  static class Inner {
    static void inner(/*@ nullable */ Test o) {
      int k = o.f; //@ ignore NullPointerException;
    }
  }
  static class Mine extends RuntimeException { }
  static class Names {
    // The names of exceptions are resolved in the class that contains the annotation
    static class Hidden extends RuntimeException { }
    //@ public normal_behavior
    //@   requires i >= 0 else Hidden;
    //@ pure
    static void callee(int i) { if (i < 0) throw new Hidden(); }
    static void forbidden(int i) {
      callee(i); //@ forbid Hidden; // error
    }
  }
  static void local(/*@ nullable */ Test o) {
    class Local {
      void m(/*@ nullable */ Test p) {
        int k = p.f; //@ ignore NullPointerException;
      }
    }
    int k = o.f; //@ ignore NullPointerException;
  }
  static void not(/*@ nullable */ Test o) {
    int k = o.f; // error
  }
  static void after(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
}
interface I {
  static void inInterface(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
}
enum En { A;
  static void inEnum(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
}
record R(int i) {
  static void inRecord(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
}
class An {
  static void beforeAnon(/*@ nullable */ Test o) {
    int k = o.f; //@ ignore NullPointerException;
  }
  static Object anon(/*@ nullable */ Test o) {
    return new Object() { void m(/*@ nullable */ Test p) { 
       int k = p.f; //@ ignore NullPointerException;
    } };
  }
}
