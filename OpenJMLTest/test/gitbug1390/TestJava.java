// #1390: model methods never throw: whatever the kind of spec case, a body that may throw an Exception is reported
public class TestJava {
    //@ model public static int noSpec(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

    //@ requires i >= 0;
    //@ model public static int light(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

    //@ requires i >= 0;
    //@ model public pure static Integer lightRef(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

    //@ public behavior
    //@   requires i >= 0;
    //@ model public pure static Integer heavy(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

    //@ public normal_behavior
    //@   requires i >= 0;
    //@ model public static int normal(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

    //@ requires i > 0;
    //@ model public static int ok(int i) { if (i == 0) throw new RuntimeException(); return i; } // OK: precondition

    //@ requires i >= 0;
    //@ model public static int okError(int i) { if (i == 0) throw new Error(); return i; } // OK: Errors are not constrained

    static public interface I {
        //@ public behavior
        //@   requires i >= 0;
        //@   signals_only IllegalArgumentException;
        public int m(int i);
    }

    /*@ model static public class M implements I {
          public M() {}

          requires i >= 0;
          public M(int i) { if (i == 0) throw new RuntimeException(); } // ERROR

          requires i >= 0;
          public static int s(int i) { if (i == 0) throw new RuntimeException(); return i; } // ERROR

          // OK: only the inherited case applies, and it allows the exception
          public int m(int i) { if (i == 0) throw new IllegalArgumentException(); return i; }
        }

        model static public class N implements I {
          public N() {}

          also requires i >= 0;
          public int m(int i) { if (i == 0) throw new IllegalArgumentException(); return i; } // ERROR: this case does not
        }
      @*/

    // Not a model method, so the default allows a RuntimeException
    //@ requires i >= 0;
    public static int java(int i) { if (i == 0) throw new RuntimeException(); return i; } // OK
}
