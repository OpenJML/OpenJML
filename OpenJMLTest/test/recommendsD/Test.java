// A caller must satisfy a recommends clause, whether or not other clauses follow it; the callee must implement the exception.
// Under normal_behavior the exceptional path is still permitted. Every wrong_ method must be reported; the others must verify.
//@ nullable_by_default
public class Test {
    //@ public normal_behavior
    //@   recommends b != null else NullPointerException;
    //@   ensures \result == b.length;
    //@ pure
    public static int length(byte[] b) { return b.length; }

    //@ public behavior
    //@   recommends b != null else NullPointerException;
    //@   ensures \result == b.length;
    //@   signals_only \nothing;
    //@ pure
    public static int length2(byte[] b) { return b.length; }

    //@ public normal_behavior
    //@   recommends b != null else NullPointerException;
    //@   ensures \result == 0;
    //@ pure
    public static int wrong_noException(byte[] b) { return 0; }

    public static void ok() {
        int k = length(new byte[3]) + length2(new byte[4]);
        //@ check k == 7;
    }

    public static void wrong_call() { length(null); }

    public static void wrong_call2() { length2(null); }

    // The caller is not warned if it catches the exception (#1431)
    public static void caught() {
        try { length(null); } catch (NullPointerException e) { }
    }
}
