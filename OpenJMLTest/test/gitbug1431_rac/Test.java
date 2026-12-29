// RAC: a call that violates a recommends clause is reported only if the caller does not expect the exception (#1431)
//@ nullable_by_default
public class Test {
    //@ public normal_behavior
    //@   recommends o != null else NullPointerException;
    //@   recommends i >= 0 else IllegalArgumentException;
    //@   ensures \result == i;
    public static int two(Object o, int i) {
        if (o == null) throw new NullPointerException();
        if (i < 0) throw new IllegalArgumentException();
        return i;
    }

    static void allow() {
        two(null, 1); //@ allow NullPointerException;
    }
    static void allowSuperclass() {
        two(null, 1); //@ allow RuntimeException;
    }
    static void ignore() {
        two(null, 1); //@ ignore NullPointerException;
    }
    static void caught() {
        try { two(null, 1); } catch (NullPointerException e) { System.out.println("  caught"); }
    }
    //@ signals_only NullPointerException;
    static void declared() { two(null, 1); }

    static void wrong_plain() { two(null, 1); }
    static void wrong_forbid() {
        try {
            two(null, 1); //@ forbid NullPointerException;
        } catch (NullPointerException e) { System.out.println("  caught"); }
    }
    static void wrong_caughtOther() {
        try { two(o(), -1); } catch (NullPointerException e) { }
    }
    static Object o() { return "a"; }

    static void call(String n, Runnable r) {
        System.out.println("CALL " + n);
        try { r.run(); System.out.println("  returned"); } catch (RuntimeException e) { System.out.println("  " + e.getClass().getSimpleName()); }
    }
    public static void main(String... args) {
        System.out.println("=== not reported");
        call("allow", () -> allow());
        call("allowSuperclass", () -> allowSuperclass());
        call("ignore", () -> ignore());
        call("caught", () -> caught());
        call("declared", () -> declared());
        System.out.println("=== reported");
        call("wrong_plain", () -> wrong_plain());
        call("wrong_forbid", () -> wrong_forbid());
        call("wrong_caughtOther", () -> wrong_caughtOther());
    }
}
