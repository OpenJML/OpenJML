// Evaluating the frame of a callee at a call: an exception is reported and does not reach the program (#1429, cf. #1437)
public class F {
    //@ assignable a[0 .. a.length-1];
    static void length(byte /*@ nullable */ [] a) { System.out.println("body"); }

    //@ assignable a[0 .. a[0]+1];
    static void element(byte /*@ nullable */ [] a) { System.out.println("body"); }

    //@ assignable a[a.length-1];
    static void index(byte /*@ nullable */ [] a) { System.out.println("body"); }

    //@ assignable a[1/i];
    static void division(int[] a, int i) { System.out.println("body"); }

    //@ requires a != null;
    //@ assignable a[i > 0 && a.length/i > 0 ? 0 : 1];
    static void guarded(int /*@ nullable */ [] a, int i) { System.out.println("body"); }

    //@ assignable \nothing;
    static void caller(byte /*@ nullable */ [] a) { length(a); }

    /*@ spec_public */ static int[] s = new int[2];
    //@ assignable s[*];
    static void framed(byte /*@ nullable */ [] a) { length(a); element(a); index(a); }

    // The bounds of a caller's own frame are \bigint values
    //@ requires a != null;
    //@ assignable a[(\bigint)i .. (\bigint)i + 1], a[(\bigint)i];
    static void bigint(int /*@ nullable */ [] a, int i) { System.out.println("body"); }

    interface R { void r(); }

    static void t(String name, R r) {
        System.out.println("-- " + name);
        try {
            r.r();
            System.out.println("completed");
        } catch (Throwable e) {
            System.out.println("threw " + e);
        }
    }

    public static void main(String... args) {
        t("length", () -> length(null));
        t("element", () -> element(null));
        t("index", () -> index(null));
        t("caller", () -> caller(null));
        t("framed", () -> framed(null));
        t("division", () -> division(new int[2], 0));
        t("guarded", () -> guarded(new int[2], 0));
        t("bigint", () -> bigint(new int[2], 0));
        t("not null", () -> length(new byte[2]));
    }
}
