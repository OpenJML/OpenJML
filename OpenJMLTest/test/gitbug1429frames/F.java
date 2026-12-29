// RAC does not check frames, so it does not evaluate them: no reports, and no exceptions in the program,
// from the undefined expressions in these frames (#1429, #1445, cf. #1437)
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

    static void whileLoop(int /*@ nullable */ [] a) {
        int i = 0;
        //@ loop_writes i, a[0 .. a.length-1], a[*];
        while (i < 2) i++;
        System.out.println("body");
    }

    static void forLoop(int /*@ nullable */ [] a) {
        //@ loop_writes i, a[0 .. a.length-1], a[*];
        for (int i = 0; i < 2; i++) { }
        System.out.println("body");
    }

    // The frame inferred for this loop has a[*]
    static void inferred(int /*@ nullable */ [] a) {
        for (int i = 0; a != null && i < a.length; i++) a[i] = 0;
        System.out.println("body");
    }

    static void block(int /*@ nullable */ [] a) {
        //@ refining
        //@   reads a[0 .. a.length-1], a[*];
        //@   writes a[a[0]+1], a[*];
        { System.out.println("body"); }
    }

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
        t("while", () -> whileLoop(null));
        t("for", () -> forLoop(null));
        t("inferred", () -> inferred(null));
        t("block", () -> block(null));
        t("not null", () -> length(new byte[2]));
    }
}
