// RAC does not check the frames of loops, so it does not evaluate them (#1429). A loop_writes clause of a loop that
// declares its variable crashed the compiler, and an undefined expression in one threw an exception.
public class LoopFrames {
    static void clear(int[] a) {
        //@ loop_invariant 0 <= i <= a.length;
        //@ loop_writes i, a[*];
        for (int i = 0; i < a.length; i++) a[i] = 0;
    }

    static void withoutIndex(int[] a) {
        //@ loop_writes a[0 .. 1];
        for (int i = 0; i < 2; i++) a[i] = i;
    }

    static void forLoop(int /*@ nullable */ [] a) {
        //@ loop_writes i, a[0 .. a.length-1], a[*];
        for (int i = 0; i < 2; i++) { }
    }

    static void whileLoop(int /*@ nullable */ [] a) {
        int i = 0;
        //@ loop_writes i, a[0 .. a.length-1], a[*];
        while (i < 2) i++;
    }

    static void doLoop(int /*@ nullable */ [] a) {
        int i = 0;
        //@ loop_writes i, a[0 .. a.length-1], a[*];
        do i++; while (i < 2);
    }

    static void forEach(int[] b, int /*@ nullable */ [] a) {
        int sum = 0;
        //@ loop_writes sum, a[0 .. a.length-1], a[*];
        for (int k : b) sum += k;
        System.out.println(sum);
    }

    // The frame inferred for this loop has a[*]
    static void inferred(int /*@ nullable */ [] a) {
        for (int i = 0; a != null && i < a.length; i++) a[i] = 0;
    }

    static void failing() {
        //@ loop_invariant i <= 1;
        //@ loop_writes i;
        for (int i = 0; i < 2; i++) { }
    }

    public static void main(String... args) {
        int[] b = { 1, 2 };
        clear(b);
        withoutIndex(b);
        System.out.println(b[0] + " " + b[1]);
        forLoop(null);
        whileLoop(null);
        doLoop(null);
        forEach(b, null);
        inferred(null);
        failing(); // the other loop specifications are still checked
        System.out.println("completed");
    }
}
