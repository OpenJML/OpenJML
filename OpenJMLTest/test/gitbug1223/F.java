// RAC of a postcondition conjoining \fresh with another condition (#1223)
public class F {
    //@ public normal_behavior
    //@   requires n >= 0;
    //@   ensures \fresh(\result) && \result.length == n;
    public static /*@ pure @*/ int[] make(int n) {
        return new int[n];
    }

    //@ public normal_behavior
    //@   ensures \result.length == 2 && \fresh(\result);
    public static /*@ pure @*/ char[] two() {
        return new char[2];
    }

    public static void main(String... args) {
        int[] a = make(2);
        char[] c = two();
        System.out.println(a.length + c.length);
    }
}
