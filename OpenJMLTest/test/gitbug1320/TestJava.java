// A multi-dimensional range in a frame condition may change the values of pure methods that read its elements (#1320)
public class TestJava {

    //@ public normal_behavior
    //@   requires a.length > 0 && a[0].length > 0;
    //@   reads a[0], a[0][0];
    //@   ensures \result == a[0][0];
    //@ pure
    public static int first(int[][] a) {
        return a[0][0];
    }

    //@ requires a.length > 0 && a[0].length > 0;
    public static void loop(int[][] a) {
        int n = first(a);
        //@ loop_writes i, a[*][*];
        for (int i = 0; i < 1; i++) {
            //@ havoc a[*][*];
        }
        //@ check first(a) == n; // ERROR
    }

    //@ requires a.length > 0 && a[0].length > 0;
    public static void havoc(int[][] a) {
        int n = first(a);
        //@ havoc a[*][*];
        //@ check first(a) == n; // ERROR
    }
}
