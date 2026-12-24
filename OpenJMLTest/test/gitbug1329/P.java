// Method frames with multi-dimensional ranges, in the method's own proof and at calls (#1329)
public abstract class P {
    public final int[][] b = new int[2][2];

    //@ public normal_behavior
    //@   requires b.length == 2 && b[0].length == 2;
    //@   assigns b[*][*];
    public abstract void multi();

    //@ requires b.length == 2 && b[0].length == 2;
    public void cmulti() {
        int k = b[0][0];
        multi();
        //@ check b[0][0] == k; // ERROR
    }

    //@ requires c != null && c.length == 2 && \nonnullelements(c) && c[0].length == 2 && c[1].length == 2;
    //@ requires 0 <= k < 2;
    //@ assignable c[0 .. k][*];
    public void rows(int[][] c, int k) {
        c[k][1] = 3;
    }

    //@ requires c != null && c.length == 2 && \nonnullelements(c) && c[0].length == 2 && c[1].length == 2;
    //@ requires 0 <= k < 2;
    //@ assignable c[0 .. k][*];
    public void rowsBad(int[][] c, int k) {
        c[1][0] = 3; // ERROR when k == 0
    }

    public void crows() {
        int[][] c = new int[2][2];
        c[1][0] = 5; c[0][1] = 6;
        int k = 0;
        rows(c, k);
        //@ check c[1][0] == 5;
        //@ check c[0][1] == 6; // ERROR
    }

    //@ requires c != null && c.length == 2 && \nonnullelements(c) && c[0].length == 2 && c[1].length == 2;
    //@ assignable c[*][1 .. 1];
    public abstract void cols(int[][] c);

    public void ccols() {
        int[][] c = new int[2][2];
        c[1][0] = 5; c[0][1] = 6;
        cols(c);
        //@ check c[1][0] == 5;
        //@ check c[0][1] == 6; // ERROR
    }

    // c is a different array whose rows are d's: the call's frame lies within d[*][*] only row by row
    //@ requires d != null && d.length == 2 && \nonnullelements(d) && d[0].length == 2 && d[1].length == 2;
    //@ assignable d[*][*];
    public void sharedRows(int[][] d) {
        int[][] c = new int[][]{d[1], d[0]};
        rows(c, 1);
    }

    //@ requires d != null && d.length == 2 && \nonnullelements(d) && d[0].length == 2 && d[1].length == 2;
    //@ requires e != null && e.length == 2 && \nonnullelements(e) && e[0].length == 2 && e[1].length == 2;
    //@ assignable d[*][*];
    public void sharedRowsBad(int[][] d, int[][] e) {
        int[][] c = new int[][]{d[0], e[0]};
        rows(c, 1); // ERROR: e[0] is not in the frame
    }
}
