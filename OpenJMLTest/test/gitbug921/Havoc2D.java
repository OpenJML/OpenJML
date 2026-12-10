// #921: havoc of a 2-D array range under loop_writes
public class Havoc2D {

    // c's rows are fresh, so havocking c[*][*] leaves a's elements unchanged
    //@ requires a != null && a.length == 2 && a[0] != null && a[0].length == 2;
    public void frame(int[][] a) {
        int[][] c = new int[2][2];
        int v = a[0][0];
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[*][*];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[0][j] = 1;
        }
        //@ assert a[0][0] == v;
    }

    // same, with an explicit column range
    //@ requires a != null && a.length == 2 && a[0] != null && a[0].length == 2;
    public void frameCols(int[][] a) {
        int[][] c = new int[2][2];
        int v = a[0][0];
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[*][0 .. 1];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[0][j] = 1;
        }
        //@ assert a[0][0] == v;
    }

    // rows longer than c: c[0][2] is in the frame, so the assert must not verify
    public void wideRows() {
        int[][] c = new int[1][3];
        //@ maintaining 0 <= j <= 3;
        //@ loop_writes j, c[*][*];
        //@ decreases 3 - j;
        for (int j = 0; j < 3; j++) {
            c[0][j] = 7;
        }
        //@ assert c[0][2] == 0; // ERROR
    }

    // more rows than columns: c[2][0] is in the frame, so the assert must not verify
    public void tallRows() {
        int[][] c = new int[3][1];
        //@ maintaining 0 <= j <= 3;
        //@ loop_writes j, c[*][*];
        //@ decreases 3 - j;
        for (int j = 0; j < 3; j++) {
            c[j][0] = 7;
        }
        //@ assert c[2][0] == 0; // ERROR
    }
}
