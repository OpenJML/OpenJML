// 2-D array ranges in loop_writes with non-literal bounds (#1275)
public class M {
    //@ requires a != null && a.length == 2 && a[0] != null && a[0].length == 2;
    public void m(int[][] a) {
        int[][] c = new int[2][2];
        int v = a[0][0]; int k = 1;
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[0 .. k][*];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[0][j] = 1;
        }
        //@ assert a[0][0] == v;
    }

    public void rows() {
        int[][] c = new int[2][2];
        c[1][0] = 5; c[0][1] = 6;
        int k = 0;
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[0 .. k][*];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[0][j] = 1;
        }
        //@ assert c[1][0] == 5;
        //@ assert c[0][1] == 6; // ERROR
    }

    public void cols() {
        int[][] c = new int[2][2];
        c[1][0] = 5; c[0][1] = 6;
        int k = 0;
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[*][k .. k];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[j][0] = 1;
        }
        //@ assert c[0][1] == 6;
        //@ assert c[1][0] == 5; // ERROR
    }

    public void single() {
        int[][] c = new int[2][2];
        c[1][0] = 5; c[0][1] = 6;
        int k = 0;
        //@ maintaining 0 <= j <= 2;
        //@ loop_writes j, c[k][*];
        //@ decreases 2 - j;
        for (int j = 0; j < 2; j++) {
            c[0][j] = 1;
        }
        //@ assert c[1][0] == 5;
        //@ assert c[0][1] == 6; // ERROR
    }
}
