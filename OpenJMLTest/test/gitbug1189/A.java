// \real 0.0 and -0.0 are the same real, in RAC as in ESC (#1189)
public class A {
    public static void main(String... args) {
        double p = 0.0, n = -0.0;
        //@ ghost \real rp = p;
        //@ ghost \real rn = n;
        //@ check rp == rn;
        //@ check (\real)p == (\real)n;
        //@ check !(rn < rp) && rn >= rp;
        //@ check -rp == rp;
        //@ check rp * (\real)(-1.0) == rp;
        System.out.println("END");
    }
}
