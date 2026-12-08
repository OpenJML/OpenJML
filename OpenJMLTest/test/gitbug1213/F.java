// RAC: invariant/initially clauses that RAC cannot translate are skipped, not hung on (#1213)
public class F {
    //@ public invariant \duration(true) == 0;
    //@ public invariant (\forall int i; ; i >= 0);
    //@ public initially \duration(true) == 0;
    //@ public invariant k >= 0;
    public int k;

    public F(int k) { this.k = k; }

    public static void main(String[] args) {
        F f = new F(1);
        System.out.println("A");
        f = new F(-1);
        System.out.println("END");
    }
}
