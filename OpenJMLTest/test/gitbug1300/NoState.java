// A no_state method that reads a final field is not a function of its arguments while that field is being
// assigned, in <clinit> or a constructor (#1300)
public class NoState {
    static final int SF;
    static int k, j;

    //@ normal_behavior
    //@   reads \nothing;
    //@ no_state
    static int sfun() { return SF; }

    static {
        k = sfun();
        SF = k == 1 ? 2 : 1;
        j = sfun();
        //@ assert k == j; // ERROR - false at run time
        int x = sfun();
        k = 7;
        int y = sfun();
        //@ assert x == y; // OK - only a non-final field was written between the calls
    }

    int nf;

    NoState() {
        int x = sfun();
        nf = 3;
        k = 4;
        int y = sfun();
        //@ assert x == y; // OK - no final field was written between the calls
    }

    //@ normal_behavior
    //@   reads \nothing;
    //@ no_state helper
    static int sfun2() { return SF; }

    //@ requires k == sfun2();
    static void client() {
        //@ assert k == sfun2(); // OK - outside <clinit> SF does not change
    }
}
