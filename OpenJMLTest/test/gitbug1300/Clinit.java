// In <clinit>, a static final field of the class is heap: assigning it ends the frame of a method that reads it,
// even one with 'reads \nothing' (#1300)
public class Clinit {
    static final int SF;
    static int k, j;

    //@ normal_behavior
    //@   reads \nothing;
    //@ pure helper
    static int sget() { return SF; }

    static {
        k = sget();
        SF = k == 1 ? 2 : 1;
        j = sget();
        //@ assert k == j; // ERROR - false at run time
    }
}
