// What is skipped because a model method has no implementation: a clause, or, for a requires clause, its specification case.
// Each clause is reported once.
public class A {
    //@ model public static pure boolean big(int i);

    //@   requires big(i);
    //@   ensures \result == 1; // not checked
    //@ also
    //@   requires i < 0;
    //@   ensures \result == 2;
    public static int two(int i) { return 5; }

    //@ requires i < 0; // false, whatever big(i) is
    //@ requires big(i);
    //@ ensures \result == 1;
    public static int both(int i) { return 5; }

    //@ requires i > 0;
    //@ ensures big(i);
    //@ ensures \result == 1; // still checked
    public static int post(int i) { return 5; }

    // Not for RAC, so not reported. In guarded, the rest of the case still applies; in guardedCase nothing does
    //-RAC@ requires big(i);
    //@     ensures \result == 1; // false
    public static int guarded(int i) { return 5; }

    /*-RAC@ requires big(i);
      @     ensures \result == 1;
      @*/
    public static int guardedCase(int i) { return 5; }

    public static void main(String... args) {
        System.out.println("two");
        two(3);
        System.out.println("two, negative argument");
        two(-3);
        System.out.println("both");
        both(3);
        System.out.println("post");
        post(3);
        System.out.println("guarded");
        guarded(3);
        System.out.println("guardedCase");
        guardedCase(3);
        System.out.println("statements");
        for (int i = 0; i < 3; i++) {
            //@ check big(i);
        }
        //@ check true || big(3); // big(3) is not needed
        System.out.println("END");
    }
}
