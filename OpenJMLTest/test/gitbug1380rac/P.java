// A pure method has signals_only \nothing by default (#1380): RAC reports an exception from one without a
// signals_only clause, and not from one whose signals_only allows it
public class P {
    public static void main(String... args) {
        try { bad(); } catch (IllegalStateException e) { System.out.println("caught 1"); }
        try { ok(); } catch (IllegalStateException e) { System.out.println("caught 2"); }
    }

    //@ pure
    public static void bad() { throw new IllegalStateException(); } // reported

    //@ signals_only IllegalStateException; pure
    public static void ok() { throw new IllegalStateException(); } // not reported
}
