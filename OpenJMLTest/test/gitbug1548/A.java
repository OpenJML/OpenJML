// Boolean's model field theBoolean in RAC, like those of the other boxed types (test gitbug1488_represents), and the
// clauses of Boolean's specs that use it. Each check or clause marked 'false' is to be reported; no others.
public class A {
    //@ requires b.theBoolean;
    //@ ensures \result == !b.theBoolean;
    static boolean not(Boolean b) { return !b; }

    //@ ensures \result == b.theBoolean; // false
    static boolean badNot(Boolean b) { return !b; }

    static void values(boolean p) {
        Boolean t = true, f = false, v = p;
        //@ check t.theBoolean & !f.theBoolean;
        //@ check f.theBoolean; // false
        //@ check v.theBoolean == p;
        //@ check v.theBoolean != p; // false
        //@ check Boolean.TRUE.theBoolean & !Boolean.FALSE.theBoolean;
        //@ check Boolean.FALSE.theBoolean; // false
    }

    @SuppressWarnings("removal")
    static void library(boolean p) {
        Boolean c = new Boolean(p);
        //@ check c.theBoolean == p;
        boolean v = c.booleanValue();
        //@ check v == c.theBoolean;
        String s = c.toString();
        //@ check s.equals(p ? "true" : "false");
    }

    static void isNull(/*@ nullable */ Boolean n) {
        //@ check n.theBoolean; // null dereference
    }

    public static void main(String... args) {
        not(true);
        not(false); // false precondition
        badNot(true);
        values(true);
        library(true);
        library(false);
        isNull(null);
        System.out.println("END");
    }
}
