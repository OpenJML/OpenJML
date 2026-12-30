// A library method that its class's .jml omits has a default specification, which assigns \everything.
// Each call must give the fields new values: a field was proved unchanged between two such calls.
// Package.jml omits getPackage(String), which is deprecated; if it gets specs there, use another omitted method.
@SuppressWarnings("deprecation")
public class Test {
    public int f;
    public static int s;

    public void once(String c) {
        int old = f;
        Package.getPackage(c);
        //@ check f == old; // ERROR
    }

    public void twice(String c) {
        Package.getPackage(c);
        int old = f;
        Package.getPackage(c);
        //@ check f == old; // ERROR
    }

    public void twiceStatic(String c) {
        Package.getPackage(c);
        int old = s;
        Package.getPackage(c);
        //@ check s == old; // ERROR
    }

    // Each value of f is its own, so the code after the calls is feasible
    public void feasible(String c) {
        Package.getPackage(c);
        //@ assume f == 1;
        Package.getPackage(c);
        //@ assume f == 2;
        //@ check false; // ERROR
    }
}
