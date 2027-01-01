// A library method that its class's .jml omits has a default specification, which assigns \everything.
// Each call must give the fields new values: a field was proved unchanged between two such calls.
// SecureRandom.jml omits getSeed(int); if it gets specs there, use another omitted method.
import java.security.SecureRandom;
public class Test {
    public int f;
    public static int s;

    public void once(String c) {
        int old = f;
        SecureRandom.getSeed(1);
        //@ check f == old; // ERROR
    }

    public void twice(String c) {
        SecureRandom.getSeed(1);
        int old = f;
        SecureRandom.getSeed(1);
        //@ check f == old; // ERROR
    }

    public void twiceStatic(String c) {
        SecureRandom.getSeed(1);
        int old = s;
        SecureRandom.getSeed(1);
        //@ check s == old; // ERROR
    }

    // Each value of f is its own, so the code after the calls is feasible
    public void feasible(String c) {
        SecureRandom.getSeed(1);
        //@ assume f == 1;
        SecureRandom.getSeed(1);
        //@ assume f == 2;
        //@ check false; // ERROR
    }
}
