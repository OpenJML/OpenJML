// A switch expression in a quantified expression is reported as not implemented; the clause is skipped (#1398)
public class TestJava {
    public void m(int i) {
        //@ check (\forall int k; 0 < k & k < 2; (switch (k) { case 1 -> true; default -> false; }));
        //@ check i == 0; // ERROR
    }
}
