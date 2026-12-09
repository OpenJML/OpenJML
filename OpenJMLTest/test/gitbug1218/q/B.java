package q;

import p.A;

// A binary class's clauses naming fields inaccessible here are skipped with a warning (#1218)
public class B {
    public static void main(String... args) {
        A a = new A(new Object());
        a.m();
        a.p();
        a.n(); // accessible postcondition, still checked: reports a violation
        System.out.println("DONE");
    }
}
