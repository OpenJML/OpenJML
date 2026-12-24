package app;

import lib.Lib;

// callable clauses (#1277); lines marked ERROR are the only expected reports
public class TestJava {

    //@ callable \nothing;
    TestJava() {}                                // OK: the implicit Object() needs no listing

    //@ callable \nothing;
    void newNotListed() { new Quiet(); }         // ERROR: Quiet() is not callable

    //@ callable Quiet;
    void newListed() { new Quiet(); }

    //@ callable n;
    void bareName() { n(1); n("a"); }            // a bare name covers all overloads

    //@ callable Quiet.q;
    void qualified(Quiet x) { x.q(); }           // a type-qualified instance method

    //@ callable Sub.q;
    void overridden(Quiet x) { x.q(); }          // ERROR: Sub.q does not cover Quiet.q

    //@ callable java.lang.Integer.valueOf;
    void library() { Integer.valueOf(1); }       // library method: implicitly callable \nothing

    //@ callable Runnable.run;
    void abstractLibrary(Runnable r) { r.run(); } // ERROR: an abstract library method stays \everything

    //@ callable Lib.api;
    void hidden() { Lib.api(); }                 // Lib.api's private item is not accessible here

    //@ callable Lib.leaky;
    void visible() { Lib.leaky(); }              // ERROR: Lib.pub is not callable

    //@ callable Lib.api2;
    void protectedHidden() { Lib.api2(); }       // Lib.prot is protected and this is not a subclass

    //@ callable Lib.open;
    void otherFile() { Lib.open(); }             // ERROR: \everything, reported at this line

    //@ callable \nothing;
    void n(int i) {}

    //@ callable \nothing;
    void n(String s) {}
}

class Quiet {
    //@ callable \nothing;
    Quiet() {}

    //@ callable \nothing;
    void q() {}
}

class Sub extends Quiet {
    //@ also callable \nothing;
    @Override void q() {}
}

class Heir extends Lib {
    //@ callable Lib.api2;
    void protectedVisible() { Lib.api2(); }      // ERROR: Lib.prot is not callable
}
