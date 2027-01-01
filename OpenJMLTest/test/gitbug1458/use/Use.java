// The associated declaration of each precondition failure is a method declaration in Lib.jml, never a clause
public class Use {
    void declared(Lib.I c) { c.m(-1); } // I.m
    void nearest(Lib.One c) { c.m(-1); } // I.m: NoClauses.m has no specifications, and I.m overrides Base.m
    void unrelated(Lib.Two c) { c.m(-1); } // I.m or K.m
    void implicit(Lib.Implicit c) { c.n(null); } // N.n, though its only clause is true
    void anonymous() { new Lib.P(-1) { }; } // the constructor of P
    void undeclared(Lib.Undeclared c) { c.u(null); } // none
}
