// The class files are compiled from:
//   public enum EB { AA { public int v() { return 1; } }, BB { public int v() { return 2; } }; public abstract int v(); }
//   public enum ES { AA { }, BB }
// Only the class files are on the classpath: they list the classes of the constant bodies (#1264),
// but not which constant has which class. specs/ES.jml cannot say that AA has a body.
public class U {
    interface I {}

    public void all(EB e) {
        Object o = e;
        //@ assert !(o instanceof I);
        //@ assert \typeof(e) != \type(EB);
        //@ assert false; // fails: the axioms are consistent
    }

    public void some(ES e) {
        Object o = e;
        //@ assert !(o instanceof I);
        //@ assert \typeof(e) == \type(ES); // fails: not for AA
    }

    public void constant() {
        //@ assert \typeof(ES.AA) == \type(ES); // fails: AA has a body
    }
}
