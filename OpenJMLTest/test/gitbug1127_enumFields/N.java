// Enums that declare their own name and ordinal fields: the implicit enum axioms are about
// java.lang.Enum's name and ordinal, not these fields (#1127)
public class N {
    enum G {
        A("x"), B("x");
        private /*@ spec_public */ final String name;
        G(String n) { name = n; }
    }
    enum H {
        A(5);
        public final int ordinal;
        H(int k) { ordinal = k; }
    }
    public void enumName() {
        //@ assert G.A.name() == "A" && G.B.name() == "B";
        //@ assert H.A.ordinal() == 0;
    }
    public void sameName() {
        //@ assume G.A.name == "x" && G.B.name == "x";
        //@ assert false; // ERROR
    }
    public void fieldName() {
        //@ assert G.A.name == "A"; // ERROR
    }
    public void fieldOrdinal() {
        //@ assert H.A.ordinal == 0; // ERROR
    }
}
