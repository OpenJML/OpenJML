// Objects that exist at method entry are not fresh, however many calls the axioms make (#1254)
public class TestJava {
    //@ public normal_behavior
    //@   ensures i == 0 ==> \result == null;
    //@ public static model spec_pure nullable Object value(int i);

    //@ axiom value(0) == null & value(0) == null & value(0) == null & value(0) == null;

    //@ spec_public
    private final Object f = new Object();

    //@ spec_pure
    public Object existing() {
        return f;
    }

    //@ spec_pure
    public Object allocated() { // ERROR
        return new Object();
    }

    public void distinct(TestJava a) {
        Object o = new Object();
        //@ check o != f & o != a & \fresh(o) & !\fresh(f);
        //@ check false; // ERROR
    }
}
