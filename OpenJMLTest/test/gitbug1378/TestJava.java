// Object's model methods, called on a receiver whose static type is an interface that does not declare them (#1378)
public class TestJava {
    public interface I {
        //@ public normal_behavior
        //@   ensures \result == isEqualTo(b);
        //@ pure
        boolean same(I b);
    }

    //@ requires a.isEqualTo(b);
    public static void precondition(I a, I b) {
        //@ check b.isEqualTo(a);
    }

    // The methods are the same functions as when called on an Object
    public static void sameFunction(I a, I b) {
        //@ check a.isEqualTo(b) == ((Object)a).isEqualTo(b);
        //@ check a.theHashCode() == ((Object)a).theHashCode();
        //@ check a.isEqualTo(b) ==> a.theHashCode() == b.theHashCode();
    }

    public static void hash(I a) {
        int h = a.hashCode();
        //@ check h == a.theHashCode();
    }

    public static void unqualified(I a, I b) {
        boolean r = a.same(b);
        //@ check r == a.isEqualTo(b);
    }

    //@ requires s.length > 0 && \nonnullelements(s);
    //@ requires (\forall int i; 0 <= i < s.length; s[i].isEqualTo(b));
    public static void quantified(I[] s, I b) {
        //@ check s[0].isEqualTo(b);
    }

    public static <T extends I> void typeVariable(T a, T b) {
        //@ check a.isEqualTo(b) ==> b.isEqualTo(a);
    }

    public static void wrongEqual(I a, I b) {
        //@ check a.isEqualTo(b); // ERROR
    }

    public static void wrongHash(I a, I b) {
        //@ check a.theHashCode() == b.theHashCode(); // ERROR
    }
}
