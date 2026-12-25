// The target of a JML assignment does not guard the checks of its right-hand side with its non-null declaration:
// the bad cast is reported although g is (wrongly) null (#1382)
public class U {
    public static void main(String... args) {
        Object o = "abc";
        //@ ghost Object g = null;
        try { //@ set g = (Integer)o;
        } catch (ClassCastException e) { System.out.println("caught set"); }
        System.out.println("END");
    }
}
