import org.jmlspecs.lang.IJmlPrimitiveType;
// A user-defined JML primitive type has == and != but no other operators, like a built-in one (#848)
//@ pure immutable
abstract class tt implements IJmlPrimitiveType {
    static public /*@ non_null */ tt zero;
}
public class T {
    //@ requires a == b && a != tt.zero;
    public void m(tt a, tt b) {
        //@ ghost boolean x = a + b; // ERROR
        //@ ghost boolean y = -a; // ERROR
    }
}
