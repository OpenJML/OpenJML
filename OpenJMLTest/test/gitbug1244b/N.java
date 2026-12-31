// Integer.toString(int), String.valueOf of a primitive value and string + of Strings and primitive values read
// nothing, so they are allowed in a method with a reads clause; each still returns a new String
public class N {
    public void wrong_toStringSame() {
        String a = Integer.toString(500);
        String b = Integer.toString(500);
        //@ check a == b; // ERROR
    }

    public void wrong_concatSame(String x, String y) {
        String a = x + y;
        String b = x + y;
        //@ check a == b; // ERROR
    }

    public void sameChars(String x, int y) {
        String a = x + y;
        String b = x + y;
        //@ check a.chars == b.chars;
    }

    public final int p = 5;
    public final char c = 'c';
    public final long l = 6;
    public final String q = "x";

    //@ public normal_behavior
    //@   reads p;
    //@ pure
    public String integerToString() {
        return Integer.toString(p);
    }

    //@ public normal_behavior
    //@   reads p, c, l, q;
    //@ pure
    public String concat() {
        return q + p + c + l + "a";
    }

    // calls toString() of an arbitrary object
    //@ public normal_behavior
    //@   reads q;
    //@ pure
    public String wrong_concatObject(Object o) {
        return q + o; // ERROR
    }
}
