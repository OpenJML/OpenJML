import java.util.Objects;

public class TestObjects {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        wrong_nulls();
        equality();
        wrong_equality();
        requireNonNull();
        wrong_requireNonNull();
        indexChecks();
        wrong_indexChecks();
        indexFailures();
        System.out.println("DONE");
    }

    public static void nulls() {
        Object o = new Object();
        //@ check Objects.isNull(null);
        //@ check !Objects.isNull(o);
        //@ check Objects.nonNull(o);
        //@ check Objects.hashCode(null) == 0;
        String s = Objects.toString(null, "dflt");
        //@ check s == "dflt";
    }

    public static void equality() {
        Object o = new Object();
        boolean b1 = Objects.equals(null, null);
        //@ check b1;
        boolean b2 = Objects.equals(o, null);
        //@ check !b2;
        boolean b3 = Objects.equals(o, o);
        //@ check b3;
        boolean b4 = Objects.deepEquals(null, o);
        //@ check !b4;
        int c = Objects.compare("a", "a", null);
        //@ check c == 0;
    }

    public static void requireNonNull() {
        String s = "x";
        //@ check Objects.requireNonNull(s) == s;
        //@ check Objects.requireNonNullElse(null, s) == s;
        //@ check Objects.requireNonNullElse(s, "y") == s;
        try {
            Objects.requireNonNull(null, "msg");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            Objects.requireNonNullElse(null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            Objects.toIdentityString(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void indexChecks() {
        //@ check Objects.checkIndex(3, 5) == 3;
        //@ check Objects.checkFromToIndex(1, 4, 5) == 1;
        //@ check Objects.checkFromIndexSize(1, 4, 5) == 1;
        //@ check Objects.checkIndex(3L, 5L) == 3L;
        //@ check Objects.checkFromToIndex(0L, 5L, 5L) == 0L;
        //@ check Objects.checkFromIndexSize(5L, 0L, 5L) == 5L;
    }

    public static void indexFailures() {
        try {
            Objects.checkIndex(5, 5);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
        try {
            Objects.checkFromToIndex(3, 2, 5);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
        try {
            Objects.checkFromIndexSize(2, 4, 5);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
        try {
            Objects.checkIndex(-1L, 5L);
            //@ unreachable;
        } catch (IndexOutOfBoundsException e) {
        }
    }

    public static void wrong_nulls() {
        Object o = new Object();
        //@ check !Objects.isNull(null);
        //@ check Objects.isNull(o);
        //@ check !Objects.nonNull(o);
        //@ check Objects.hashCode(null) != 0;
        String s = Objects.toString(null, "dflt");
        //@ check s != "dflt";
    }

    public static void wrong_equality() {
        Object o = new Object();
        boolean b1 = Objects.equals(null, null);
        //@ check !b1;
        boolean b2 = Objects.equals(o, null);
        //@ check b2;
        boolean b3 = Objects.equals(o, o);
        //@ check !b3;
        boolean b4 = Objects.deepEquals(null, o);
        //@ check b4;
        int c = Objects.compare("a", "a", null);
        //@ check c != 0;
    }

    public static void wrong_requireNonNull() {
        String s = "x";
        //@ check Objects.requireNonNull(s) != s;
        //@ check !(Objects.requireNonNullElse(null, s) == s);
        //@ check !(Objects.requireNonNullElse(s, "y") == s);
        try {
            Objects.requireNonNull(null, "msg");
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            Objects.requireNonNullElse(null, null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
        try {
            Objects.toIdentityString(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }

    public static void wrong_indexChecks() {
        //@ check !(Objects.checkIndex(3, 5) == 3);
        //@ check !(Objects.checkFromToIndex(1, 4, 5) == 1);
        //@ check !(Objects.checkFromIndexSize(1, 4, 5) == 1);
        //@ check !(Objects.checkIndex(3L, 5L) == 3L);
        //@ check !(Objects.checkFromToIndex(0L, 5L, 5L) == 0L);
        //@ check !(Objects.checkFromIndexSize(5L, 0L, 5L) == 5L);
    }
}
