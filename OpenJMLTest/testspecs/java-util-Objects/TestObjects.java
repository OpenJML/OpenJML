import java.util.Objects;

public class TestObjects {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        nulls();
        equality();
        requireNonNull();
        indexChecks();
        indexFailures();
        System.out.println("DONE");
    }

    public static void nulls() {
        Object o = new Object();
        //@ assert Objects.isNull(null);
        //@ assert !Objects.isNull(o);
        //@ assert Objects.nonNull(o);
        //@ assert Objects.hashCode(null) == 0;
        String s = Objects.toString(null, "dflt");
        //@ assert s == "dflt";
    }

    public static void equality() {
        Object o = new Object();
        boolean b1 = Objects.equals(null, null);
        //@ assert b1;
        boolean b2 = Objects.equals(o, null);
        //@ assert !b2;
        boolean b3 = Objects.equals(o, o);
        //@ assert b3;
        boolean b4 = Objects.deepEquals(null, o);
        //@ assert !b4;
        int c = Objects.compare("a", "a", null);
        //@ assert c == 0;
    }

    public static void requireNonNull() {
        String s = "x";
        //@ assert Objects.requireNonNull(s) == s;
        //@ assert Objects.requireNonNullElse(null, s) == s;
        //@ assert Objects.requireNonNullElse(s, "y") == s;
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
        //@ assert Objects.checkIndex(3, 5) == 3;
        //@ assert Objects.checkFromToIndex(1, 4, 5) == 1;
        //@ assert Objects.checkFromIndexSize(1, 4, 5) == 1;
        //@ assert Objects.checkIndex(3L, 5L) == 3L;
        //@ assert Objects.checkFromToIndex(0L, 5L, 5L) == 0L;
        //@ assert Objects.checkFromIndexSize(5L, 0L, 5L) == 5L;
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
}
