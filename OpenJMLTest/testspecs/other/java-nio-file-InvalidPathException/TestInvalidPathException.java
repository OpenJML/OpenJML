import java.nio.file.*;

public class TestInvalidPathException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        indexed();
        wrong_indexed_1();
        wrong_indexed_2();
        wrong_indexed_3();
        wrong_indexed_4();
        wrong_indexed_5();
        wrong_indexed_6();
        noIndex();
        wrong_noIndex_1();
        wrong_noIndex_2();
        wrong_noIndex_3();
        wrong_noIndex_4();
        wrong_noIndex_5();
        wrong_noIndex_6();
        nullInput();
        wrong_nullInput();
        nullReason();
        wrong_nullReason();
        nullInput2();
        wrong_nullInput2();
        nullReason2();
        wrong_nullReason2();
        badIndex();
        wrong_badIndex();
        System.out.println("DONE");
    }

    public static void indexed() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        //@ check e.getInput() == "i";
        //@ check e.getReason() == "r";
        //@ check e.getIndex() == 5;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void noIndex() {
        InvalidPathException e = new InvalidPathException("i", "r");
        //@ check e.getInput() == "i";
        //@ check e.getReason() == "r";
        //@ check e.getIndex() == -1;
        //@ check e.getCause() == null;
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg != null;
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void nullInput() {
        boolean thrown = false;
        try { new InvalidPathException(null, "r", 0); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullReason() {
        boolean thrown = false;
        try { new InvalidPathException("i", null, 0); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullInput2() {
        boolean thrown = false;
        try { new InvalidPathException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void nullReason2() {
        boolean thrown = false;
        try { new InvalidPathException("i", null); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    public static void badIndex() {
        boolean thrown = false;
        try { new InvalidPathException("i", "r", -2); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_indexed_1() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        //@ check e.getInput() != "i";
    }

    public static void wrong_indexed_2() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        //@ check e.getReason() != "r";
    }

    public static void wrong_indexed_3() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        //@ check e.getIndex() != 5;
    }

    public static void wrong_indexed_4() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        //@ check e.getCause() != null;
    }

    public static void wrong_indexed_5() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_indexed_6() {
        InvalidPathException e = new InvalidPathException("i", "r", 5);
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_noIndex_1() {
        InvalidPathException e = new InvalidPathException("i", "r");
        //@ check e.getInput() != "i";
    }

    public static void wrong_noIndex_2() {
        InvalidPathException e = new InvalidPathException("i", "r");
        //@ check e.getReason() != "r";
    }

    public static void wrong_noIndex_3() {
        InvalidPathException e = new InvalidPathException("i", "r");
        //@ check e.getIndex() != -1;
    }

    public static void wrong_noIndex_4() {
        InvalidPathException e = new InvalidPathException("i", "r");
        //@ check e.getCause() != null;
    }

    public static void wrong_noIndex_5() {
        InvalidPathException e = new InvalidPathException("i", "r");
        /*@ nullable */ String msg = e.getMessage();
        //@ check msg == null;
    }

    public static void wrong_noIndex_6() {
        InvalidPathException e = new InvalidPathException("i", "r");
        boolean thrown = false;
        try { e.initCause(new RuntimeException()); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_nullInput() {
        boolean thrown = false;
        try { new InvalidPathException(null, "r", 0); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullReason() {
        boolean thrown = false;
        try { new InvalidPathException("i", null, 0); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullInput2() {
        boolean thrown = false;
        try { new InvalidPathException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullReason2() {
        boolean thrown = false;
        try { new InvalidPathException("i", null); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badIndex() {
        boolean thrown = false;
        try { new InvalidPathException("i", "r", -2); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check !thrown;
    }
}
