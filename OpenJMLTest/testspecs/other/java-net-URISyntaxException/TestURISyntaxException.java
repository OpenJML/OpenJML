import java.net.*;

public class TestURISyntaxException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all_1();
        wrong_construct_all_2();
        wrong_construct_all_3();
        wrong_construct_all_4();
        wrong_construct_all_5();
        wrong_construct_all_6();
        wrong_construct_all_7();
        wrong_construct_all_8();
        wrong_construct_all_9();
        wrong_construct_all_10();
        wrong_construct_all_11();
        wrong_construct_all_12();
        wrong_construct_all_13();
        wrong_construct_all_14();
        System.out.println("DONE");
    }

    public static void construct_all() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getInput() == "in";
        //@ check e0.getReason() == "r";
        //@ check e0.getIndex() == 3;
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        URISyntaxException e1 = new URISyntaxException("in", "r");
        //@ check e1.getInput() == "in";
        //@ check e1.getReason() == "r";
        //@ check e1.getIndex() == -1;
        URISyntaxException e2 = new URISyntaxException("in", "r", -1);
        //@ check e2.getIndex() == -1;
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new URISyntaxException("in", null, 3); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new URISyntaxException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { new URISyntaxException("in", "r", -2); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check thrown;
        Exception s = e0;
    }

    public static void wrong_construct_all_1() {
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getInput() != "in";
    }

    public static void wrong_construct_all_2() {
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getReason() != "r";
    }

    public static void wrong_construct_all_3() {
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getIndex() != 3;
    }

    public static void wrong_construct_all_4() {
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        /*@ nullable */ String msg2 = e0.getMessage();
        //@ check msg2 == null;
    }

    public static void wrong_construct_all_5() {
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_all_6() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_all_7() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        URISyntaxException e1 = new URISyntaxException("in", "r");
        //@ check e1.getInput() != "in";
    }

    public static void wrong_construct_all_8() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        URISyntaxException e1 = new URISyntaxException("in", "r");
        //@ check e1.getReason() != "r";
    }

    public static void wrong_construct_all_9() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        URISyntaxException e1 = new URISyntaxException("in", "r");
        //@ check !(e1.getIndex() == -1);
    }

    public static void wrong_construct_all_10() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        URISyntaxException e2 = new URISyntaxException("in", "r", -1);
        //@ check !(e2.getIndex() == -1);
    }

    public static void wrong_construct_all_11() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_construct_all_12() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException("in", null, 3); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_construct_all_13() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException("in", null, 3); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_construct_all_14() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException("in", null, 3); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        thrown = false;
        try { new URISyntaxException("in", "r", -2); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check !thrown;
    }
}
