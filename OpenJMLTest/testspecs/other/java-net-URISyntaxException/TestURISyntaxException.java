import java.net.*;

public class TestURISyntaxException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_all();
        wrong_construct_all();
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

    public static void wrong_construct_all() {
        Throwable c2 = new RuntimeException();
        URISyntaxException e0 = new URISyntaxException("in", "r", 3);
        //@ check e0.getInput() != "in";
        //@ check e0.getReason() != "r";
        //@ check e0.getIndex() != 3;
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2 == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        URISyntaxException e1 = new URISyntaxException("in", "r");
        //@ check e1.getInput() != "in";
        //@ check e1.getReason() != "r";
        //@ check !(e1.getIndex() == -1);
        URISyntaxException e2 = new URISyntaxException("in", "r", -1);
        //@ check !(e2.getIndex() == -1);
        thrown = false;
        try { new URISyntaxException(null, "r", 3); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        thrown = false;
        try { new URISyntaxException("in", null, 3); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        thrown = false;
        try { new URISyntaxException(null, "r"); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
        thrown = false;
        try { new URISyntaxException("in", "r", -2); } catch (IllegalArgumentException x) { thrown = true; }
        //@ check !thrown;
        Exception s = e0;
    }
}
