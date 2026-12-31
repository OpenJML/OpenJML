import javax.management.remote.*;

public class TestJMXServerErrorException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String_Error("m", new Error("c"));
        construct_String_Error(null, new Error("c"));
        construct_String_Error("m", null);
        constant();
        System.out.println("DONE");
    }

    public static void construct_String_Error(/*@ nullable */ String s, /*@ nullable */ Error err) {
        JMXServerErrorException obj = new JMXServerErrorException(s, err);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check obj.getCause() == err;
        //@ check (s == null ? msg0 == null : s.equals(msg0));
    }

    public static void constant() {
        java.io.IOException obj = new JMXServerErrorException("abc", (Error) null);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
