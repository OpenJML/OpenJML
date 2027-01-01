import javax.lang.model.*;

public class TestUnknownEntityException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        new Sub("m");
        new Sub((String) null);
        System.out.println("DONE");
    }

    static class Sub extends UnknownEntityException {

        Sub(/*@ nullable */ String message) {
            super(message);
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check (message == null ? msg0 == null : message.equals(msg0));
            //@ check this.getCause() == null;
            Throwable c2 = new Error();
            boolean thrown = false;
            try { this.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
            //@ check !thrown && this.getCause() == c2;
        }
    }
}
