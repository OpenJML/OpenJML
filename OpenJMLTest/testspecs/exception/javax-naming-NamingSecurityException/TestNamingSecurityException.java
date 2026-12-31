import javax.naming.*;

public class TestNamingSecurityException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        new Sub("m");
        new Sub((String) null);
        new Sub();
        System.out.println("DONE");
    }

    static class Sub extends NamingSecurityException {

        Sub(/*@ nullable */ String explanation) {
            super(explanation);
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
            //@ check this.getCause() == null;
            //@ check this.getResolvedName() == null;
            //@ check this.getResolvedObj() == null;
            //@ check this.getRemainingName() == null;
            Throwable c2 = new Error();
            boolean thrown = false;
            try { this.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
            //@ check !thrown && this.getCause() == c2;
        }

        Sub() {
            super();
            /*@ nullable */ String msg0 = this.getMessage();
            //@ check msg0 == null;
            //@ check this.getCause() == null;
            //@ check this.getResolvedName() == null;
            //@ check this.getResolvedObj() == null;
            //@ check this.getRemainingName() == null;
            Throwable c2 = new Error();
            boolean thrown = false;
            try { this.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
            //@ check !thrown && this.getCause() == c2;
        }
    }
}
