import javax.naming.*;

public class TestMalformedLinkException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_noargs();
        constant();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        MalformedLinkException obj = new MalformedLinkException(explanation);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getLinkResolvedName() == null;
        //@ check obj.getLinkResolvedObj() == null;
        //@ check obj.getLinkRemainingName() == null;
        //@ check obj.getLinkExplanation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_noargs() {
        MalformedLinkException obj = new MalformedLinkException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getLinkResolvedName() == null;
        //@ check obj.getLinkResolvedObj() == null;
        //@ check obj.getLinkRemainingName() == null;
        //@ check obj.getLinkExplanation() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        LinkException obj = new MalformedLinkException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }
}
