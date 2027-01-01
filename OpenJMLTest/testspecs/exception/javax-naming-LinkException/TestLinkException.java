import javax.naming.*;

public class TestLinkException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_noargs();
        constant();
        values(new CompositeName(), "o", "x");
        strings();
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        LinkException obj = new LinkException(explanation);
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
        LinkException obj = new LinkException();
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
        NamingException obj = new LinkException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void values(Name n, Object o, String x) {
        LinkException e = new LinkException("m");
        e.setLinkResolvedName(n);
        e.setLinkRemainingName(n);
        e.setLinkResolvedObj(o);
        e.setLinkExplanation(x);
        //@ check e.getLinkResolvedName() != null && e.getLinkRemainingName() != null;
        //@ check e.getLinkResolvedObj() == o && e.getLinkExplanation() == x;
        e.setLinkResolvedName(null);
        e.setLinkRemainingName(null);
        e.setLinkResolvedObj(null);
        e.setLinkExplanation(null);
        //@ check e.getLinkResolvedName() == null && e.getLinkRemainingName() == null;
        //@ check e.getLinkResolvedObj() == null && e.getLinkExplanation() == null;
    }

    public static void strings() {
        LinkException e = new LinkException("m");
        String s = e.toString();
        String t = e.toString(true);
        //@ check s != null && t != null;
    }
}
