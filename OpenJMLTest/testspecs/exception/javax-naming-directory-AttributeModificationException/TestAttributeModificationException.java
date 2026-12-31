import javax.naming.NamingException;
import javax.naming.directory.*;

public class TestAttributeModificationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_String("m");
        construct_String(null);
        construct_noargs();
        constant();
        values(new ModificationItem[]{ new ModificationItem(DirContext.ADD_ATTRIBUTE, new BasicAttribute("a")) });
        System.out.println("DONE");
    }

    public static void construct_String(/*@ nullable */ String explanation) {
        AttributeModificationException obj = new AttributeModificationException(explanation);
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check (explanation == null ? msg0 == null : explanation.equals(msg0));
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getUnexecutedModifications() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void construct_noargs() {
        AttributeModificationException obj = new AttributeModificationException();
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 == null;
        //@ check obj.getCause() == null;
        //@ check obj.getResolvedName() == null;
        //@ check obj.getResolvedObj() == null;
        //@ check obj.getRemainingName() == null;
        //@ check obj.getUnexecutedModifications() == null;
        Throwable c2 = new Error();
        boolean thrown = false;
        try { obj.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown && obj.getCause() == c2;
    }

    public static void constant() {
        javax.naming.NamingException obj = new AttributeModificationException("abc");
        /*@ nullable */ String msg0 = obj.getMessage();
        //@ check msg0 != null && msg0.equals("abc") && msg0.length() == 3;
    }

    public static void values(ModificationItem[] m) {
        AttributeModificationException e = new AttributeModificationException("m");
        e.setUnexecutedModifications(m);
        //@ check e.getUnexecutedModifications() == m;
        String s = e.toString();
        //@ check s != null;
        e.setUnexecutedModifications(null);
        //@ check e.getUnexecutedModifications() == null;
    }
}
