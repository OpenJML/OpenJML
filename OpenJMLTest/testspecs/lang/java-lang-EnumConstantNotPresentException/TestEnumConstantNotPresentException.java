public class TestEnumConstantNotPresentException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_Class_String();
        wrong_construct_Class_String();
        System.out.println("DONE");
    }

    @SuppressWarnings("rawtypes")
    public static void construct_Class_String() {
        Throwable c2 = new RuntimeException();
        Class<? extends Enum> t = java.math.RoundingMode.class;
        EnumConstantNotPresentException e0 = new EnumConstantNotPresentException(t, "X");
        //@ check e0.enumType() == t;
        //@ check e0.constantName() == "X";
        //@ check e0.getMessage() != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        EnumConstantNotPresentException e1 = new EnumConstantNotPresentException(t, null);
        //@ check e1.enumType() == t;
        //@ check e1.constantName() == null;
        //@ check e1.getMessage() != null;
        //@ check e1.getCause() == null;
        thrown = false;
        try { new EnumConstantNotPresentException(null, "X"); } catch (NullPointerException x) { thrown = true; }
        //@ check thrown;
    }

    @SuppressWarnings("rawtypes")
    public static void wrong_construct_Class_String() {
        Throwable c2 = new RuntimeException();
        Class<? extends Enum> t = java.math.RoundingMode.class;
        EnumConstantNotPresentException e0 = new EnumConstantNotPresentException(t, "X");
        //@ check e0.enumType() != t;
        //@ check e0.constantName() != "X";
        //@ check e0.getMessage() == null;
        //@ check e0.getCause() != null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
        EnumConstantNotPresentException e1 = new EnumConstantNotPresentException(t, null);
        //@ check e1.enumType() != t;
        //@ check e1.constantName() != null;
        //@ check e1.getMessage() == null;
        //@ check e1.getCause() != null;
        thrown = false;
        try { new EnumConstantNotPresentException(null, "X"); } catch (NullPointerException x) { thrown = true; }
        //@ check !thrown;
    }
}
