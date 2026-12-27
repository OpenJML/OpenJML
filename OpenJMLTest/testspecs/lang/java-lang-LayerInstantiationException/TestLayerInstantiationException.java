public class TestLayerInstantiationException {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_String();
        construct_Throwable();
        construct_String_Throwable();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_String_1();
        wrong_construct_String_2();
        wrong_construct_String_3();
        wrong_construct_String_4();
        wrong_construct_String_5();
        wrong_construct_Throwable_1();
        wrong_construct_Throwable_2();
        wrong_construct_Throwable_3();
        wrong_construct_Throwable_4();
        wrong_construct_Throwable_5();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        RuntimeException s = e0;
    }

    public static void construct_String() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        LayerInstantiationException e1 = new LayerInstantiationException((String) null);
        /*@ nullable */ String msg3 = e1.getMessage(); //@ check msg3 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4 != null;
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        LayerInstantiationException e1 = new LayerInstantiationException((Throwable) null);
        /*@ nullable */ String msg5 = e1.getMessage(); //@ check msg5 == null;
        //@ check e1.getCause() == null;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check msg6.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        LayerInstantiationException e1 = new LayerInstantiationException((String) null, c);
        /*@ nullable */ String msg7 = e1.getMessage(); //@ check msg7 == null;
        //@ check e1.getCause() == c;
        LayerInstantiationException e2 = new LayerInstantiationException("m", (Throwable) null);
        /*@ nullable */ String msg8 = e2.getMessage(); //@ check msg8.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        LayerInstantiationException e0 = new LayerInstantiationException();
        /*@ nullable */ String msg9 = e0.getMessage();
        //@ check msg9 != null;
    }

    public static void wrong_construct_noargs_2() {
        LayerInstantiationException e0 = new LayerInstantiationException();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_1() {
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        /*@ nullable */ String msg10 = e0.getMessage();
        //@ check !msg10.equals("m");
    }

    public static void wrong_construct_String_2() {
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_String_3() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_4() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((String) null);
        /*@ nullable */ String msg11 = e1.getMessage();
        //@ check msg11 != null;
    }

    public static void wrong_construct_String_5() {
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((String) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_Throwable_1() {
        Throwable c = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        /*@ nullable */ String msg12 = e0.getMessage();
        //@ check msg12 == null;
    }

    public static void wrong_construct_Throwable_2() {
        Throwable c = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((Throwable) null);
        /*@ nullable */ String msg13 = e1.getMessage();
        //@ check msg13 != null;
    }

    public static void wrong_construct_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException(c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((Throwable) null);
        //@ check e1.getCause() != null;
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        /*@ nullable */ String msg14 = e0.getMessage();
        //@ check !msg14.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((String) null, c);
        /*@ nullable */ String msg15 = e1.getMessage();
        //@ check msg15 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e1 = new LayerInstantiationException((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e2 = new LayerInstantiationException("m", (Throwable) null);
        /*@ nullable */ String msg16 = e2.getMessage();
        //@ check !msg16.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        LayerInstantiationException e0 = new LayerInstantiationException("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        LayerInstantiationException e2 = new LayerInstantiationException("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }
}
