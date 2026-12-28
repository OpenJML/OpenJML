public class TestAssertionError {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct_noargs();
        construct_boolean();
        construct_char();
        construct_int();
        construct_long();
        construct_float();
        construct_double();
        construct_String_Throwable();
        construct_Object();
        wrong_construct_noargs_1();
        wrong_construct_noargs_2();
        wrong_construct_noargs_3();
        wrong_construct_boolean_1();
        wrong_construct_boolean_2();
        wrong_construct_boolean_3();
        wrong_construct_char_1();
        wrong_construct_char_2();
        wrong_construct_char_3();
        wrong_construct_int_1();
        wrong_construct_int_2();
        wrong_construct_int_3();
        wrong_construct_long_1();
        wrong_construct_long_2();
        wrong_construct_long_3();
        wrong_construct_float_1();
        wrong_construct_float_2();
        wrong_construct_float_3();
        wrong_construct_double_1();
        wrong_construct_double_2();
        wrong_construct_double_3();
        wrong_construct_String_Throwable_1();
        wrong_construct_String_Throwable_2();
        wrong_construct_String_Throwable_3();
        wrong_construct_String_Throwable_4();
        wrong_construct_String_Throwable_5();
        wrong_construct_String_Throwable_6();
        wrong_construct_String_Throwable_7();
        wrong_construct_Object_1();
        wrong_construct_Object_2();
        wrong_construct_Object_3();
        wrong_construct_Object_4();
        wrong_construct_Object_5();
        wrong_construct_Object_6();
        wrong_construct_Object_7();
        wrong_construct_Object_8();
        wrong_construct_Object_9();
        wrong_construct_Object_10();
        System.out.println("DONE");
    }

    public static void construct_noargs() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError();
        /*@ nullable */ String msg1 = e0.getMessage(); //@ check msg1 == null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        java.lang.Error s = e0;
    }

    public static void construct_boolean() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(true);
        /*@ nullable */ String msg2 = e0.getMessage(); //@ check msg2 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_char() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError('x');
        /*@ nullable */ String msg3 = e0.getMessage(); //@ check msg3 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_int() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5);
        /*@ nullable */ String msg4 = e0.getMessage(); //@ check msg4 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_long() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5L);
        /*@ nullable */ String msg5 = e0.getMessage(); //@ check msg5 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_float() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5f);
        /*@ nullable */ String msg6 = e0.getMessage(); //@ check msg6 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_double() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5);
        /*@ nullable */ String msg7 = e0.getMessage(); //@ check msg7 != null;
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
    }

    public static void construct_String_Throwable() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        /*@ nullable */ String msg8 = e0.getMessage(); //@ check msg8.equals("m");
        //@ check e0.getCause() == c;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e0.getCause() == c;
        AssertionError e1 = new AssertionError((String) null, c);
        /*@ nullable */ String msg9 = e1.getMessage(); //@ check msg9 == null;
        //@ check e1.getCause() == c;
        AssertionError e2 = new AssertionError("m", (Throwable) null);
        /*@ nullable */ String msg10 = e2.getMessage(); //@ check msg10.equals("m");
        //@ check e2.getCause() == null;
    }

    public static void construct_Object() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        /*@ nullable */ String msg11 = e0.getMessage(); //@ check msg11.equals("m");
        //@ check e0.getCause() == null;
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !thrown & e0.getCause() == c2;
        AssertionError e1 = new AssertionError((Object) c);
        /*@ nullable */ String msg12 = e1.getMessage(); //@ check msg12 != null;
        //@ check e1.getCause() == c;
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check thrown & e1.getCause() == c;
        AssertionError e2 = new AssertionError(new Object());
        /*@ nullable */ String msg13 = e2.getMessage(); //@ check msg13 != null;
        //@ check e2.getCause() == null;
        AssertionError e3 = new AssertionError((Object) null);
        /*@ nullable */ String msg14 = e3.getMessage(); //@ check msg14 != null;
        //@ check e3.getCause() == null;
    }

    public static void wrong_construct_noargs_1() {
        AssertionError e0 = new AssertionError();
        /*@ nullable */ String msg15 = e0.getMessage();
        //@ check msg15 != null;
    }

    public static void wrong_construct_noargs_2() {
        AssertionError e0 = new AssertionError();
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_noargs_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError();
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_boolean_1() {
        AssertionError e0 = new AssertionError(true);
        /*@ nullable */ String msg16 = e0.getMessage();
        //@ check msg16 == null;
    }

    public static void wrong_construct_boolean_2() {
        AssertionError e0 = new AssertionError(true);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_boolean_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(true);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_char_1() {
        AssertionError e0 = new AssertionError('x');
        /*@ nullable */ String msg17 = e0.getMessage();
        //@ check msg17 == null;
    }

    public static void wrong_construct_char_2() {
        AssertionError e0 = new AssertionError('x');
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_char_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError('x');
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_int_1() {
        AssertionError e0 = new AssertionError(5);
        /*@ nullable */ String msg18 = e0.getMessage();
        //@ check msg18 == null;
    }

    public static void wrong_construct_int_2() {
        AssertionError e0 = new AssertionError(5);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_int_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_long_1() {
        AssertionError e0 = new AssertionError(5L);
        /*@ nullable */ String msg19 = e0.getMessage();
        //@ check msg19 == null;
    }

    public static void wrong_construct_long_2() {
        AssertionError e0 = new AssertionError(5L);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_long_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(5L);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_float_1() {
        AssertionError e0 = new AssertionError(1.5f);
        /*@ nullable */ String msg20 = e0.getMessage();
        //@ check msg20 == null;
    }

    public static void wrong_construct_float_2() {
        AssertionError e0 = new AssertionError(1.5f);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_float_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5f);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_double_1() {
        AssertionError e0 = new AssertionError(1.5);
        /*@ nullable */ String msg21 = e0.getMessage();
        //@ check msg21 == null;
    }

    public static void wrong_construct_double_2() {
        AssertionError e0 = new AssertionError(1.5);
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_double_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError(1.5);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_String_Throwable_1() {
        Throwable c = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        /*@ nullable */ String msg22 = e0.getMessage();
        //@ check !msg22.equals("m");
    }

    public static void wrong_construct_String_Throwable_2() {
        Throwable c = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        //@ check e0.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_3() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e0.getCause() == c);
    }

    public static void wrong_construct_String_Throwable_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((String) null, c);
        /*@ nullable */ String msg23 = e1.getMessage();
        //@ check msg23 != null;
    }

    public static void wrong_construct_String_Throwable_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((String) null, c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_String_Throwable_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e2 = new AssertionError("m", (Throwable) null);
        /*@ nullable */ String msg24 = e2.getMessage();
        //@ check !msg24.equals("m");
    }

    public static void wrong_construct_String_Throwable_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError("m", c);
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e2 = new AssertionError("m", (Throwable) null);
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Object_1() {
        AssertionError e0 = new AssertionError((Object) "m");
        /*@ nullable */ String msg25 = e0.getMessage();
        //@ check !msg25.equals("m");
    }

    public static void wrong_construct_Object_2() {
        AssertionError e0 = new AssertionError((Object) "m");
        //@ check e0.getCause() != null;
    }

    public static void wrong_construct_Object_3() {
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(!thrown & e0.getCause() == c2);
    }

    public static void wrong_construct_Object_4() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        /*@ nullable */ String msg26 = e1.getMessage();
        //@ check msg26 == null;
    }

    public static void wrong_construct_Object_5() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        //@ check e1.getCause() != c;
    }

    public static void wrong_construct_Object_6() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        //@ check !(thrown & e1.getCause() == c);
    }

    public static void wrong_construct_Object_7() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e2 = new AssertionError(new Object());
        /*@ nullable */ String msg27 = e2.getMessage();
        //@ check msg27 == null;
    }

    public static void wrong_construct_Object_8() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e2 = new AssertionError(new Object());
        //@ check e2.getCause() != null;
    }

    public static void wrong_construct_Object_9() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e3 = new AssertionError((Object) null);
        /*@ nullable */ String msg28 = e3.getMessage();
        //@ check msg28 == null;
    }

    public static void wrong_construct_Object_10() {
        Throwable c = new RuntimeException();
        Throwable c2 = new RuntimeException();
        AssertionError e0 = new AssertionError((Object) "m");
        boolean thrown = false;
        try { e0.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e1 = new AssertionError((Object) c);
        thrown = false;
        try { e1.initCause(c2); } catch (IllegalStateException x) { thrown = true; }
        AssertionError e3 = new AssertionError((Object) null);
        //@ check e3.getCause() != null;
    }
}
