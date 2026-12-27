@org.jmlspecs.annotation.NullableByDefault
public class TestBoolean {

	@org.jmlspecs.annotation.SkipEsc
	public static void main(String... args) {
		esc(true,true);
		wrong_esc_1(true,true);
		wrong_esc_2(true,true);
		wrong_esc_3(true,true);
		wrong_esc_4(true,true);
		wrong_esc_5(true,true);
		wrong_esc_6(true,true);
		wrong_esc_7(true,true);
		wrong_esc_8(true,true);
		wrong_esc_9(true,true);
		wrong_esc_10(true,true);
		wrong_esc_11(true,true);
		wrong_esc_12(true,true);
		wrong_esc_13(true,true);
		wrong_esc_14(true,true);
		wrong_esc_15(true,true);
		wrong_esc_16(true,true);
		wrong_esc_17(true,true);
		wrong_esc_18(true,true);
		wrong_esc_19(true,true);
		wrong_esc_20(true,true);
		wrong_esc_21(true,true);
		wrong_esc_22(true,true);
		wrong_esc_23(true,true);
		wrong_esc_24(true,true);
		wrong_esc_25(true,true);
		wrong_esc_26(true,true);
		wrong_esc_27(true,true);
		wrong_esc_28(true,true);
		wrong_esc_29(true,true);
		escStatic(true, false);
		wrong_escStatic_1(true, false);
		wrong_escStatic_2(true, false);
		wrong_escStatic_3(true, false);
		wrong_escStatic_4(true, false);
		wrong_escStatic_5(true, false);
		wrong_escStatic_6(true, false);
		wrong_escStatic_7(true, false);
	}
	
	public static void esc(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check p ==> t == Boolean.TRUE;
		// @ check q ==> f == Boolean.FALSE;
		//@ check t != null;
		//@ check f != null;
		
		//@ check t.booleanValue();
		//@ check !f.booleanValue();
		
        //-RAC@ show t.theBoolean, f.theBoolean, Boolean.TRUE.theBoolean, Boolean.FALSE.theBoolean;
        //-RAC@ show Boolean.TRUE_HC, Boolean.FALSE_HC;
		//-RAC@ show t.hashCode(), f.hashCode(), Boolean.TRUE.hashCode(), Boolean.FALSE.hashCode();
		//@ check t.hashCode() != f.hashCode();
		//@ check t.hashCode() == Boolean.TRUE.hashCode();
		//@ check f.hashCode() == Boolean.FALSE.hashCode();
		
		//@ check t.equals(t);
		//@ check f.equals(f);
		//@ check !t.equals(f);
		//@ check !t.equals(null);
		//@ check !f.equals(null);
		
		// FIXME - behavior of toString()
		// FIXME - behavior of Boolean(String)
		
		/*+RAC@
		 @ check t.toString().equals("true");
		 @ check f.toString().equals("false");
		 @ check Boolean.valueOf("true");
		 @ check Boolean.valueOf("True");
		 @ check Boolean.valueOf("TRUE");
		 @ check Boolean.valueOf("truE");
		 @ check !Boolean.valueOf("false");
		 @ check !Boolean.valueOf(null);
		 @ check !Boolean.valueOf("");
		 @ check !Boolean.valueOf("abc");
		 */
		
		// static operations
		
		Boolean tt = Boolean.valueOf(true);
		Boolean ttt = Boolean.valueOf(true);
		Boolean ff = Boolean.valueOf(false);
		Boolean fff = Boolean.valueOf(false);
		
		//@ check tt.booleanValue();
		//@ check !ff.booleanValue();
		
		//@ check tt == ttt;
		//@ check ff == fff;
		
		// FIXME behavior of valueOf(String)
		// FIXME behavior of getBoolean(String) -- applies to system properties
		// FIXME behavior of toString(boolean)
		
		/*+RAC@
		 @ check Boolean.valueOf("true");
		 @ check Boolean.valueOf("True");
		 @ check !Boolean.valueOf("false");
		 @ check !Boolean.valueOf(null);
		 @ check Boolean.toString(true).equals("true");
		 @ check Boolean.toString(false).equals("false");
		 */
		
		// Types
		
		//@ check \typeof(tt) == \type(Boolean);
		//@ check \typeof(ff) != \type(Integer);
		//@ check \typeof(t) != \type(Object);
		//@ check Boolean.TYPE == boolean.class;
		
		// Comparison
		
		//@ check Boolean.compare(true,true) == 0;
		//@ check Boolean.compare(false,false) == 0;
		//@ check Boolean.compare(true,false) > 0;
		//@ check Boolean.compare(false,true) < 0;
		
		//@ check t.compareTo(t) == 0;
		//@ check f.compareTo(f) == 0;
		//@ check t.compareTo(f) > 0;
		//@ check f.compareTo(t) < 0;
		
	}

    public static void escStatic(boolean p, boolean q) {
        //@ check Boolean.hashCode(true) == Boolean.TRUE.hashCode();
        //@ check Boolean.hashCode(false) == Boolean.FALSE.hashCode();
        //@ check Boolean.hashCode(p) != Boolean.hashCode(!p);
        //@ check Boolean.logicalAnd(p, q) == (p && q);
        //@ check Boolean.logicalOr(p, q) == (p || q);
        //@ check Boolean.logicalXor(p, q) == (p != q);
        //@ check Boolean.logicalXor(p, p) == false;
    }

	public static void wrong_esc_1(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check !(p ==> t == Boolean.TRUE);
	}

	public static void wrong_esc_2(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		// @ check q ==> f == Boolean.FALSE;
		//@ check t == null;
	}

	public static void wrong_esc_3(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		// @ check q ==> f == Boolean.FALSE;
		//@ check f == null;
	}

	public static void wrong_esc_4(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check !t.booleanValue();
	}

	public static void wrong_esc_5(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		//@ check f.booleanValue();
	}

	public static void wrong_esc_6(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check t.hashCode() == f.hashCode();
	}

	public static void wrong_esc_7(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check t.hashCode() != Boolean.TRUE.hashCode();
	}

	public static void wrong_esc_8(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		//@ check f.hashCode() != Boolean.FALSE.hashCode();
	}

	public static void wrong_esc_9(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check !t.equals(t);
	}

	public static void wrong_esc_10(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		//@ check !f.equals(f);
	}

	public static void wrong_esc_11(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check t.equals(f);
	}

	public static void wrong_esc_12(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check t.equals(null);
	}

	public static void wrong_esc_13(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		//@ check f.equals(null);
	}

	public static void wrong_esc_14(boolean p, boolean q) {
		Boolean tt = Boolean.valueOf(true);
		//@ check !tt.booleanValue();
	}

	public static void wrong_esc_15(boolean p, boolean q) {
		Boolean ff = Boolean.valueOf(false);
		//@ check ff.booleanValue();
	}

	public static void wrong_esc_16(boolean p, boolean q) {
		Boolean tt = Boolean.valueOf(true);
		Boolean ttt = Boolean.valueOf(true);
		//@ check tt != ttt;
	}

	public static void wrong_esc_17(boolean p, boolean q) {
		Boolean ff = Boolean.valueOf(false);
		Boolean fff = Boolean.valueOf(false);
		//@ check ff != fff;
	}

	public static void wrong_esc_18(boolean p, boolean q) {
		Boolean tt = Boolean.valueOf(true);
		//@ check !(\typeof(tt) == \type(Boolean));
	}

	public static void wrong_esc_19(boolean p, boolean q) {
		Boolean ff = Boolean.valueOf(false);
		//@ check !(\typeof(ff) != \type(Integer));
	}

	public static void wrong_esc_20(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check !(\typeof(t) != \type(Object));
	}

	public static void wrong_esc_21(boolean p, boolean q) {
		//@ check Boolean.TYPE != boolean.class;
	}

	public static void wrong_esc_22(boolean p, boolean q) {
		//@ check !(Boolean.compare(true,true) == 0);
	}

	public static void wrong_esc_23(boolean p, boolean q) {
		//@ check !(Boolean.compare(false,false) == 0);
	}

	public static void wrong_esc_24(boolean p, boolean q) {
		//@ check !(Boolean.compare(true,false) > 0);
	}

	public static void wrong_esc_25(boolean p, boolean q) {
		//@ check !(Boolean.compare(false,true) < 0);
	}

	public static void wrong_esc_26(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		//@ check t.compareTo(t) != 0;
	}

	public static void wrong_esc_27(boolean p, boolean q) {
		Boolean f = Boolean.FALSE;
		//@ check f.compareTo(f) != 0;
	}

	public static void wrong_esc_28(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check !(t.compareTo(f) > 0);
	}

	public static void wrong_esc_29(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check !(f.compareTo(t) < 0);
	}

    public static void wrong_escStatic_1(boolean p, boolean q) {
        //@ check Boolean.hashCode(true) != Boolean.TRUE.hashCode();
    }

    public static void wrong_escStatic_2(boolean p, boolean q) {
        //@ check Boolean.hashCode(false) != Boolean.FALSE.hashCode();
    }

    public static void wrong_escStatic_3(boolean p, boolean q) {
        //@ check !(Boolean.hashCode(p) != Boolean.hashCode(!p));
    }

    public static void wrong_escStatic_4(boolean p, boolean q) {
        //@ check !(Boolean.logicalAnd(p, q) == (p && q));
    }

    public static void wrong_escStatic_5(boolean p, boolean q) {
        //@ check !(Boolean.logicalOr(p, q) == (p || q));
    }

    public static void wrong_escStatic_6(boolean p, boolean q) {
        //@ check !(Boolean.logicalXor(p, q) == (p != q));
    }

    public static void wrong_escStatic_7(boolean p, boolean q) {
        //@ check !(Boolean.logicalXor(p, p) == false);
    }
}
