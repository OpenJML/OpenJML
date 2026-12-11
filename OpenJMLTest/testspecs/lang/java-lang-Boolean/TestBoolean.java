@org.jmlspecs.annotation.NullableByDefault
public class TestBoolean {

	@org.jmlspecs.annotation.SkipEsc
	public static void main(String... args) {
		esc(true,true);
		wrong_esc(true,true);
		escStatic(true, false);
		wrong_escStatic(true, false);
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

	public static void wrong_esc(boolean p, boolean q) {
		Boolean t = Boolean.TRUE;
		Boolean f = Boolean.FALSE;
		//@ check !(p ==> t == Boolean.TRUE);
		// @ check q ==> f == Boolean.FALSE;
		//@ check t == null;
		//@ check f == null;
		
		//@ check !t.booleanValue();
		//@ check f.booleanValue();
		
		//@ check t.hashCode() == f.hashCode();
		//@ check t.hashCode() != Boolean.TRUE.hashCode();
		//@ check f.hashCode() != Boolean.FALSE.hashCode();
		
		//@ check !t.equals(t);
		//@ check !f.equals(f);
		//@ check t.equals(f);
		//@ check t.equals(null);
		//@ check f.equals(null);
		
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
		
		//@ check !tt.booleanValue();
		//@ check ff.booleanValue();
		
		//@ check tt != ttt;
		//@ check ff != fff;
		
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
		
		//@ check !(\typeof(tt) == \type(Boolean));
		//@ check !(\typeof(ff) != \type(Integer));
		//@ check !(\typeof(t) != \type(Object));
		//@ check Boolean.TYPE != boolean.class;
		
		// Comparison
		
		//@ check !(Boolean.compare(true,true) == 0);
		//@ check !(Boolean.compare(false,false) == 0);
		//@ check !(Boolean.compare(true,false) > 0);
		//@ check !(Boolean.compare(false,true) < 0);
		
		//@ check t.compareTo(t) != 0;
		//@ check f.compareTo(f) != 0;
		//@ check !(t.compareTo(f) > 0);
		//@ check !(f.compareTo(t) < 0);
		
	}

    public static void wrong_escStatic(boolean p, boolean q) {
        //@ check Boolean.hashCode(true) != Boolean.TRUE.hashCode();
        //@ check Boolean.hashCode(false) != Boolean.FALSE.hashCode();
        //@ check !(Boolean.hashCode(p) != Boolean.hashCode(!p));
        //@ check !(Boolean.logicalAnd(p, q) == (p && q));
        //@ check !(Boolean.logicalOr(p, q) == (p || q));
        //@ check !(Boolean.logicalXor(p, q) == (p != q));
        //@ check !(Boolean.logicalXor(p, p) == false);
    }
}
