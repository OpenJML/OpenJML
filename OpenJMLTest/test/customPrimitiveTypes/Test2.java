import org.jmlspecs.lang.IJmlPrimitiveType;
//@ pure immutable nullable_by_default
abstract class testcol<T> implements IJmlPrimitiveType {
	
	//@ model public \bigint size;
	
	//@ public normal_behavior
	//@   ensures \result.size() == 0;
    //@   ensures (\forall S t;; !\result.contains(t));
	//@ skipesc
	//@ model public static helper no_state <S> testcol<S> empty();
		
	//@ public normal_behavior
	//@   ensures \result == size;
	//@ helper no_state
	//@ model abstract public \bigint size();
	
	//@ public normal_behavior
	//@   ensures \result.size == \old(size) + 1;
    //@   ensures \result.contains(t);
    //@   ensures \forall T tt; t != tt; \result.contains(tt) == this.contains(tt);
	//@ helper no_state
	abstract public testcol<T> add(T t);
	
	//@ public normal_behavior
	//@ helper no_state
	abstract public boolean contains(T t);
}

public class Test2<X> {
	
	//@ ensures (testcol.<X>empty().size() == 0);
	public void lemma21() {}
	
	//@ ensures c.add(x).add(xx).contains(x);
	public void lemma22(testcol<X> c, X x, X xx) {}
	
//	public void m(testtype t) {
//		//@ ghost testtype tt = t;
//		//@ assert tt.suc() == t.suc();
//	}
}
