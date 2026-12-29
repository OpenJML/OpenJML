// The same with user classes: a maps clause that links objects of the same group (#1352)
public class Links {
  static interface I<E> {
    //@ public model instance \seq<E> values; in objectState;
  }
  static interface L<E> extends I<E> {
    //@ public model instance nullable L<E> viewed;
    //@ maps viewed.values \into values;
    //@ public normal_behavior
    //@   assignable values;
    public void add();
    //@ public normal_behavior
    //@   assignable \nothing;
    //@   ensures \fresh(\result) && \result.viewed == this;
    public L<E> view();
  }
  static class C<E> implements L<E> {
    //@ public normal_behavior
    //@   ensures viewed == null;
    //@ pure skipesc // no body can establish a fact about a model field
    public C() {}
    public native void add();
    public native L<E> view();
  }
  static void toBacking() { C<Integer> c = new C<>(); L<Integer> v = c.view(); 
    //@ ghost \seq<Integer> o = c.values;
    v.add();
    //@ check c.values == o; // ERROR
  }
  static void unrelated() { C<Integer> c = new C<>(); C<Integer> d = new C<>();
    //@ ghost \seq<Integer> o = c.values;
    d.add();
    //@ check c.values == o; // OK
  }
  static void twoLevels() { C<Integer> c = new C<>(); L<Integer> v = c.view(); L<Integer> w = v.view();
    //@ ghost \seq<Integer> o = c.values;
    w.add();
    //@ check c.values == o; // ERROR
  }
  static void oneOfTwo() { C<Integer> c = new C<>(); L<Integer> v = c.view(); L<Integer> w = v.view();
    //@ ghost \seq<Integer> o = v.values;
    w.add();
    //@ check v.values == o; // ERROR
  }
  //@ requires l != k;
  static void params(L<Integer> l, L<Integer> k) {
    //@ ghost \seq<Integer> o = k.values;
    l.add();
    //@ check k.values == o; // ERROR
  }
  //@ requires l != k && l.viewed == null && k.viewed == null;
  static void paramsOK(L<Integer> l, L<Integer> k) {
    //@ ghost \seq<Integer> o = k.values;
    l.add();
    //@ check k.values == o; // OK
  }
  //@ assignable l.values;
  static void frame(L<Integer> l) { l.add(); } // OK
  //@ assignable l.objectState;
  static void frame2(L<Integer> l) { l.add(); } // OK
  //@ assignable \nothing;
  static void frame3(L<Integer> l) { l.add(); } // ERROR
  //@ requires l != k && l.viewed == null;
  static void paramsReverse(L<Integer> l, L<Integer> k) {
    //@ ghost \seq<Integer> o = k.values;
    l.add();
    //@ check k.values == o; // ERROR: k may be a view of l
  }
}
