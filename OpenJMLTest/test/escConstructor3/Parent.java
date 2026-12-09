public class Parent {

  public /*@ nullable */ Object o;

  //-RAC@ ensures o != null && o.isEqualTo(oo);
  //@ pure
  public Parent(/*@ non_null*/ Object oo) {
     o = oo;
  }
}

