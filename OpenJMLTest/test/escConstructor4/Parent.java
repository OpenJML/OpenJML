public class Parent {

  public /*@ nullable */ Object o;

  //-RAC@ ensures oo.isEqualTo(o);
  //@ pure
  public Parent(/*@ non_null*/ Object oo) {
     o = oo;
  }
}

