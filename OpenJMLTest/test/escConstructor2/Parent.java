public class Parent {

  public /*@ nullable */ Object o;

  //-RAC@ ensures o.isEqualTo(oo);
  //@ pure
  public Parent(/*@ non_null*/ Object oo) {
     o = oo;
  }
}

