public class Parent {

  public /*@ non_null */ Object o;

  //-RAC@ ensures o.isEqualTo(oo);
  //@ pure
  public Parent(/*@ non_null*/ Object oo) {
     o = oo;
  }
}

