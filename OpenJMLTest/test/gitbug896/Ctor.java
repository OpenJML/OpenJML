// #896: a constructor without a body (only a model class's) is checked like any other method without a body
public class Ctor {
    /*@ public static model class M {
      @     public int v;
      @
      @     // OK
      @     public normal_behavior
      @       requires k > 0;
      @       assignable \nothing;
      @       ensures v == k;
      @     public M(int k);
      @
      @     // ERROR: ensures may dereference null
      @     public normal_behavior
      @       assignable \nothing;
      @       ensures v == o.v;
      @     public M(nullable M o);
      @ }
      @*/
}
