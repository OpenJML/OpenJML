// With --check-feasibility=all, an infeasible method reports the implicit return and the program exit
// at its closing brace (#1194)
public class TestJava {
  public void ma(Object o) {
    //@ assume \typeof(this) == \type(Object);
    //@ assert false;
  }
}
