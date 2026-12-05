import static p.X.Q;   // Q is boolean
//@ model import static q.X.Q; // Q is int

public class Test5 {
  boolean qq = Q; // OK - Java sees only p.X.Q
  //@ ghost int qqq = Q; // ERROR - ambiguous: both are named imports
  //@ ghost boolean b = Q; // ERROR - ambiguous
}
