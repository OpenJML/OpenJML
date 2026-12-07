import p.*;
import static p.X.*;
//@ model import q.X;
//@ model import static q.X.Q;

public class Test6 {
  X x;
  p.X xx = x; // OK
  boolean q = Q; // OK - Java sees only p.X.*
  //@ ghost X y;
  //@ ghost q.X yy = y; // OK
  //@ ghost int qq = Q; // OK - named model import beats the star import
}
