import p.*;
import static p.X.*;
//@ model import q.X;
//@ model import static q.X.*;

public class Test7 {
  X x;
  p.X xx = x; // OK
  boolean q = Q; // OK - Java sees only p.X.*
  //@ ghost X y;
  //@ ghost q.X yy = y; // OK
  //@ ghost int qq = Q; // ERROR - ambiguous: both are star imports
}
