import java.math.BigInteger;
import java.util.List;

// Only java.math.BigInteger converts implicitly to \bigint and \real, not types whose names contain BigInteger (#1115)
class MyBigIntegerWrapper { }

public class T {
    //@ ghost \bigint g1 = new MyBigIntegerWrapper(); // error
    //@ ghost \real g2 = new MyBigIntegerWrapper(); // error
    //@ ghost \bigint g3 = BigInteger.ONE; // OK
    //@ ghost \real g4 = BigInteger.ONE; // OK

    void m(MyBigIntegerWrapper w, List<BigInteger> l, boolean b) {
        //@ ghost \bigint x1 = w; // error
        //@ ghost \real x2 = w; // error
        //@ ghost \bigint x3 = l; // error
        //@ ghost \bigint x4 = b ? w : new MyBigIntegerWrapper(); // error
    }
}
