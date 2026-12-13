import java.math.BigInteger;

// Conversions that javac's rules do not permit for \bigint and \real (#1298)
public class B {
    //@ requires i != null && d != null && bi != null && o != null;
    public static void m(Integer i, Double d, BigInteger bi, Object o, int k, double dd, boolean b) {
        //@ ghost \bigint g = 3;
        //@ ghost \real rr = 1.5;
        //@ ghost Integer i1 = (Integer)g; // ERROR: no narrowing then boxing
        //@ ghost Double d1 = (Double)rr; // ERROR
        //@ ghost Object o1 = (Object)g; // ERROR: JML values are not boxed
        //@ ghost BigInteger b1 = (BigInteger)g; // ERROR
        //@ ghost \bigint g1 = (\bigint)o; // ERROR
        //@ ghost \bigint g2 = (\bigint)b; // ERROR
        //@ ghost \bigint g3 = g + dd; // ERROR: \real result
        //@ ghost \bigint g4 = d; // ERROR: Double does not convert to \bigint
        //@ ghost \bigint g5 = rr; // ERROR
        //@ ghost Integer i2 = g; // ERROR
        //@ ghost long l1 = g; // ERROR
        //@ ghost double d2 = g; // ERROR: \bigint does not widen to double
        //@ ghost \real[] ra = new \bigint[2]; // ERROR: arrays are invariant, as for primitive elements
        //@ ghost boolean e1 = g == o; // ERROR
    }
}
