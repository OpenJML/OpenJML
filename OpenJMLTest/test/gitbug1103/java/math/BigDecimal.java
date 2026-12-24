// A minimal stub of java.math.BigDecimal, compiled from source into java.base (#1103). The specs of the JML runtime
// class org.jmlspecs.lang.internal.real, which has BigDecimal parameters, are loaded before this class's supertypes
// are entered; the interfaces of the erased type must not be cached as empty, else BigDecimal is not a Comparable in
// the SMT type axioms and the path after 'new BigDecimal()' is infeasible. The real BigDecimal.java shows the same
// bug (valueOf(double) is infeasible), but the library BigDecimal.jml cannot be used with a stub (#1375).
package java.math;

public class BigDecimal implements Comparable<BigDecimal> {
    public static BigDecimal make() {
        BigDecimal b = new BigDecimal();
        //@ reachable;
        return b;
    }

    public int compareTo(BigDecimal o) { return 0; }
}
