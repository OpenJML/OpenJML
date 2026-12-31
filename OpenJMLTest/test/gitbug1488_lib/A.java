import java.security.spec.X509EncodedKeySpec;

// Model fields declared only in library specs: there is no code for them. That is reported for JML written here and
// for the clauses of the library specs themselves (e.g. those of the constructor and getEncoded)
public class A {
    public X509EncodedKeySpec key = new X509EncodedKeySpec(new byte[]{1,2});
    //@ public invariant key._bytes.length == 3;

    //@ requires k._bytes.length == 4;
    //@ ensures k._bytes.length == 5;
    static void m(X509EncodedKeySpec k) { System.out.println("m " + k.getEncoded().length); }

    //@ ensures \old(k._bytes.length) == 6;
    static void old(X509EncodedKeySpec k) {}

    public static void main(String... args) {
        X509EncodedKeySpec k = new X509EncodedKeySpec(new byte[]{1,2});
        //@ check k._bytes.length == 7;
        //@ assert k._bytes != null && false;
        m(k);
        old(k);
        new A();
        //@ loop_invariant k._bytes.length == 8;
        for (int i = 0; i < 1; i++) {}
        Integer five = 5;
        //@ check five.theInteger == 9;
        //@ check java.security.MessageDigest.SHA256_SIZE == 10; // false: the value of a constant is known
        try {
            ghost(five);
        } catch (Error e) {
            System.out.println("Caught " + e.getClass());
        }
    }

    // Not skipped, since a later use of z would be wrong
    static void ghost(Integer five) {
        //@ ghost int z = five.theInteger;
        System.out.println("NOT REACHED");
    }
}
