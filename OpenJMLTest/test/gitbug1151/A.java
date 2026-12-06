// RAC cannot bound these quantifiers; it once gave them a stale value instead of skipping them (#1151)
public class A {
    //@ ensures (\exists int z; z % 2 == 0; z == 0);
    public static void m1() {}

    //@ ensures !(\exists int z; z % 2 == 0; z == 0);
    public static void m2() {}

    // A ghost initializer that RAC cannot evaluate skips the declaration and the JML that uses it,
    // not the rest of the method
    //@ ensures \result == 1;
    public static int m3() {
        //@ ghost boolean b = (\forall int i; ; i >= 0);
        //@ check b; // skipped
        //@ check false; // reported
        return 2; // postcondition failure reported
    }

    public static void main(String[] args) {
        m1();
        m2();
        m3();
        System.out.println("END");
    }
}
