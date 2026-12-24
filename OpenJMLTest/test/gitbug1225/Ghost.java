// JML functions in either branch of a conditional in a ghost initializer: attribution and ESC (#1225)
public class Ghost {
    //@ requires a != null && 0 <= v < 100;
    public void m(boolean p, int v, int[] a) {
        //@ ghost int g1 = p ? \java_math(v+1) : 0;
        //@ ghost int g2 = p ? 0 : (\java_math(v+1));
        //@ ghost boolean g3 = p ? \nonnullelements(a) : true;
        //@ ghost long g4 = p ? \old(v) : 0L;
        //@ ghost \bigint g5 = p ? \bigint_math(v+1) : 0;
        //@ assert g1 == (p ? v+1 : 0);
        //@ assert g2 == (p ? 0 : v+1);
        //@ assert g4 == (p ? v : 0);
        //@ assert g5 == (p ? v+1 : 0);
        //@ assert g1 == 0; // ERROR
    }
}
