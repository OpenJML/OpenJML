// Trace readability (#505): callee locations, call preconditions, default 'requires true',
// library-spec lines, spec-case header wording, associated-location line
public class M {
    //@ requires k > -5;
    public void callFails(int k) {
        String s = "v" + k;
        int a = C.nospec(k);
        int b = C.pos(a);
    }

    //@ requires amt >= 0;
    //@ ensures \result > 0;
    public int ensFails(int amt) {
        return amt;
    }

    // a violated library precondition: the library's requires clauses are traced
    public int libFails(int[] a) {
        return java.util.Arrays.binarySearch(a, 5);
    }
}
