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
}
