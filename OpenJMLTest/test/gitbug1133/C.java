// A reference to a class that has only a .jml file (no .java or binary) reports
// 'cannot find symbol' without an internal error (#1133)
public class C {
    public void m() {
        //@ assert E.A != null;
    }
}
