// values() returns a new array on each call (#1126)
public class V {
    enum F { X, Y }
    public void fresh() {
        F[] a = F.values();
        F[] b = F.values();
        //@ assert a != b;
    }
    public void unaffected() {
        F[] a = F.values();
        a[0] = F.Y;
        F[] b = F.values();
        //@ assert b[0] == F.X;
    }
    public void model() {
        F[] a = F.values();
        //@ assert a.length == F._JMLvalues.length && a[1] == F._JMLvalues[1];
        a[1] = F.X;
        //@ assert F._JMLvalues[1] == F.Y;
    }
    public void aliased() {
        F[] a = F.values();
        a[0] = F.Y;
        F[] b = F.values();
        //@ assert b[0] == F.Y; // ERROR
    }
}
