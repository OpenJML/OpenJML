public class UseRecords {
    public void implicit(String s) {
        Implicit r = new Implicit(3, s);
        //@ assert r.x() == 3 && r.s() == s;
        Implicit q = new Implicit(4, s);
        boolean b = r.equals(q);
        //@ assert !b;
    }

    public void compact() {
        Compact r = new Compact(3);
        //@ assert r.x() == 3;
        int n = r.next();
        //@ assert n == 4;
    }

    public void canonical() {
        Canonical r = new Canonical(3);
        //@ assert r.x() == 3;
        r = new Canonical();
        //@ assert r.x() == 0;
    }
}
