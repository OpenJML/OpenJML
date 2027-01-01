// Each method has one false assertion, so that the specifications in the .java files are seen to be consistent
public class UseWrong {
    public void implicit(String s) {
        Implicit r = new Implicit(3, s);
        boolean b = r.equals(new Implicit(4, s));
        //@ assert b;
    }

    public void compact() {
        int n = new Compact(3).next();
        //@ assert n == 5;
    }

    public void second() {
        int j = Second.two();
        int k = First.one();
        //@ assert j == k;
    }

    public void members(Members m) {
        int j = m.get();
        //@ assert j == Members.same(2);
    }
}
