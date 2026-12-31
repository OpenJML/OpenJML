// Trace lines for clauses in Test.jml must cite Test.jml, with the line of the clause there (#1503)
public class Test {
    public int f;

    public Test() { f = -1; }

    public int ens(int i) {
        return i;
    }

    public void sig(int i) {
        throw new RuntimeException();
    }

    public void inv() {
        f = -1;
    }

    public void con() {
        f = 0;
    }
}
