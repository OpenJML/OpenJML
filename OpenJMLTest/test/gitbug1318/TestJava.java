import java.util.concurrent.Phaser;

// A call of a library method that has no specifications and no .jml declaration (default
// assignable \everything) may change the value of a pure method (#1318).
// Phaser has no .jml file; if one is added, use another unspecified library method.
public class TestJava {
    public void pureValue(Lib x, Phaser p) {
        int n = x.get();
        p.arrive();
        //@ check x.get() == n;   // ERROR
    }

    public void field(Lib x, Phaser p) {
        int n = x.k;
        p.arrive();
        //@ check x.k == n;   // ERROR
    }
}
