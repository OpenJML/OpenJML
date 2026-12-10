// A \seq's length is never negative, whatever the \seq is (#1281)
import java.util.ArrayList;
public class SeqLength {
    //@ model public \seq<Integer> m;
    //@ ghost public \seq<Integer> g;

    public void field() {
        //@ assert 0 <= m.length;
        //@ assert 0 <= g.length;
    }

    public void library(/*@ non_null @*/ ArrayList<String> l) {
        //@ assert 0 <= l.values.length;
        //@ assert 0 <= l.size();
    }

    //@ model public void param(\seq<Integer> s) { assert 0 <= s.length; }

    public void local() {
        //@ ghost \seq<Integer> s = g;
        //@ assert 0 <= s.length;
    }

    // The axiom must not make an arbitrary \seq property provable
    public void notTooStrong() {
        //@ assert 1 <= g.length; // fails
    }
}
