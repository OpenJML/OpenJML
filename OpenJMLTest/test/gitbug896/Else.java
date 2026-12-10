// #896: checking a requires against its case's reads must not disturb \else
public class Else {
    public boolean b, c;

    //@ public normal_behavior
    //@   requires b;
    //@   ensures \result;
    //@ also public normal_behavior
    //@   requires !b && c;
    //@   reads b, c;
    //@   ensures \result;
    //@ also public normal_behavior
    //@   requires \else;
    //@   ensures !\result;
    //@ pure
    public boolean m() {
        if (b) return true;
        return c;
    }
}
