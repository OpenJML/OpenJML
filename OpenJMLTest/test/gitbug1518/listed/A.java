// Only this folder is listed. Early.java and Late.java, in ../lib, are read implicitly: their
// specifications are used here, but their methods are not verified (#1518).
public class A {
    // Early is loaded when A is entered, Late not until these bodies are attributed
    public void ok(Early e) {
        int i = Early.wrong();
        int j = Late.wrong();
        //@ assert i > 0 && j > 0;
    }

    public void bad() {
        int i = Late.wrong();
        //@ assert i > 10; // ERROR
    }
}

// Not public, but in a listed file
class Other {
    //@ ensures \result > 0;
    public int bad() { return -1; } // ERROR
}
