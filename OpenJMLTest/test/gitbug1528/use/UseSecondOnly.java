// Nothing shows that Second is declared in First.java, so default specifications are used
public class UseSecondOnly {
    public void t() {
        int j = Second.two();
        //@ assert j == 2;
    }
}
