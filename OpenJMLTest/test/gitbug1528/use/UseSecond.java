// Second, which is declared in First.java, is used before First
public class UseSecond {
    public void t() {
        int g = Second.f;
        int j = Second.two();
        int k = First.one();
        //@ assert k == 1;
        //@ assert j == 2;
    }
}
