public class UseBasic {
    public void t() {
        int k = Basic.m();
        //@ assert k > 0;
        int w = Basic.wrong();
        //@ assert w == 9;
    }
}
