public class C {
    public void client(D d) {
        //@ assert d.s == d.s;
    }

    public void client2(D d) {
        //@ assume d.s == 3;
        //@ assert d.s == 3;
    }
}
