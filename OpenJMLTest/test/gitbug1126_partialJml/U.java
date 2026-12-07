// E.jml declares only B; B's ordinal is still 1, its position in E.java (#1126)
public class U {
    public void ordinal() {
        //@ assert E.B.ordinal() == 1;
        //@ assert E.A != E.C;
    }
    public void wrongOrdinal() {
        //@ assert E.B.ordinal() == 0; // ERROR
    }
}
