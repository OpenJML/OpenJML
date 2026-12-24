// #1366: expanding 'maps arr[*] \into objectState' at a call whose frame is objectState
// knows that the non-null field arr is non-null
public class TestJava {
    //@ public model \datagroup objectState;
    /*@ spec_public nullable */ private Object[] arr = new Object[10]; // nullable elements (#1372)
    //@ maps arr[*] \into objectState;

    //@ assignable objectState;
    public void set(int i, Object o) {}

    public void selfCall(Object x) {
        set(0, x);
    }

    //@ requires arr.length > 0;
    public void wrong(Object x) { // the call still havocs arr's elements
        set(0, x);
        //@ check arr[0] == \old(arr[0]);
    }
}

class Client {
    public static void call(TestJava v, Object x) {
        v.set(0, x);
    }
}
