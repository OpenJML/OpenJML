// A ghost field whose initializer RAC cannot translate once crashed code generation (#1203)
public class A {
    //@ static ghost boolean sb = (\forall int i; ; i >= 0);
    //@ ghost boolean ib = (\forall int i; ; i >= 0);
    //@ static ghost long sd = \duration(true);
    //@ ghost long id = \duration(true);

    public static void main(String[] args) {
        new A();
        //@ check false; // reported
        System.out.println("END");
    }

    //@ static ghost boolean later = (\forall int i; ; i >= 0);
}
