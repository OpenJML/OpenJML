// RAC of a conditional expression containing an untranslatable quantifier (#1214)
public class A {
    //@ static ghost Object so = (\forall int i; ; i >= 0) ? null : null;

    //@ requires (\forall int i; ; i >= 0) ? true : false;
    static void m() {}

    //@ requires b ? (\forall int i; ; i >= 0) : true;
    static void n(boolean b) {}

    public static void main(String[] args) {
        m();
        n(true);
        //@ ghost Object lo = (\forall int i; ; i >= 0) ? null : null;
        System.out.println("END");
    }
}
