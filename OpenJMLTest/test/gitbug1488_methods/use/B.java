public class B {
    //@ ghost static int g = 0;
    public static void main(String... args) {
        A x = new D();
        //@ check x.mm() == 10;
        //@ check x.nobody() == 11;
        //@ check x.abs() == 12;
        //@ set g = x.mm();
        //@ check g == 5; // OK; not reached if there is no value
        System.out.println("END");
    }
}
