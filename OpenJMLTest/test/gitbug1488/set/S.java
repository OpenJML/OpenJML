public class S {
    //@ ghost static int g = 0;

    public static void main(String... args) {
        A x = new A();
        //@ set g = x.mf;
        //@ check g == 5; // OK; not reached if there is no value for x.mf
        System.out.println("END");
    }
}
