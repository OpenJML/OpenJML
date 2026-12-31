import java.net.*;

public class TestDatagramSocketImplFactory {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() {
        create(null);
        wrong_create(null);
    }

    public static void create(DatagramSocketImplFactory f) {
        DatagramSocketImpl i = f.createDatagramSocketImpl();
        //@ check i != null;
    }

    public static void wrong_create(DatagramSocketImplFactory f) {
        DatagramSocketImpl i = f.createDatagramSocketImpl();
        //@ check i == null;
    }
}
