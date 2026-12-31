import java.net.*;

public class TestProtocolFamily {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        name(StandardProtocolFamily.INET);
        wrong_name(StandardProtocolFamily.INET);
        System.out.println("DONE");
    }

    public static void name(ProtocolFamily f) {
        String s = f.name();
        //@ check s != null;
    }

    public static void wrong_name(ProtocolFamily f) {
        String s = f.name();
        //@ check s == null;
    }
}
