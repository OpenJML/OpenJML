import java.net.*;

public class TestSocketOptions {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        values();
        wrong_values();
        use(new Options());
        wrong_use(new Options());
        System.out.println("DONE");
    }

    static class Options implements SocketOptions {
        public Options() { }
        public void setOption(int optID, /*@ nullable */ Object value) { }
        public /*@ nullable */ Object getOption(int optID) { return null; }
    }

    public static void values() {
        int t = SocketOptions.SO_TIMEOUT, l = SocketOptions.SO_LINGER;
        //@ check t == 0x1006 & l == 128;
    }

    public static void wrong_values() {
        int t = SocketOptions.SO_TIMEOUT, l = SocketOptions.SO_LINGER;
        //@ check !(t == 0x1006 & l == 128);
    }

    public static void use(SocketOptions s) throws java.io.IOException {
        s.setOption(SocketOptions.SO_TIMEOUT, 5);
        /*@ nullable */ Object o = s.getOption(SocketOptions.SO_TIMEOUT);
        //@ check s != null;
    }

    public static void wrong_use(SocketOptions s) throws java.io.IOException {
        s.setOption(SocketOptions.SO_TIMEOUT, 5);
        /*@ nullable */ Object o = s.getOption(SocketOptions.SO_TIMEOUT);
        //@ check s == null;
    }
}
