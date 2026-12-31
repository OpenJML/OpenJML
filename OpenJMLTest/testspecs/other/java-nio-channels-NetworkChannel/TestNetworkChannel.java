import java.nio.channels.*;

public class TestNetworkChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        bind(ServerSocketChannel.open());
        wrong_bind(ServerSocketChannel.open());
        options(ServerSocketChannel.open());
        wrong_options_1(ServerSocketChannel.open());
        wrong_options_2(ServerSocketChannel.open());
        System.out.println("DONE");
    }

    public static void bind(NetworkChannel c) throws java.io.IOException {
        NetworkChannel d = c.bind(null);
        //@ check d == c;
    }

    public static void wrong_bind(NetworkChannel c) throws java.io.IOException {
        NetworkChannel d = c.bind(null);
        //@ check d != c;
    }

    public static void options(NetworkChannel c) throws java.io.IOException {
        NetworkChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d == c;
        /*@ nullable */ Boolean b = c.getOption(java.net.StandardSocketOptions.SO_REUSEADDR);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.util.Set<java.net.SocketOption<?>> s = c.supportedOptions();
        //@ check s != null;
    }

    public static void wrong_options_1(NetworkChannel c) throws java.io.IOException {
        NetworkChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d != c;
    }

    public static void wrong_options_2(NetworkChannel c) throws java.io.IOException {
        NetworkChannel d = c.setOption(java.net.StandardSocketOptions.SO_REUSEADDR, true);
        /*@ nullable */ Boolean b = c.getOption(java.net.StandardSocketOptions.SO_REUSEADDR);
        /*@ nullable */ java.net.SocketAddress a = c.getLocalAddress();
        java.util.Set<java.net.SocketOption<?>> s = c.supportedOptions();
        //@ check s == null;
    }
}
