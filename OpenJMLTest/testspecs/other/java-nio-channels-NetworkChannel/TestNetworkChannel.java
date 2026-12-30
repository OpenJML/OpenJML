import java.nio.channels.*;

public class TestNetworkChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        bind(ServerSocketChannel.open());
        wrong_bind(ServerSocketChannel.open());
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
}
