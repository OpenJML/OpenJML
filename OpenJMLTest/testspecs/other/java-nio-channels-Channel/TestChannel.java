import java.nio.channels.*;

public class TestChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])));
        wrong_close(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])));
        System.out.println("DONE");
    }

    public static void close(Channel c) throws java.io.IOException {
        c.close();
        //@ check !c.isOpen();
    }

    public static void wrong_close(Channel c) throws java.io.IOException {
        c.close();
        //@ check c.isOpen();
    }
}
