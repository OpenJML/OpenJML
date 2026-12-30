import java.nio.channels.*;
import java.nio.ByteBuffer;
import java.net.*;

public class TestDatagramChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        connect(DatagramChannel.open(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_connect_1(DatagramChannel.open(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_connect_2(DatagramChannel.open(), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        receive((DatagramChannel)DatagramChannel.open().bind(null).configureBlocking(false));
        wrong_receive((DatagramChannel)DatagramChannel.open().bind(null).configureBlocking(false));
        System.out.println("DONE");
    }

    public static void open() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open();
        boolean b = c.isConnected();
        //@ check !b;
        int v = c.validOps();
        //@ check v == SelectionKey.OP_READ + SelectionKey.OP_WRITE;
    }

    public static void connect(DatagramChannel c, SocketAddress a) throws java.io.IOException {
        DatagramChannel d = c.connect(a);
        boolean b = c.isConnected();
        //@ check d == c & b;
        c.disconnect();
        b = c.isConnected();
        //@ check !b;
    }

    public static void receive(DatagramChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        /*@ nullable */ SocketAddress a = c.receive(b);
        //@ check a == null ==> b.position() == 0;
    }

    public static void wrong_open_1() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open();
        boolean b = c.isConnected();
        //@ check b;
    }

    public static void wrong_open_2() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open();
        boolean b = c.isConnected();
        int v = c.validOps();
        //@ check !(v == SelectionKey.OP_READ + SelectionKey.OP_WRITE);
    }

    public static void wrong_connect_1(DatagramChannel c, SocketAddress a) throws java.io.IOException {
        DatagramChannel d = c.connect(a);
        boolean b = c.isConnected();
        //@ check !(d == c & b);
    }

    public static void wrong_connect_2(DatagramChannel c, SocketAddress a) throws java.io.IOException {
        DatagramChannel d = c.connect(a);
        boolean b = c.isConnected();
        c.disconnect();
        b = c.isConnected();
        //@ check b;
    }

    public static void wrong_receive(DatagramChannel c) throws java.io.IOException {
        ByteBuffer b = ByteBuffer.allocate(4);
        /*@ nullable */ SocketAddress a = c.receive(b);
        //@ check !(a == null ==> b.position() == 0);
    }
}
