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
        query();
        wrong_query_1();
        wrong_query_2();
        wrong_query_3();
        send(DatagramChannel.open(), ByteBuffer.allocate(4), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        wrong_send(DatagramChannel.open(), ByteBuffer.allocate(4), new InetSocketAddress(InetAddress.getLoopbackAddress(), 9));
        transfer(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transfer_1(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transfer_2(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        transferPart(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transferPart_1(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        wrong_transferPart_2(self(), new ByteBuffer[]{ ByteBuffer.allocate(2), ByteBuffer.allocate(2) });
        badTransfer(self(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        wrong_badTransfer(self(), new ByteBuffer[]{ ByteBuffer.allocate(2) });
        badReadRange(new java.nio.ByteBuffer[]{ java.nio.ByteBuffer.allocate(1) }, 1, 1);
        receiveReadOnly(java.nio.ByteBuffer.allocate(1));
        writeRead(self(), ByteBuffer.allocate(3), ByteBuffer.allocate(4));
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyDatagramChannel extends DatagramChannel {
        public MyDatagramChannel(java.nio.channels.spi.SelectorProvider p) {
            super(p);
            //@ check provider() == p;
        }
    }

    // A channel connected to itself, with a waiting datagram
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static DatagramChannel self() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open().bind(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        c.connect(c.getLocalAddress());
        c.write(ByteBuffer.wrap(new byte[4]));
        return c;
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

    public static void query() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open(StandardProtocolFamily.INET);
        boolean b = c.isConnected();
        //@ check !b;
        DatagramChannel d = c.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d == c;
        /*@ nullable */ SocketAddress a = c.getLocalAddress();
        a = c.getRemoteAddress();
        DatagramSocket s = c.socket();
        //@ check s == c.socket();
        c.close();
    }

    public static void send(DatagramChannel c, ByteBuffer b, SocketAddress a) throws java.io.IOException {
        int k = b.position(), n = c.send(b, a), p = b.position();
        //@ check p == k + n;
    }

    public static void transfer(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check n >= -1;
        n = c.write(b);
        //@ check n >= 0;
    }

    public static void transferPart(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        //@ check n >= -1;
        n = c.write(b, 0, b.length);
        //@ check n >= 0;
    }

    public static void badTransfer(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_query_1() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open(StandardProtocolFamily.INET);
        boolean b = c.isConnected();
        //@ check b;
    }

    public static void wrong_query_2() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open(StandardProtocolFamily.INET);
        boolean b = c.isConnected();
        DatagramChannel d = c.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        //@ check d != c;
    }

    public static void wrong_query_3() throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open(StandardProtocolFamily.INET);
        boolean b = c.isConnected();
        DatagramChannel d = c.setOption(StandardSocketOptions.SO_REUSEADDR, true);
        /*@ nullable */ SocketAddress a = c.getLocalAddress();
        a = c.getRemoteAddress();
        DatagramSocket s = c.socket();
        //@ check s != c.socket();
    }

    public static void wrong_send(DatagramChannel c, ByteBuffer b, SocketAddress a) throws java.io.IOException {
        int k = b.position(), n = c.send(b, a), p = b.position();
        //@ check !(p == k + n);
    }

    public static void wrong_transfer_1(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        //@ check !(n >= -1);
    }

    public static void wrong_transfer_2(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b);
        n = c.write(b);
        //@ check !(n >= 0);
    }

    public static void wrong_transferPart_1(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        //@ check !(n >= -1);
    }

    public static void wrong_transferPart_2(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        long n = c.read(b, 0, b.length);
        n = c.write(b, 0, b.length);
        //@ check !(n >= 0);
    }

    public static void wrong_badTransfer(DatagramChannel c, ByteBuffer[] b) throws java.io.IOException {
        boolean thrown = false;
        try { c.write(b, 1, b.length); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void badReadRange(java.nio.ByteBuffer[] b, int o, int n) throws java.io.IOException {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        DatagramChannel c = DatagramChannel.open();
        boolean t = false;
        try { long l = c.read(b, o, n); } catch (IndexOutOfBoundsException e) { t = true; }
        //@ check t;
    }

    public static void receiveReadOnly(java.nio.ByteBuffer b) throws java.io.IOException {
        DatagramChannel c = DatagramChannel.open();
        java.nio.ByteBuffer d = b.asReadOnlyBuffer();
        boolean t = false;
        try { java.net.SocketAddress a = c.receive(d); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void writeRead(DatagramChannel c, ByteBuffer b, ByteBuffer d) throws java.io.IOException {
        //-RAC@ assume b != d & b.hb != d.hb;
        int p = b.position(), n = b.remaining();
        int w = c.write(b);
        //@ check 0 <= w <= n & b.position() == p + w;
        //@ assume !d.isReadOnly();
        int q = d.position(), m = d.remaining();
        int r = c.read(d);
        //@ check -1 <= r <= m & d.position() == q + (r == -1 ? 0 : r);
    }
}
