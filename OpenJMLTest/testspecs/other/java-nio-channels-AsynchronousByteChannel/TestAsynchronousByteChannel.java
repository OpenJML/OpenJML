import java.nio.channels.*;
import java.nio.ByteBuffer;

public class TestAsynchronousByteChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws Exception {
        futures(connected(), ByteBuffer.allocate(4), ByteBuffer.allocate(4));
        wrong_futures(connected(), ByteBuffer.allocate(4), ByteBuffer.allocate(4));
        badRead(connected(), ByteBuffer.allocate(4));
        wrong_badRead(connected(), ByteBuffer.allocate(4));
        readHandler(connected(), ByteBuffer.allocate(4), new Handler());
        wrong_readHandler(connected(), ByteBuffer.allocate(4), new Handler());
        writeHandler(connected(), ByteBuffer.allocate(4), new Handler());
        wrong_writeHandler(connected(), ByteBuffer.allocate(4), new Handler());
        System.out.println("DONE");
    }

    static class Handler implements CompletionHandler<Integer, String> {
        public Handler() { }
        public void completed(/*@ nullable */ Integer result, /*@ nullable */ String attachment) { }
        public void failed(Throwable exc, /*@ nullable */ String attachment) { }
    }

    // A channel connected to another one, which has sent it 4 bytes
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AsynchronousByteChannel connected() throws Exception {
        ServerSocketChannel s = ServerSocketChannel.open().bind(new java.net.InetSocketAddress(java.net.InetAddress.getLoopbackAddress(), 0));
        AsynchronousSocketChannel c = AsynchronousSocketChannel.open();
        c.connect(s.getLocalAddress()).get();
        s.accept().write(ByteBuffer.wrap(new byte[4]));
        s.close();
        return c;
    }

    public static void futures(AsynchronousByteChannel c, ByteBuffer b, ByteBuffer d) throws Exception {
        //@ assume !d.isReadOnly();
        java.util.concurrent.Future<Integer> r = c.read(d), w = c.write(b);
        //@ check w != null & r != null;
    }

    public static void badRead(AsynchronousByteChannel c, ByteBuffer b) throws Exception {
        boolean thrown = false;
        try { c.read(b.asReadOnlyBuffer()); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void readHandler(AsynchronousByteChannel c, ByteBuffer b, Handler h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, "a", h);
        //@ check h != null;
    }

    public static void writeHandler(AsynchronousByteChannel c, ByteBuffer b, Handler h) throws Exception {
        c.write(b, "a", h);
        //@ check h != null;
    }

    public static void wrong_futures(AsynchronousByteChannel c, ByteBuffer b, ByteBuffer d) throws Exception {
        //@ assume !d.isReadOnly();
        java.util.concurrent.Future<Integer> r = c.read(d), w = c.write(b);
        //@ check !(w != null & r != null);
    }

    public static void wrong_badRead(AsynchronousByteChannel c, ByteBuffer b) throws Exception {
        boolean thrown = false;
        try { c.read(b.asReadOnlyBuffer()); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_readHandler(AsynchronousByteChannel c, ByteBuffer b, Handler h) throws Exception {
        //@ assume !b.isReadOnly();
        c.read(b, "a", h);
        //@ check h == null;
    }

    public static void wrong_writeHandler(AsynchronousByteChannel c, ByteBuffer b, Handler h) throws Exception {
        c.write(b, "a", h);
        //@ check h == null;
    }
}
