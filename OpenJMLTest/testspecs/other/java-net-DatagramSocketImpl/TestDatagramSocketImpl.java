import java.net.*;

public class TestDatagramSocketImpl {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        System.out.println("DONE");
    }

    // Gives access to the protected methods
    abstract static class Impl extends DatagramSocketImpl {
        public Impl() { }

        public void fields() {
            localPort = 6;
            fd = null;
            int q = getLocalPort();
            /*@ nullable */ java.io.FileDescriptor f = getFileDescriptor();
            //@ check q == 6 & f == null;
            java.util.Set<SocketOption<?>> o = supportedOptions();
            //@ check o != null;
        }

        public void connecting(InetAddress a) throws java.io.IOException {
            create();
            bind(0, a);
            connect(a, 5);
            disconnect();
            close();
        }

        public void packets(DatagramPacket p, InetAddress a) throws java.io.IOException {
            send(p);
            receive(p);
            int n = peekData(p);
            n = peek(a);
        }

        public void times() throws java.io.IOException {
            setTimeToLive(5);
            int n = getTimeToLive();
            setTTL((byte)5);
            byte b = getTTL();
        }

        public void groups(InetAddress a, SocketAddress s) throws java.io.IOException {
            join(a);
            leave(a);
            joinGroup(s, null);
            leaveGroup(s, null);
        }

        public void options() throws java.io.IOException {
            setOption(StandardSocketOptions.SO_RCVBUF, 500);
            /*@ nullable */ Integer b = getOption(StandardSocketOptions.SO_RCVBUF);
        }
    }

}
