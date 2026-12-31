import java.net.*;
import java.io.*;

public class TestSocketImpl {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        use();
        System.out.println("DONE");
    }

    // Gives access to the protected methods
    abstract static class Impl extends SocketImpl {
        public Impl() { }

        public void fields() {
            port = 5;
            localport = 6;
            address = null;
            fd = null;
            int p = getPort(), q = getLocalPort();
            //@ check p == 5 & q == 6;
            /*@ nullable */ InetAddress a = getInetAddress();
            /*@ nullable */ FileDescriptor f = getFileDescriptor();
            //@ check a == null & f == null;
            String s = toString();
            boolean b = supportsUrgentData();
            setPerformancePreferences(1, 2, 3);
            java.util.Set<SocketOption<?>> o = supportedOptions();
            //@ check o != null;
        }

        public void connecting(InetAddress a) throws IOException {
            create(true);
            bind(a, 0);
            listen(3);
            connect("a", 5);
            connect(a, 5);
            connect(new InetSocketAddress(a, 5), 100);
        }

        public void accepting(SocketImpl s) throws IOException {
            accept(s);
            InputStream i = getInputStream();
            OutputStream o = getOutputStream();
            //@ check i != null & o != null;
            int n = available();
            //@ check n >= 0;
            sendUrgentData(5);
        }

        public void closing() throws IOException {
            shutdownInput();
            shutdownOutput();
            close();
        }

        public void options() throws IOException {
            setOption(StandardSocketOptions.TCP_NODELAY, true);
            /*@ nullable */ Boolean b = getOption(StandardSocketOptions.TCP_NODELAY);
        }
    }

    // A minimal implementation
    static class Simple extends SocketImpl {
        public Simple() { }
        protected void create(boolean stream) { }
        protected void connect(String host, int port) { }
        protected void connect(InetAddress address, int port) { }
        protected void connect(SocketAddress address, int timeout) { }
        protected void bind(InetAddress host, int port) { }
        protected void listen(int backlog) { }
        protected void accept(SocketImpl s) { }
        @org.jmlspecs.annotation.SkipEsc protected InputStream getInputStream() { return InputStream.nullInputStream(); }
        @org.jmlspecs.annotation.SkipEsc protected OutputStream getOutputStream() { return OutputStream.nullOutputStream(); }
        protected int available() { return 0; }
        protected void close() { }
        protected void sendUrgentData(int data) { }
        public void setOption(int optID, /*@ nullable */ Object value) { }
        public /*@ nullable */ Object getOption(int optID) { return null; }

        @org.jmlspecs.annotation.SkipEsc
        public void ports() {
            int p = getPort(), q = getLocalPort();
            //@ check p == 0 & q == 0;
            port = 5;
            p = getPort();
            //@ check p == 5;
            boolean u = supportsUrgentData(), t = false;
            //@ check !u;
            try { setOption(StandardSocketOptions.TCP_NODELAY, true); } catch (UnsupportedOperationException | IOException e) { t = true; }
            //@ check t;
        }
    }

    public static void use() throws java.io.IOException {
        new Simple().ports();
    }
}
