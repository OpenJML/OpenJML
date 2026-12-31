import java.net.*;

public class TestCacheRequest {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        abort();
        wrong_abort_1();
        wrong_abort_2();
        use(new Request());
        wrong_use(new Request());
        System.out.println("DONE");
    }

    static class Request extends CacheRequest {
        //@ spec_public
        private boolean aborted; //@ in objectState;
        //@ also public normal_behavior
        //@   assignable \nothing;
        public java.io.OutputStream getBody() { return java.io.OutputStream.nullOutputStream(); }
        //@ also public normal_behavior
        //@   assignable aborted;
        //@   ensures aborted;
        public void abort() { aborted = true; }
    }

    public static void abort() throws java.io.IOException {
        Request r = new Request();
        r.abort();
        //@ check r.aborted;
        java.io.OutputStream o = r.getBody();
        //@ check o != null;
    }

    public static void wrong_abort_1() throws java.io.IOException {
        Request r = new Request();
        r.abort();
        //@ check !r.aborted;
    }

    public static void wrong_abort_2() throws java.io.IOException {
        Request r = new Request();
        r.abort();
        java.io.OutputStream o = r.getBody();
        //@ check o == null;
    }

    public static void use(CacheRequest r) throws java.io.IOException {
        java.io.OutputStream o = r.getBody();
        //@ check o != null;
        r.abort();
    }

    public static void wrong_use(CacheRequest r) throws java.io.IOException {
        java.io.OutputStream o = r.getBody();
        //@ check o == null;
        r.abort();
    }
}
