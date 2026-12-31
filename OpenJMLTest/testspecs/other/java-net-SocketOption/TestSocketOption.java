import java.net.*;

public class TestSocketOption {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(StandardSocketOptions.SO_RCVBUF);
        wrong_query_1(StandardSocketOptions.SO_RCVBUF);
        wrong_query_2(StandardSocketOptions.SO_RCVBUF);
        System.out.println("DONE");
    }

    public static void query(SocketOption<Integer> s) {
        String n = s.name();
        //@ check n != null;
        Class<Integer> t = s.type();
        //@ check t != null;
    }

    public static void wrong_query_1(SocketOption<Integer> s) {
        String n = s.name();
        //@ check n == null;
    }

    public static void wrong_query_2(SocketOption<Integer> s) {
        String n = s.name();
        Class<Integer> t = s.type();
        //@ check t == null;
    }
}
