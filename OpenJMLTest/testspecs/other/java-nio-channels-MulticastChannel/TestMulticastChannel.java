import java.nio.channels.*;
import java.net.*;

public class TestMulticastChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(DatagramChannel.open());
        wrong_close(DatagramChannel.open());
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        join(null, null, null);
        wrong_join_1(null, null, null);
        wrong_join_2(null, null, null);
        joinSource(null, null, null, null);
        wrong_joinSource_1(null, null, null, null);
        wrong_joinSource_2(null, null, null, null);
    }

    public static void join(MulticastChannel c, InetAddress g, NetworkInterface i) throws java.io.IOException {
        MembershipKey k = c.join(g, i);
        boolean b = k.isValid();
        //@ check b;
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s == null;
    }

    public static void joinSource(MulticastChannel c, InetAddress g, NetworkInterface i, InetAddress a) throws java.io.IOException {
        MembershipKey k = c.join(g, i, a);
        InetAddress h = k.group();
        //@ check h == g;
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s == a;
    }

    public static void close(MulticastChannel c) throws java.io.IOException {
        c.close();
        boolean b = c.isOpen();
        //@ check !b;
    }

    public static void wrong_join_1(MulticastChannel c, InetAddress g, NetworkInterface i) throws java.io.IOException {
        MembershipKey k = c.join(g, i);
        boolean b = k.isValid();
        //@ check !b;
    }

    public static void wrong_join_2(MulticastChannel c, InetAddress g, NetworkInterface i) throws java.io.IOException {
        MembershipKey k = c.join(g, i);
        boolean b = k.isValid();
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s != null;
    }

    public static void wrong_joinSource_1(MulticastChannel c, InetAddress g, NetworkInterface i, InetAddress a) throws java.io.IOException {
        MembershipKey k = c.join(g, i, a);
        InetAddress h = k.group();
        //@ check h != g;
    }

    public static void wrong_joinSource_2(MulticastChannel c, InetAddress g, NetworkInterface i, InetAddress a) throws java.io.IOException {
        MembershipKey k = c.join(g, i, a);
        InetAddress h = k.group();
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s != a;
    }

    public static void wrong_close(MulticastChannel c) throws java.io.IOException {
        c.close();
        boolean b = c.isOpen();
        //@ check b;
    }
}
