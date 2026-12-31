import java.nio.channels.*;
import java.net.*;

public class TestMembershipKey {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyMembershipKey extends MembershipKey {
        public MyMembershipKey() {
            super();
            //@ check this != null;
        }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        query(null);
        wrong_query_1(null);
        wrong_query_2(null);
        wrong_query_3(null);
        wrong_query_4(null);
        change(null, null);
        wrong_change_1(null, null);
        wrong_change_2(null, null);
        wrong_change_3(null, null);
    }

    public static void query(MembershipKey k) throws java.io.IOException {
        MulticastChannel c = k.channel();
        //@ check c == k.channel();
        InetAddress g = k.group();
        //@ check g == k.group();
        NetworkInterface i = k.networkInterface();
        //@ check i == k.networkInterface();
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s == k.sourceAddress();
    }

    public static void change(MembershipKey k, InetAddress a) throws java.io.IOException {
        MembershipKey m = k.block(a);
        //@ check m == k;
        m = k.unblock(a);
        //@ check m == k;
        k.drop();
        boolean b = k.isValid();
        //@ check !b;
    }

    public static void wrong_query_1(MembershipKey k) throws java.io.IOException {
        MulticastChannel c = k.channel();
        //@ check c != k.channel();
    }

    public static void wrong_query_2(MembershipKey k) throws java.io.IOException {
        MulticastChannel c = k.channel();
        InetAddress g = k.group();
        //@ check g != k.group();
    }

    public static void wrong_query_3(MembershipKey k) throws java.io.IOException {
        MulticastChannel c = k.channel();
        InetAddress g = k.group();
        NetworkInterface i = k.networkInterface();
        //@ check i != k.networkInterface();
    }

    public static void wrong_query_4(MembershipKey k) throws java.io.IOException {
        MulticastChannel c = k.channel();
        InetAddress g = k.group();
        NetworkInterface i = k.networkInterface();
        /*@ nullable */ InetAddress s = k.sourceAddress();
        //@ check s != k.sourceAddress();
    }

    public static void wrong_change_1(MembershipKey k, InetAddress a) throws java.io.IOException {
        MembershipKey m = k.block(a);
        //@ check m != k;
    }

    public static void wrong_change_2(MembershipKey k, InetAddress a) throws java.io.IOException {
        MembershipKey m = k.block(a);
        m = k.unblock(a);
        //@ check m != k;
    }

    public static void wrong_change_3(MembershipKey k, InetAddress a) throws java.io.IOException {
        MembershipKey m = k.block(a);
        m = k.unblock(a);
        k.drop();
        boolean b = k.isValid();
        //@ check b;
    }
}
