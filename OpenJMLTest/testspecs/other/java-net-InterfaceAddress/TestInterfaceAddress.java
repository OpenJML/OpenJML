import java.net.*;

public class TestInterfaceAddress {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_1(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_2(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_3(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_4(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_5(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        wrong_query_6(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        sameHash(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()).getInterfaceAddresses().get(0));
        System.out.println("DONE");
    }

    public static void query(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        //@ check i == a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        //@ check b == a.getBroadcast();
        short n = a.getNetworkPrefixLength();
        //@ check n == a.getNetworkPrefixLength();
        boolean e = a.equals(null);
        //@ check !e;
        boolean f = a.equals(a);
        //@ check f;
        String s = a.toString();
        //@ check s != null;
    }

    public static void wrong_query_1(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        //@ check i != a.getAddress();
    }

    public static void wrong_query_2(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        //@ check b != a.getBroadcast();
    }

    public static void wrong_query_3(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        short n = a.getNetworkPrefixLength();
        //@ check n != a.getNetworkPrefixLength();
    }

    public static void wrong_query_4(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        short n = a.getNetworkPrefixLength();
        boolean e = a.equals(null);
        //@ check e;
    }

    public static void wrong_query_5(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        short n = a.getNetworkPrefixLength();
        boolean e = a.equals(null);
        boolean f = a.equals(a);
        //@ check !f;
    }

    public static void wrong_query_6(InterfaceAddress a) throws java.io.IOException {
        InetAddress i = a.getAddress();
        /*@ nullable */ InetAddress b = a.getBroadcast();
        short n = a.getNetworkPrefixLength();
        boolean e = a.equals(null);
        boolean f = a.equals(a);
        String s = a.toString();
        //@ check s == null;
    }

    public static void sameHash(InterfaceAddress x) throws java.io.IOException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
