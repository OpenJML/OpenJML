import java.net.*;

public class TestNetworkInterface {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        query(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_query_1(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_query_2(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_query_3(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_query_4(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        lookup();
        wrong_lookup();
        badIndex();
        wrong_badIndex();
        equality(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_equality_1(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_equality_2(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        collections(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_collections_1(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_collections_2(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_collections_3(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        wrong_collections_4(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        sameHash(NetworkInterface.getByInetAddress(InetAddress.getLoopbackAddress()));
        System.out.println("DONE");
    }

    public static void query(NetworkInterface n) throws java.io.IOException {
        String s = n.getName();
        //@ check s != null;
        int k = n.getIndex();
        //@ check k >= -1;
        java.util.List<InterfaceAddress> l = n.getInterfaceAddresses();
        //@ check l != null;
        /*@ nullable */ String d = n.getDisplayName();
        /*@ nullable */ NetworkInterface p = n.getParent();
        boolean u = n.isUp() | n.isLoopback() | n.isPointToPoint() | n.supportsMulticast() | n.isVirtual();
        byte /*@ nullable */ [] h = n.getHardwareAddress();
        int m = n.getMTU();
        String t = n.toString();
        //@ check t != null;
    }

    public static void lookup() throws java.io.IOException {
        /*@ nullable */ NetworkInterface n = NetworkInterface.getByName("nosuch");
        n = NetworkInterface.getByIndex(1);
        java.util.Enumeration<NetworkInterface> e = NetworkInterface.getNetworkInterfaces();
        //@ check e != null;
    }

    public static void badIndex() throws java.io.IOException {
        boolean thrown = false;
        try { NetworkInterface.getByIndex(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check thrown;
    }

    public static void equality(NetworkInterface n) throws java.io.IOException {
        boolean b = n.equals(null);
        //@ check !b;
        boolean c = n.equals(n);
        //@ check c;
    }

    public static void wrong_query_1(NetworkInterface n) throws java.io.IOException {
        String s = n.getName();
        //@ check s == null;
    }

    public static void wrong_query_2(NetworkInterface n) throws java.io.IOException {
        String s = n.getName();
        int k = n.getIndex();
        //@ check !(k >= -1);
    }

    public static void wrong_query_3(NetworkInterface n) throws java.io.IOException {
        String s = n.getName();
        int k = n.getIndex();
        java.util.List<InterfaceAddress> l = n.getInterfaceAddresses();
        //@ check l == null;
    }

    public static void wrong_query_4(NetworkInterface n) throws java.io.IOException {
        String s = n.getName();
        int k = n.getIndex();
        java.util.List<InterfaceAddress> l = n.getInterfaceAddresses();
        /*@ nullable */ String d = n.getDisplayName();
        /*@ nullable */ NetworkInterface p = n.getParent();
        boolean u = n.isUp() | n.isLoopback() | n.isPointToPoint() | n.supportsMulticast() | n.isVirtual();
        byte /*@ nullable */ [] h = n.getHardwareAddress();
        int m = n.getMTU();
        String t = n.toString();
        //@ check t == null;
    }

    public static void wrong_lookup() throws java.io.IOException {
        /*@ nullable */ NetworkInterface n = NetworkInterface.getByName("nosuch");
        n = NetworkInterface.getByIndex(1);
        java.util.Enumeration<NetworkInterface> e = NetworkInterface.getNetworkInterfaces();
        //@ check e == null;
    }

    public static void wrong_badIndex() throws java.io.IOException {
        boolean thrown = false;
        try { NetworkInterface.getByIndex(-1); } catch (IllegalArgumentException e) { thrown = true; } catch (SocketException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_equality_1(NetworkInterface n) throws java.io.IOException {
        boolean b = n.equals(null);
        //@ check b;
    }

    public static void wrong_equality_2(NetworkInterface n) throws java.io.IOException {
        boolean b = n.equals(null);
        boolean c = n.equals(n);
        //@ check !c;
    }

    public static void collections(NetworkInterface n) throws java.io.IOException {
        java.util.Enumeration<InetAddress> a = n.getInetAddresses();
        //@ check a != null;
        java.util.Enumeration<NetworkInterface> b = n.getSubInterfaces();
        //@ check b != null;
        java.util.stream.Stream<InetAddress> c = n.inetAddresses();
        //@ check c != null;
        java.util.stream.Stream<NetworkInterface> d = n.subInterfaces(), e = NetworkInterface.networkInterfaces();
        //@ check d != e;
    }

    public static void wrong_collections_1(NetworkInterface n) throws java.io.IOException {
        java.util.Enumeration<InetAddress> a = n.getInetAddresses();
        //@ check a == null;
    }

    public static void wrong_collections_2(NetworkInterface n) throws java.io.IOException {
        java.util.Enumeration<InetAddress> a = n.getInetAddresses();
        java.util.Enumeration<NetworkInterface> b = n.getSubInterfaces();
        //@ check b == null;
    }

    public static void wrong_collections_3(NetworkInterface n) throws java.io.IOException {
        java.util.Enumeration<InetAddress> a = n.getInetAddresses();
        java.util.Enumeration<NetworkInterface> b = n.getSubInterfaces();
        java.util.stream.Stream<InetAddress> c = n.inetAddresses();
        //@ check c == null;
    }

    public static void wrong_collections_4(NetworkInterface n) throws java.io.IOException {
        java.util.Enumeration<InetAddress> a = n.getInetAddresses();
        java.util.Enumeration<NetworkInterface> b = n.getSubInterfaces();
        java.util.stream.Stream<InetAddress> c = n.inetAddresses();
        java.util.stream.Stream<NetworkInterface> d = n.subInterfaces(), e = NetworkInterface.networkInterfaces();
        //@ check d == e;
    }

    public static void sameHash(NetworkInterface x) throws java.io.IOException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
