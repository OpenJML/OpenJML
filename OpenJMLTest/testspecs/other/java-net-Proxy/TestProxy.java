import java.net.*;

public class TestProxy {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        direct();
        wrong_direct_1();
        wrong_direct_2();
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        directAddress();
        wrong_directAddress();
        nullAddress();
        wrong_nullAddress();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
        wrong_equality_5();
        types("DIRECT");
        wrong_types_1("DIRECT");
        wrong_types_2("DIRECT");
        System.out.println("DONE");
    }

    public static void direct() {
        //@ check Proxy.NO_PROXY.type() == Proxy.Type.DIRECT;
        //@ check Proxy.NO_PROXY.address() == null;
    }

    public static void construct() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        //@ check p.type() == Proxy.Type.HTTP;
        //@ check p.address() == a;
        String s = p.toString();
        //@ check s != null;
    }

    public static void directAddress() {
        boolean thrown = false;
        try { new Proxy(Proxy.Type.DIRECT, new InetSocketAddress(80)); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullAddress() {
        boolean thrown = false;
        try { new Proxy(Proxy.Type.HTTP, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void equality() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        //@ check b;
        boolean c = p.equals(new Proxy(Proxy.Type.SOCKS, a));
        //@ check !c;
        boolean d = p.equals(null);
        //@ check !d;
        boolean e = p.equals("x");
        //@ check !e;
        int h = p.hashCode(), k = q.hashCode();
        //@ check h == k;
    }

    public static void wrong_direct_1() {
        //@ check Proxy.NO_PROXY.type() != Proxy.Type.DIRECT;
    }

    public static void wrong_direct_2() {
        //@ check Proxy.NO_PROXY.address() != null;
    }

    public static void wrong_construct_1() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        //@ check p.type() != Proxy.Type.HTTP;
    }

    public static void wrong_construct_2() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        //@ check p.address() != a;
    }

    public static void wrong_construct_3() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        String s = p.toString();
        //@ check s == null;
    }

    public static void wrong_directAddress() {
        boolean thrown = false;
        try { new Proxy(Proxy.Type.DIRECT, new InetSocketAddress(80)); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullAddress() {
        boolean thrown = false;
        try { new Proxy(Proxy.Type.HTTP, null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_equality_1() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        //@ check !b;
    }

    public static void wrong_equality_2() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        boolean c = p.equals(new Proxy(Proxy.Type.SOCKS, a));
        //@ check c;
    }

    public static void wrong_equality_3() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        boolean c = p.equals(new Proxy(Proxy.Type.SOCKS, a));
        boolean d = p.equals(null);
        //@ check d;
    }

    public static void wrong_equality_4() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        boolean c = p.equals(new Proxy(Proxy.Type.SOCKS, a));
        boolean d = p.equals(null);
        boolean e = p.equals("x");
        //@ check e;
    }

    public static void wrong_equality_5() {
        SocketAddress a = new InetSocketAddress(80);
        Proxy p = new Proxy(Proxy.Type.HTTP, a);
        Proxy q = new Proxy(Proxy.Type.HTTP, a);
        boolean b = p.equals(q);
        boolean c = p.equals(new Proxy(Proxy.Type.SOCKS, a));
        boolean d = p.equals(null);
        boolean e = p.equals("x");
        int h = p.hashCode(), k = q.hashCode();
        //@ check h != k;
    }

    public static void types(String s) {
        Proxy.Type[] a = Proxy.Type.values();
        //@ check a.length == 3;
        Proxy.Type t = Proxy.Type.valueOf(s);
        //@ check t != null;
    }

    public static void wrong_types_1(String s) {
        Proxy.Type[] a = Proxy.Type.values();
        //@ check a.length != 3;
    }

    public static void wrong_types_2(String s) {
        Proxy.Type[] a = Proxy.Type.values();
        Proxy.Type t = Proxy.Type.valueOf(s);
        //@ check t == null;
    }
}
