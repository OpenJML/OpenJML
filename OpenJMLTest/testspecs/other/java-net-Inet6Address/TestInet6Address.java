import java.net.*;

public class TestInet6Address {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        scope();
        wrong_scope();
        badLength();
        wrong_badLength_1();
        wrong_badLength_2();
        kinds();
        wrong_kinds_1();
        wrong_kinds_2();
        wrong_kinds_3();
        wrong_kinds_4();
        wrong_kinds_5();
        loopback((Inet6Address)InetAddress.getByName("::1"));
        wrong_loopback((Inet6Address)InetAddress.getByName("::1"));
        System.out.println("DONE");
    }

    public static void scope() throws UnknownHostException {
        Inet6Address a = Inet6Address.getByAddress(null, new byte[16], 5);
        int n = a.getScopeId();
        //@ check n == 5;
        /*@ nullable */ NetworkInterface i = a.getScopedInterface();
    }

    public static void badLength() throws UnknownHostException {
        boolean thrown = false;
        try { Inet6Address.getByAddress("a", new byte[4], 0); } catch (UnknownHostException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { Inet6Address.getByAddress("a", null, null); } catch (UnknownHostException e) { thrown = true; }
        //@ check thrown;
    }

    public static void kinds() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        //@ check l;
        //@ check !s;
        //@ check !m;
        boolean c = a.isIPv4CompatibleAddress();
        //@ check !c;
        boolean y = a.isAnyLocalAddress();
        //@ check !y;
    }

    public static void wrong_scope() throws UnknownHostException {
        Inet6Address a = Inet6Address.getByAddress(null, new byte[16], 5);
        int n = a.getScopeId();
        //@ check n != 5;
        /*@ nullable */ NetworkInterface i = a.getScopedInterface();
    }

    public static void wrong_badLength_1() throws UnknownHostException {
        boolean thrown = false;
        try { Inet6Address.getByAddress("a", new byte[4], 0); } catch (UnknownHostException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badLength_2() throws UnknownHostException {
        boolean thrown = false;
        try { Inet6Address.getByAddress("a", new byte[4], 0); } catch (UnknownHostException e) { thrown = true; }
        thrown = false;
        try { Inet6Address.getByAddress("a", null, null); } catch (UnknownHostException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_kinds_1() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        //@ check !l;
    }

    public static void wrong_kinds_2() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        //@ check s;
    }

    public static void wrong_kinds_3() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        //@ check m;
    }

    public static void wrong_kinds_4() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        boolean c = a.isIPv4CompatibleAddress();
        //@ check c;
    }

    public static void wrong_kinds_5() throws UnknownHostException {
        byte[] b = new byte[16];
        b[0] = -2;
        b[1] = -128;
        Inet6Address a = Inet6Address.getByAddress(null, b, -1);
        boolean l = a.isLinkLocalAddress(), s = a.isSiteLocalAddress(), m = a.isMulticastAddress();
        boolean c = a.isIPv4CompatibleAddress();
        boolean y = a.isAnyLocalAddress();
        //@ check y;
    }

    public static void loopback(Inet6Address a) throws java.io.IOException {
        boolean b = a.isLoopbackAddress();
        //@ check b == a.isLoopbackAddress();
    }

    public static void wrong_loopback(Inet6Address a) throws java.io.IOException {
        boolean b = a.isLoopbackAddress();
        //@ check b != a.isLoopbackAddress();
    }
}
