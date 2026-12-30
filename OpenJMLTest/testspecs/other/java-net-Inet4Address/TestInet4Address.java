import java.net.*;

public class TestInet4Address {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws UnknownHostException {
        loopback();
        wrong_loopback_1();
        wrong_loopback_2();
        wrong_loopback_3();
        wrong_loopback_4();
        wrong_loopback_5();
        wrong_loopback_6();
        kinds(make((byte)-64, (byte)-88, (byte)1, (byte)1), make((byte)-87, (byte)-2, (byte)1, (byte)1));
        wrong_kinds_1(make((byte)-64, (byte)-88, (byte)1, (byte)1), make((byte)-87, (byte)-2, (byte)1, (byte)1));
        wrong_kinds_2(make((byte)-64, (byte)-88, (byte)1, (byte)1), make((byte)-87, (byte)-2, (byte)1, (byte)1));
        wrong_kinds_3(make((byte)-64, (byte)-88, (byte)1, (byte)1), make((byte)-87, (byte)-2, (byte)1, (byte)1));
        wrong_kinds_4(make((byte)-64, (byte)-88, (byte)1, (byte)1), make((byte)-87, (byte)-2, (byte)1, (byte)1));
        equality(make((byte)10, (byte)0, (byte)0, (byte)1));
        wrong_equality_1(make((byte)10, (byte)0, (byte)0, (byte)1));
        wrong_equality_2(make((byte)10, (byte)0, (byte)0, (byte)1));
        sameHash((Inet4Address)InetAddress.getByName("127.0.0.1"));
        System.out.println("DONE");
    }

    // The IPv4 address with the given bytes
    public static Inet4Address make(byte a, byte b, byte c, byte d) throws UnknownHostException {
        return (Inet4Address) InetAddress.getByAddress(new byte[]{ a, b, c, d });
    }

    public static void loopback() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        //@ check a instanceof Inet4Address;
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            //@ check b;
            //@ check !c;
            //@ check !d;
            //@ check !e;
            String s = i.getHostAddress();
            //@ check s.length() > 0;
        }
    }

    public static void kinds(Inet4Address site, Inet4Address link) throws UnknownHostException {
        //-RAC@ assume site.addressBytes[0] == -64 && site.addressBytes[1] == -88;
        //-RAC@ assume link.addressBytes[0] == -87 && link.addressBytes[1] == -2;
        byte[] s = site.getAddress();
        //@ check s.length == 4;
        boolean b = site.isSiteLocalAddress();
        //@ check b;
        boolean c = link.isLinkLocalAddress();
        //@ check c;
        boolean d = link.isSiteLocalAddress();
        //@ check !d;
        boolean e = site.isMCGlobal() | site.isMCLinkLocal() | site.isMCNodeLocal() | site.isMCOrgLocal() | site.isMCSiteLocal();
    }

    public static void equality(Inet4Address a) throws UnknownHostException {
        boolean b = a.equals(a);
        //@ check b;
        boolean c = a.equals("x");
        //@ check !c;
    }

    public static void wrong_loopback_1() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        //@ check !(a instanceof Inet4Address);
    }

    public static void wrong_loopback_2() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            //@ check !b;
            String s = i.getHostAddress();
        }
    }

    public static void wrong_loopback_3() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            //@ check c;
            String s = i.getHostAddress();
        }
    }

    public static void wrong_loopback_4() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            //@ check d;
            String s = i.getHostAddress();
        }
    }

    public static void wrong_loopback_5() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            //@ check e;
            String s = i.getHostAddress();
        }
    }

    public static void wrong_loopback_6() throws UnknownHostException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 127, 0, 0, 1 });
        if (a instanceof Inet4Address i) {
            boolean b = i.isLoopbackAddress(), c = i.isAnyLocalAddress(), d = i.isMulticastAddress(), e = i.isSiteLocalAddress();
            String s = i.getHostAddress();
            //@ check !(s.length() > 0);
        }
    }

    public static void wrong_kinds_1(Inet4Address site, Inet4Address link) throws UnknownHostException {
        //-RAC@ assume site.addressBytes[0] == -64 && site.addressBytes[1] == -88;
        //-RAC@ assume link.addressBytes[0] == -87 && link.addressBytes[1] == -2;
        byte[] s = site.getAddress();
        //@ check s.length != 4;
    }

    public static void wrong_kinds_2(Inet4Address site, Inet4Address link) throws UnknownHostException {
        //-RAC@ assume site.addressBytes[0] == -64 && site.addressBytes[1] == -88;
        //-RAC@ assume link.addressBytes[0] == -87 && link.addressBytes[1] == -2;
        byte[] s = site.getAddress();
        boolean b = site.isSiteLocalAddress();
        //@ check !b;
    }

    public static void wrong_kinds_3(Inet4Address site, Inet4Address link) throws UnknownHostException {
        //-RAC@ assume site.addressBytes[0] == -64 && site.addressBytes[1] == -88;
        //-RAC@ assume link.addressBytes[0] == -87 && link.addressBytes[1] == -2;
        byte[] s = site.getAddress();
        boolean b = site.isSiteLocalAddress();
        boolean c = link.isLinkLocalAddress();
        //@ check !c;
    }

    public static void wrong_kinds_4(Inet4Address site, Inet4Address link) throws UnknownHostException {
        //-RAC@ assume site.addressBytes[0] == -64 && site.addressBytes[1] == -88;
        //-RAC@ assume link.addressBytes[0] == -87 && link.addressBytes[1] == -2;
        byte[] s = site.getAddress();
        boolean b = site.isSiteLocalAddress();
        boolean c = link.isLinkLocalAddress();
        boolean d = link.isSiteLocalAddress();
        //@ check d;
    }

    public static void wrong_equality_1(Inet4Address a) throws UnknownHostException {
        boolean b = a.equals(a);
        //@ check !b;
    }

    public static void wrong_equality_2(Inet4Address a) throws UnknownHostException {
        boolean b = a.equals(a);
        boolean c = a.equals("x");
        //@ check c;
    }

    public static void sameHash(Inet4Address x) throws UnknownHostException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
