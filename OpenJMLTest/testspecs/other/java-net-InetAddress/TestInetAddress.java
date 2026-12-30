import java.net.*;
import java.io.IOException;

public class TestInetAddress {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        bytes((byte) 200);
        wrong_bytes_1((byte) 200);
        wrong_bytes_2((byte) 200);
        wrong_bytes_3((byte) 200);
        wrong_bytes_4((byte) 200);
        badBytes();
        wrong_badBytes();
        badNamedBytes();
        wrong_badNamedBytes();
        named();
        wrong_named_1();
        wrong_named_2();
        wrong_named_3();
        wrong_loopback_1();
        wrong_loopback_2();
        wrong_loopback_3();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        categories(InetAddress.getLoopbackAddress());
        wrong_categories_1(InetAddress.getLoopbackAddress());
        wrong_categories_2(InetAddress.getLoopbackAddress());
        badTimeout(InetAddress.getLoopbackAddress());
        wrong_badTimeout_1(InetAddress.getLoopbackAddress());
        wrong_badTimeout_2(InetAddress.getLoopbackAddress());
        canonical(InetAddress.getLoopbackAddress());
        wrong_canonical(InetAddress.getLoopbackAddress());
        kindsV4(new byte[]{ 127, 0, 0, 1 });
        privateV4(new byte[]{ 1, 2, 3, 4 });
        scopesV4(new byte[]{ -32, 0, 0, 1 });
        loopback();
        wrong_multicast(new byte[]{ -32, 0, 0, 1 });
        sameHash(InetAddress.getLoopbackAddress());
        System.out.println("DONE");
    }

    //@ requires a.length == 4;
    //-RAC@ ensures \fresh(\result) && \result.length == 4;
    //@ ensures \result[0] == b0 & \result[1] == b1 & \result[2] == b2;
    //@ pure
    @org.jmlspecs.annotation.SkipRac
    static byte[] with(byte[] a, byte b0, byte b1, byte b2) {
        return new byte[]{ b0, b1, b2, a[3] };
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.io.IOException {
        local();
        wrong_local();
    }

    public static void bytes(byte x) throws IOException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 10, 0, 1, x });
        byte[] b = a.getAddress();
        //@ check b.length == 4;
        //@ check b[0] == 10;
        //@ check b[3] == x;
        byte[] c = a.getAddress();
        //@ check b != c;
    }

    public static void badBytes() throws IOException {
        boolean thrown = false;
        try { InetAddress.getByAddress(new byte[5]); } catch (UnknownHostException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badNamedBytes() throws IOException {
        boolean thrown = false;
        try { InetAddress.getByAddress("h", new byte[5]); } catch (UnknownHostException e) { thrown = true; }
        //@ check thrown;
    }

    public static void named() throws IOException {
        InetAddress a = InetAddress.getByAddress("h", new byte[]{ 10, 0, 1, 2 });
        byte[] b = a.getAddress();
        //@ check b[2] == 1;
        String s = a.getHostName();
        //@ check s != null;
        String t = a.getHostAddress();
        //@ check t.length() > 0;
    }

    public static void equality() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        boolean b = a.equals(null);
        //@ check !b;
        boolean c = a.equals("x");
        //@ check !c;
        boolean d = a.equals(a);
        //@ check d;
    }

    public static void categories(InetAddress a) throws IOException {
        boolean b = a.isLoopbackAddress();
        //@ check b == a.isLoopbackAddress();
        boolean c = a.isAnyLocalAddress() | a.isLinkLocalAddress() | a.isSiteLocalAddress();
        boolean m = a.isMulticastAddress() | a.isMCGlobal() | a.isMCNodeLocal() | a.isMCLinkLocal() | a.isMCSiteLocal() | a.isMCOrgLocal();
        String s = a.toString();
        //@ check s != null;
    }

    public static void badTimeout(InetAddress a) throws IOException {
        boolean thrown = false;
        try { a.isReachable(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
        thrown = false;
        try { a.isReachable(null, -1, 1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_bytes_1(byte x) throws IOException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 10, 0, 1, x });
        byte[] b = a.getAddress();
        //@ check b.length != 4;
    }

    public static void wrong_bytes_2(byte x) throws IOException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 10, 0, 1, x });
        byte[] b = a.getAddress();
        //@ check b[0] != 10;
    }

    public static void wrong_bytes_3(byte x) throws IOException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 10, 0, 1, x });
        byte[] b = a.getAddress();
        //@ check b[3] != x;
    }

    public static void wrong_bytes_4(byte x) throws IOException {
        InetAddress a = InetAddress.getByAddress(new byte[]{ 10, 0, 1, x });
        byte[] b = a.getAddress();
        byte[] c = a.getAddress();
        //@ check b == c;
    }

    public static void wrong_badBytes() throws IOException {
        boolean thrown = false;
        try { InetAddress.getByAddress(new byte[5]); } catch (UnknownHostException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badNamedBytes() throws IOException {
        boolean thrown = false;
        try { InetAddress.getByAddress("h", new byte[5]); } catch (UnknownHostException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_named_1() throws IOException {
        InetAddress a = InetAddress.getByAddress("h", new byte[]{ 10, 0, 1, 2 });
        byte[] b = a.getAddress();
        //@ check b[2] != 1;
    }

    public static void wrong_named_2() throws IOException {
        InetAddress a = InetAddress.getByAddress("h", new byte[]{ 10, 0, 1, 2 });
        byte[] b = a.getAddress();
        String s = a.getHostName();
        //@ check s == null;
    }

    public static void wrong_named_3() throws IOException {
        InetAddress a = InetAddress.getByAddress("h", new byte[]{ 10, 0, 1, 2 });
        byte[] b = a.getAddress();
        String s = a.getHostName();
        String t = a.getHostAddress();
        //@ check !(t.length() > 0);
    }

    public static void wrong_loopback_1() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        byte[] b = a.getAddress();
        //@ check !(b.length == 4 || b.length == 16);
    }

    public static void wrong_loopback_2() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        byte[] b = a.getAddress();
        InetAddress n = InetAddress.getByName(null);
        //@ check n == null;
    }

    public static void wrong_loopback_3() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        byte[] b = a.getAddress();
        InetAddress n = InetAddress.getByName(null);
        InetAddress[] all = InetAddress.getAllByName("127.0.0.1");
        //@ check !(all.length > 0);
    }

    public static void wrong_equality_1() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        boolean b = a.equals(null);
        //@ check b;
    }

    public static void wrong_equality_2() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        boolean b = a.equals(null);
        boolean c = a.equals("x");
        //@ check c;
    }

    public static void wrong_equality_3() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        boolean b = a.equals(null);
        boolean c = a.equals("x");
        boolean d = a.equals(a);
        //@ check !d;
    }

    public static void wrong_categories_1(InetAddress a) throws IOException {
        boolean b = a.isLoopbackAddress();
        //@ check b != a.isLoopbackAddress();
    }

    public static void wrong_categories_2(InetAddress a) throws IOException {
        boolean b = a.isLoopbackAddress();
        boolean c = a.isAnyLocalAddress() | a.isLinkLocalAddress() | a.isSiteLocalAddress();
        boolean m = a.isMulticastAddress() | a.isMCGlobal() | a.isMCNodeLocal() | a.isMCLinkLocal() | a.isMCSiteLocal() | a.isMCOrgLocal();
        String s = a.toString();
        //@ check s == null;
    }

    public static void wrong_badTimeout_1(InetAddress a) throws IOException {
        boolean thrown = false;
        try { a.isReachable(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badTimeout_2(InetAddress a) throws IOException {
        boolean thrown = false;
        try { a.isReachable(-1); } catch (IllegalArgumentException e) { thrown = true; }
        thrown = false;
        try { a.isReachable(null, -1, 1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void canonical(InetAddress a) throws java.io.IOException {
        String s = a.getCanonicalHostName();
        //@ check s != null;
    }

    public static void local() throws java.io.IOException {
        InetAddress a = InetAddress.getLocalHost();
        //@ check a != null;
    }

    public static void wrong_canonical(InetAddress a) throws java.io.IOException {
        String s = a.getCanonicalHostName();
        //@ check s == null;
    }

    public static void wrong_local() throws java.io.IOException {
        InetAddress a = InetAddress.getLocalHost();
        //@ check a == null;
    }

    public static void kindsV4(byte[] b) throws java.io.IOException {
        if (b.length != 4) return;
        InetAddress a = InetAddress.getByAddress(b);
        boolean l = a.isLoopbackAddress(), m = a.isMulticastAddress(), n = a.isAnyLocalAddress(), k = a.isLinkLocalAddress();
        //@ check l == (b[0] == 127) & m == (b[0] >= -32 & b[0] < -16);
        //@ check n == (b[0] == 0 & b[1] == 0 & b[2] == 0 & b[3] == 0);
        //@ check k == (b[0] == -87 & b[1] == -2);
        //@ check !(l & m) & !(l & n);
    }

    public static void privateV4(byte[] b) throws java.io.IOException {
        if (b.length != 4) return;
        InetAddress c = InetAddress.getByAddress(with(b, (byte)10, (byte)1, (byte)2)), d = InetAddress.getByAddress(with(b, (byte)-64, (byte)-88, (byte)2));
        InetAddress e = InetAddress.getByAddress(with(b, (byte)-84, (byte)20, (byte)2)), f = InetAddress.getByAddress(with(b, (byte)-84, (byte)32, (byte)2));
        boolean x = c.isSiteLocalAddress(), y = d.isSiteLocalAddress(), z = e.isSiteLocalAddress(), w = f.isSiteLocalAddress();
        //@ check x & y & z & !w;
    }

    public static void scopesV4(byte[] b) throws java.io.IOException {
        if (b.length != 4) return;
        InetAddress a = InetAddress.getByAddress(b);
        boolean g = a.isMCGlobal(), n = a.isMCNodeLocal(), l = a.isMCLinkLocal(), s = a.isMCSiteLocal(), o = a.isMCOrgLocal(), m = a.isMulticastAddress();
        //@ check !n & !(g & l) & !(s & o);
        //@ check g | l | s | o ==> m;
    }

    public static void loopback() throws java.io.IOException {
        InetAddress a = InetAddress.getLoopbackAddress(), c = InetAddress.getByName(null);
        boolean x = a.isLoopbackAddress(), y = c.isLoopbackAddress();
        //@ check x & y;
    }

    public static void wrong_multicast(byte[] b) throws java.io.IOException {
        if (b.length != 4) return;
        InetAddress a = InetAddress.getByAddress(b);
        boolean g = a.isMCGlobal(), m = a.isMulticastAddress();
        //@ check m ==> g;
    }

    public static void sameHash(InetAddress x) throws java.io.IOException {
        int h = x.hashCode();
        int k = x.hashCode();
        //@ check h == k;
    }
}
