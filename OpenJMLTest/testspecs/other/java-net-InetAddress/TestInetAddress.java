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
        loopback();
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
        System.out.println("DONE");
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

    public static void loopback() throws IOException {
        InetAddress a = InetAddress.getLoopbackAddress();
        byte[] b = a.getAddress();
        //@ check b.length == 4 || b.length == 16;
        InetAddress n = InetAddress.getByName(null);
        //@ check n != null;
        InetAddress[] all = InetAddress.getAllByName("127.0.0.1");
        //@ check all.length > 0;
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
}
