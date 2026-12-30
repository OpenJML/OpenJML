import java.net.*;

public class TestDatagramPacket {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        wrong_construct_3();
        wrong_construct_4();
        constructOffset(2, 5);
        wrong_constructOffset_1(2, 5);
        wrong_constructOffset_2(2, 5);
        wrong_constructOffset_3(2, 5);
        constructAddress(InetAddress.getLoopbackAddress());
        wrong_constructAddress_1(InetAddress.getLoopbackAddress());
        wrong_constructAddress_2(InetAddress.getLoopbackAddress());
        wrong_constructAddress_3(InetAddress.getLoopbackAddress());
        wrong_constructAddress_4(InetAddress.getLoopbackAddress());
        constructSocketAddress(InetAddress.getLoopbackAddress());
        wrong_constructSocketAddress_1(InetAddress.getLoopbackAddress());
        wrong_constructSocketAddress_2(InetAddress.getLoopbackAddress());
        wrong_constructSocketAddress_3(InetAddress.getLoopbackAddress());
        setters(InetAddress.getLoopbackAddress());
        wrong_setters_1(InetAddress.getLoopbackAddress());
        wrong_setters_2(InetAddress.getLoopbackAddress());
        wrong_setters_3(InetAddress.getLoopbackAddress());
        wrong_setters_4(InetAddress.getLoopbackAddress());
        wrong_setters_5(InetAddress.getLoopbackAddress());
        wrong_setters_6(InetAddress.getLoopbackAddress());
        wrong_setters_7(InetAddress.getLoopbackAddress());
        wrong_setters_8(InetAddress.getLoopbackAddress());
        wrong_setters_9(InetAddress.getLoopbackAddress());
        socketAddress(InetAddress.getLoopbackAddress());
        wrong_socketAddress_1(InetAddress.getLoopbackAddress());
        wrong_socketAddress_2(InetAddress.getLoopbackAddress());
        wrong_socketAddress_3(InetAddress.getLoopbackAddress());
        badLength();
        wrong_badLength();
        badPort();
        wrong_badPort();
        badSetLength();
        wrong_badSetLength();
        nullSocketAddress();
        wrong_nullSocketAddress();
        getSetPort(new DatagramPacket(new byte[2], 2), 1, 2);
        badData(new byte[2], 1, 2);
        getSetAddress(new InetSocketAddress(InetAddress.getLoopbackAddress(), 5), new InetSocketAddress(InetAddress.getLoopbackAddress(), 6));
        System.out.println("DONE");
    }

    public static void construct() {
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 5);
        //@ check p.getData() == b;
        //@ check p.getOffset() == 0;
        //@ check p.getLength() == 5;
        //@ check p.getAddress() == null;
    }

    public static void constructOffset(int off, int len) {
        //@ assume 0 <= off <= 5 && 0 <= len <= 5;
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, off, len);
        //@ check p.getData() == b;
        //@ check p.getOffset() == off;
        //@ check p.getLength() == len;
    }

    public static void constructAddress(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, a, 80);
        //@ check p.getAddress() == a;
        //@ check p.getPort() == 80;
        DatagramPacket q = new DatagramPacket(new byte[10], 1, 5, a, 80);
        //@ check q.getAddress() == a;
        //@ check q.getOffset() == 1;
    }

    public static void constructSocketAddress(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, new InetSocketAddress(a, 80));
        //@ check p.getAddress() == a;
        //@ check p.getPort() == 80;
        DatagramPacket q = new DatagramPacket(new byte[10], 1, 5, new InetSocketAddress(a, 80));
        //@ check q.getAddress() == a;
    }

    public static void setters(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        //@ check p.getData() == c;
        //@ check p.getOffset() == 3;
        //@ check p.getLength() == 4;
        p.setLength(17);
        //@ check p.getLength() == 17;
        p.setPort(81);
        //@ check p.getPort() == 81;
        p.setAddress(a);
        //@ check p.getAddress() == a;
        p.setAddress(null);
        //@ check p.getAddress() == null;
        p.setData(c);
        //@ check p.getOffset() == 0;
        //@ check p.getLength() == 20;
    }

    public static void socketAddress(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        p.setSocketAddress(new InetSocketAddress(a, 80));
        //@ check p.getAddress() == a;
        InetSocketAddress s = (InetSocketAddress)p.getSocketAddress();
        //@ check s.getPort() == 80;
        //@ check s.getAddress() == a;
    }

    public static void badLength() {
        boolean thrown = false;
        try { new DatagramPacket(new byte[10], 11); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badPort() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        boolean thrown = false;
        try { p.setPort(65536); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badSetLength() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, 5);
        boolean thrown = false;
        try { p.setLength(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullSocketAddress() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        boolean thrown = false;
        try { p.setSocketAddress(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_1() {
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 5);
        //@ check p.getData() != b;
    }

    public static void wrong_construct_2() {
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 5);
        //@ check p.getOffset() != 0;
    }

    public static void wrong_construct_3() {
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 5);
        //@ check p.getLength() != 5;
    }

    public static void wrong_construct_4() {
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, 5);
        //@ check p.getAddress() != null;
    }

    public static void wrong_constructOffset_1(int off, int len) {
        //@ assume 0 <= off <= 5 && 0 <= len <= 5;
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, off, len);
        //@ check p.getData() != b;
    }

    public static void wrong_constructOffset_2(int off, int len) {
        //@ assume 0 <= off <= 5 && 0 <= len <= 5;
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, off, len);
        //@ check p.getOffset() != off;
    }

    public static void wrong_constructOffset_3(int off, int len) {
        //@ assume 0 <= off <= 5 && 0 <= len <= 5;
        byte[] b = new byte[10];
        DatagramPacket p = new DatagramPacket(b, off, len);
        //@ check p.getLength() != len;
    }

    public static void wrong_constructAddress_1(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, a, 80);
        //@ check p.getAddress() != a;
    }

    public static void wrong_constructAddress_2(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, a, 80);
        //@ check p.getPort() != 80;
    }

    public static void wrong_constructAddress_3(InetAddress a) {
        DatagramPacket q = new DatagramPacket(new byte[10], 1, 5, a, 80);
        //@ check q.getAddress() != a;
    }

    public static void wrong_constructAddress_4(InetAddress a) {
        DatagramPacket q = new DatagramPacket(new byte[10], 1, 5, a, 80);
        //@ check q.getOffset() != 1;
    }

    public static void wrong_constructSocketAddress_1(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, new InetSocketAddress(a, 80));
        //@ check p.getAddress() != a;
    }

    public static void wrong_constructSocketAddress_2(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, new InetSocketAddress(a, 80));
        //@ check p.getPort() != 80;
    }

    public static void wrong_constructSocketAddress_3(InetAddress a) {
        DatagramPacket q = new DatagramPacket(new byte[10], 1, 5, new InetSocketAddress(a, 80));
        //@ check q.getAddress() != a;
    }

    public static void wrong_setters_1(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        //@ check p.getData() != c;
    }

    public static void wrong_setters_2(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        //@ check p.getOffset() != 3;
    }

    public static void wrong_setters_3(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        //@ check p.getLength() != 4;
    }

    public static void wrong_setters_4(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        //@ check p.getLength() != 17;
    }

    public static void wrong_setters_5(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        p.setPort(81);
        //@ check p.getPort() != 81;
    }

    public static void wrong_setters_6(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        p.setPort(81);
        p.setAddress(a);
        //@ check p.getAddress() != a;
    }

    public static void wrong_setters_7(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        p.setPort(81);
        p.setAddress(a);
        p.setAddress(null);
        //@ check p.getAddress() != null;
    }

    public static void wrong_setters_8(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        p.setPort(81);
        p.setAddress(a);
        p.setAddress(null);
        p.setData(c);
        //@ check p.getOffset() != 0;
    }

    public static void wrong_setters_9(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        byte[] c = new byte[20];
        p.setData(c, 3, 4);
        p.setLength(17);
        p.setPort(81);
        p.setAddress(a);
        p.setAddress(null);
        p.setData(c);
        //@ check p.getLength() != 20;
    }

    public static void wrong_socketAddress_1(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        p.setSocketAddress(new InetSocketAddress(a, 80));
        //@ check p.getAddress() != a;
    }

    public static void wrong_socketAddress_2(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        p.setSocketAddress(new InetSocketAddress(a, 80));
        InetSocketAddress s = (InetSocketAddress)p.getSocketAddress();
        //@ check s.getPort() != 80;
    }

    public static void wrong_socketAddress_3(InetAddress a) {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        p.setSocketAddress(new InetSocketAddress(a, 80));
        InetSocketAddress s = (InetSocketAddress)p.getSocketAddress();
        //@ check s.getAddress() != a;
    }

    public static void wrong_badLength() {
        boolean thrown = false;
        try { new DatagramPacket(new byte[10], 11); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badPort() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        boolean thrown = false;
        try { p.setPort(65536); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badSetLength() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5, 5);
        boolean thrown = false;
        try { p.setLength(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullSocketAddress() {
        DatagramPacket p = new DatagramPacket(new byte[10], 5);
        boolean thrown = false;
        try { p.setSocketAddress(null); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void getSetPort(DatagramPacket x, int a, int b) {
        if (a < 0 || b < 0 || a > 65535 || b > 65535) return;
        int p = x.getPort();
        x.setPort(a);
        int q = x.getPort();
        x.setPort(b);
        int r = x.getPort();
        x.setPort(q);
        int s = x.getPort();
        //@ check q == a & r == b & s == a;
    }

    public static void badData(byte[] b, int o, int n) {
        if (o >= 0 && n >= 0 && n <= b.length - o) return;
        DatagramPacket p = new DatagramPacket(new byte[2], 2);
        boolean t = false;
        try { p.setData(b, o, n); } catch (IllegalArgumentException e) { t = true; }
        //@ check t;
    }

    public static void getSetAddress(InetSocketAddress a, InetSocketAddress b) {
        if (a.isUnresolved() || b.isUnresolved()) return;
        DatagramPacket p = new DatagramPacket(new byte[2], 2);
        p.setSocketAddress(a);
        int i = p.getPort(), m = a.getPort();
        p.setSocketAddress(b);
        int j = p.getPort(), n = b.getPort();
        //@ check i == m & j == n;
    }
}
