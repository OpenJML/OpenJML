import java.net.*;

public class TestInetSocketAddress {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        port(80);
        wrong_port_1(80);
        wrong_port_2(80);
        wrong_port_3(80);
        address(InetAddress.getLoopbackAddress());
        wrong_address_1(InetAddress.getLoopbackAddress());
        wrong_address_2(InetAddress.getLoopbackAddress());
        wrong_address_3(InetAddress.getLoopbackAddress());
        nullAddress();
        wrong_nullAddress();
        hostname();
        wrong_hostname_1();
        wrong_hostname_2();
        wrong_hostname_3();
        unresolved();
        wrong_unresolved_1();
        wrong_unresolved_2();
        wrong_unresolved_3();
        wrong_unresolved_4();
        wrong_unresolved_5();
        badPort();
        wrong_badPort();
        badPort2(InetAddress.getLoopbackAddress());
        wrong_badPort2(InetAddress.getLoopbackAddress());
        nullHost();
        wrong_nullHost();
        nullHost2();
        wrong_nullHost2();
        equality();
        wrong_equality_1();
        wrong_equality_2();
        wrong_equality_3();
        wrong_equality_4();
        System.out.println("DONE");
    }

    public static void port(int p) {
        //@ assume 0 <= p <= 65535;
        InetSocketAddress a = new InetSocketAddress(p);
        //@ check a.getPort() == p;
        //@ check a.getAddress() != null;
        //@ check !a.isUnresolved();
    }

    public static void address(InetAddress i) {
        InetSocketAddress a = new InetSocketAddress(i, 80);
        //@ check a.getPort() == 80;
        //@ check a.getAddress() == i;
        //@ check !a.isUnresolved();
    }

    public static void nullAddress() {
        InetSocketAddress a = new InetSocketAddress((InetAddress) null, 80);
        //@ check a.getAddress() != null;
    }

    public static void hostname() {
        InetSocketAddress a = new InetSocketAddress("127.0.0.1", 80);
        //@ check a.getPort() == 80;
        //@ check a.isUnresolved() == (a.getAddress() == null);
        String s = a.getHostName();
        //@ check s != null;
    }

    public static void unresolved() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        //@ check a.isUnresolved();
        //@ check a.getAddress() == null;
        //@ check a.getPort() == 80;
        String s = a.getHostString();
        //@ check s != null;
        String t = a.toString();
        //@ check t != null;
    }

    public static void badPort() {
        boolean thrown = false;
        try { new InetSocketAddress(65536); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void badPort2(InetAddress i) {
        boolean thrown = false;
        try { new InetSocketAddress(i, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullHost() {
        boolean thrown = false;
        try { new InetSocketAddress((String) null, 80); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void nullHost2() {
        boolean thrown = false;
        try { InetSocketAddress.createUnresolved(null, 80); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void equality() {
        InetSocketAddress a = new InetSocketAddress(80);
        boolean b = a.equals(new InetSocketAddress(81));
        //@ check !b;
        boolean c = a.equals(null);
        //@ check !c;
        boolean d = a.equals(a);
        //@ check d;
        boolean e = a.equals(InetSocketAddress.createUnresolved("h", 80));
        //@ check !e;
        int h = a.hashCode();
    }

    public static void wrong_port_1(int p) {
        //@ assume 0 <= p <= 65535;
        InetSocketAddress a = new InetSocketAddress(p);
        //@ check a.getPort() != p;
    }

    public static void wrong_port_2(int p) {
        //@ assume 0 <= p <= 65535;
        InetSocketAddress a = new InetSocketAddress(p);
        //@ check a.getAddress() == null;
    }

    public static void wrong_port_3(int p) {
        //@ assume 0 <= p <= 65535;
        InetSocketAddress a = new InetSocketAddress(p);
        //@ check a.isUnresolved();
    }

    public static void wrong_address_1(InetAddress i) {
        InetSocketAddress a = new InetSocketAddress(i, 80);
        //@ check a.getPort() != 80;
    }

    public static void wrong_address_2(InetAddress i) {
        InetSocketAddress a = new InetSocketAddress(i, 80);
        //@ check a.getAddress() != i;
    }

    public static void wrong_address_3(InetAddress i) {
        InetSocketAddress a = new InetSocketAddress(i, 80);
        //@ check a.isUnresolved();
    }

    public static void wrong_nullAddress() {
        InetSocketAddress a = new InetSocketAddress((InetAddress) null, 80);
        //@ check a.getAddress() == null;
    }

    public static void wrong_hostname_1() {
        InetSocketAddress a = new InetSocketAddress("127.0.0.1", 80);
        //@ check a.getPort() != 80;
    }

    public static void wrong_hostname_2() {
        InetSocketAddress a = new InetSocketAddress("127.0.0.1", 80);
        //@ check !(a.isUnresolved() == (a.getAddress() == null));
    }

    public static void wrong_hostname_3() {
        InetSocketAddress a = new InetSocketAddress("127.0.0.1", 80);
        String s = a.getHostName();
        //@ check s == null;
    }

    public static void wrong_unresolved_1() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        //@ check !a.isUnresolved();
    }

    public static void wrong_unresolved_2() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        //@ check a.getAddress() != null;
    }

    public static void wrong_unresolved_3() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        //@ check a.getPort() != 80;
    }

    public static void wrong_unresolved_4() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        String s = a.getHostString();
        //@ check s == null;
    }

    public static void wrong_unresolved_5() {
        InetSocketAddress a = InetSocketAddress.createUnresolved("h", 80);
        String s = a.getHostString();
        String t = a.toString();
        //@ check t == null;
    }

    public static void wrong_badPort() {
        boolean thrown = false;
        try { new InetSocketAddress(65536); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_badPort2(InetAddress i) {
        boolean thrown = false;
        try { new InetSocketAddress(i, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullHost() {
        boolean thrown = false;
        try { new InetSocketAddress((String) null, 80); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_nullHost2() {
        boolean thrown = false;
        try { InetSocketAddress.createUnresolved(null, 80); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void wrong_equality_1() {
        InetSocketAddress a = new InetSocketAddress(80);
        boolean b = a.equals(new InetSocketAddress(81));
        //@ check b;
    }

    public static void wrong_equality_2() {
        InetSocketAddress a = new InetSocketAddress(80);
        boolean b = a.equals(new InetSocketAddress(81));
        boolean c = a.equals(null);
        //@ check c;
    }

    public static void wrong_equality_3() {
        InetSocketAddress a = new InetSocketAddress(80);
        boolean b = a.equals(new InetSocketAddress(81));
        boolean c = a.equals(null);
        boolean d = a.equals(a);
        //@ check !d;
    }

    public static void wrong_equality_4() {
        InetSocketAddress a = new InetSocketAddress(80);
        boolean b = a.equals(new InetSocketAddress(81));
        boolean c = a.equals(null);
        boolean d = a.equals(a);
        boolean e = a.equals(InetSocketAddress.createUnresolved("h", 80));
        //@ check e;
    }
}
