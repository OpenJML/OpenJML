import java.net.spi.*;
import java.net.*;

public class TestInetAddressResolver {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.net.UnknownHostException {
        policy();
        policyAny(3);
        noKind();
        bothFirst();
        firstNotIncluded();
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws java.net.UnknownHostException {
        lookup(null);
        badAddress(null);
    }

    public static void policy() throws java.net.UnknownHostException {
        InetAddressResolver.LookupPolicy p = InetAddressResolver.LookupPolicy.of(InetAddressResolver.LookupPolicy.IPV4 | InetAddressResolver.LookupPolicy.IPV4_FIRST);
        int c = p.characteristics();
        //@ check c == 5;
    }

    public static void policyAny(int n) throws java.net.UnknownHostException {
        if ((n & 3) == 0 || (n & 12) != 0) return;
        int c = InetAddressResolver.LookupPolicy.of(n).characteristics();
        //@ check c == n;
    }

    public static void noKind() throws java.net.UnknownHostException {
        boolean thrown = false;
        try { InetAddressResolver.LookupPolicy.of(0); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void bothFirst() throws java.net.UnknownHostException {
        boolean thrown = false;
        try { InetAddressResolver.LookupPolicy.of(15); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void firstNotIncluded() throws java.net.UnknownHostException {
        boolean thrown = false;
        try { InetAddressResolver.LookupPolicy.of(6); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void lookup(InetAddressResolver r) throws java.net.UnknownHostException {
        java.util.stream.Stream<InetAddress> s = r.lookupByName("a", InetAddressResolver.LookupPolicy.of(1));
        //@ check s != null;
        String n = r.lookupByAddress(new byte[4]);
        //@ check n != null;
    }

    public static void badAddress(InetAddressResolver r) throws java.net.UnknownHostException {
        boolean thrown = false;
        try { r.lookupByAddress(new byte[5]); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }
}
