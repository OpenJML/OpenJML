import java.io.IOException;
import java.net.SocketAddress;
import java.nio.channels.NetworkChannel;
import java.nio.channels.ServerSocketChannel;
import java.util.*;

// List.remove(Object) of an absent element returns false; ServerSocketChannel.bind accepts null and may fail (#1439).
// Every wrong_ method must be reported (once); the others must verify.
public class Test {

    //@ requires !list.contains(s);
    static void removeAbsent(List<String> list, String s) {
        int n = list.size();
        boolean b = list.remove(s);
        //@ check !b;
        //@ check list.size() == n;
        //@ check !list.contains(s);
    }
    //@ requires !list.contains(s);
    static void wrong_removeAbsent(List<String> list, String s) {
        boolean b = list.remove(s);
        //@ check b;
    }
    //@ requires !list.contains(s);
    static void removeAbsentArrayList(ArrayList<String> list, String s) {
        boolean b = list.remove(s);
        //@ check !b;
    }
    //@ requires !list.contains(s);
    static void wrong_removeAbsentArrayList(ArrayList<String> list, String s) {
        boolean b = list.remove(s);
        //@ check false;
    }
    //@ public normal_behavior
    //@   requires !list.contains(s);
    public static void removeThrowsNothing(List<String> list, String s) {
        list.remove(s);
    }

    static void bindNull(ServerSocketChannel c) throws IOException {
        ServerSocketChannel r = c.bind(null);
        //@ check r == c;
        r = c.bind(null, 5);
        //@ check r == c;
    }
    static void wrong_bindNull(ServerSocketChannel c) throws IOException {
        c.bind(null);
        //@ check false;
    }
    static void wrong_bindNullBacklog(ServerSocketChannel c) throws IOException {
        c.bind(null, 5);
        //@ check false;
    }
    static void bindNullNetworkChannel(NetworkChannel c) throws IOException {
        c.bind(null);
    }
    static void wrong_bindFails(ServerSocketChannel c, SocketAddress a) {
        try {
            c.bind(a);
        } catch (IOException e) {
            //@ unreachable;
        }
    }
}
