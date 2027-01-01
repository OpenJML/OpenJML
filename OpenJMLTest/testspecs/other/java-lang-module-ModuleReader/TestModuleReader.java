import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleReader {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        read(reader());
        nullName(reader(), null);
        nullBuffer(reader(), null);
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static ModuleReference ref() {
        return ModuleFinder.ofSystem().find("java.base").get();
    }
    @org.jmlspecs.annotation.SkipEsc
    static ModuleReader reader() {
        try {
            return ref().open();
        } catch (IOException e) {
            throw new RuntimeException(e);
        }
    }

    public static void read(ModuleReader r) {
        try {
            Optional<URI> u = r.find("no/such");
            Optional<InputStream> i = r.open("no/such");
            Optional<ByteBuffer> b = r.read("no/such");
            Object l = r.list();
            r.close();
            //@ check u != null && i != null && b != null && l != null;
        } catch (IOException e) {
        }
    }

    public static void nullName(ModuleReader r, /*@ nullable */ String z) {
        //@ assume z == null;
        try {
            r.find(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException e) {
        }
    }

    public static void nullBuffer(ModuleReader r, /*@ nullable */ ByteBuffer z) {
        //@ assume z == null;
        try {
            r.release(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
