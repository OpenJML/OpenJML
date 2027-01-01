import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleReference {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ref());
        open(ref());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc
    static ModuleReference ref() {
        return ModuleFinder.ofSystem().find("java.base").get();
    }

    public static void query(ModuleReference r) {
        ModuleDescriptor a = r.descriptor();
        ModuleDescriptor b = r.descriptor();
        Optional<URI> u = r.location();
        //@ check a == b && u != null;
    }

    public static void open(ModuleReference r) {
        try {
            ModuleReader a = r.open();
            //@ check a != null;
        } catch (IOException e) {
        }
    }
}
