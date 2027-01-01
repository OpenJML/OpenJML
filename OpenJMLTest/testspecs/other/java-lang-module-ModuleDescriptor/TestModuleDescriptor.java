import java.lang.module.*;
import java.util.*;
import java.io.*;
import java.net.URI;
import java.nio.ByteBuffer;

public class TestModuleDescriptor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        query(ModuleDescriptor.newModule("m").build());
        directives(ModuleDescriptor.newModule("m").build());
        readStream(InputStream.nullInputStream());
        readStreamPackages(InputStream.nullInputStream());
        readBuffer(ByteBuffer.allocate(4));
        readBufferPackages(ByteBuffer.allocate(4));
        nullStream(null);
        nullName(null);
        System.out.println("DONE");
    }

    public static void query(ModuleDescriptor d) {
        String n = d.name();
        Object a = d.modifiers();
        Object b = d.accessFlags();
        boolean o = d.isOpen();
        boolean u = d.isAutomatic();
        Object c = d.version();
        Object e = d.rawVersion();
        String s = d.toNameAndVersion();
        Object f = d.mainClass();
        int k = d.compareTo(d);
        boolean q = d.equals(null);
        int h = d.hashCode();
        String t = d.toString();
        //@ check n != null && a != null && c != null && !q;
    }

    public static void directives(ModuleDescriptor d) {
        Set<ModuleDescriptor.Requires> a = d.requires();
        Set<ModuleDescriptor.Exports> b = d.exports();
        Set<ModuleDescriptor.Opens> c = d.opens();
        Set<String> e = d.uses();
        Set<ModuleDescriptor.Provides> f = d.provides();
        Set<String> p = d.packages();
        //@ check a != null && b != null && c != null && e != null && f != null && p != null;
    }

    public static void readStream(InputStream s) {
        try {
            ModuleDescriptor a = ModuleDescriptor.read(s);
            //@ check a != null;
        } catch (IOException | InvalidModuleDescriptorException e) {
        }
    }

    public static void readStreamPackages(InputStream s) {
        try {
            ModuleDescriptor a = ModuleDescriptor.read(s, () -> Set.of());
            //@ check a != null;
        } catch (IOException | InvalidModuleDescriptorException e) {
        }
    }

    public static void readBuffer(ByteBuffer b) {
        try {
            ModuleDescriptor a = ModuleDescriptor.read(b);
            //@ check a != null;
        } catch (InvalidModuleDescriptorException e) {
        }
    }

    public static void readBufferPackages(ByteBuffer b) {
        try {
            ModuleDescriptor a = ModuleDescriptor.read(b, () -> Set.of());
            //@ check a != null;
        } catch (InvalidModuleDescriptorException e) {
        }
    }

    public static void nullStream(/*@ nullable */ InputStream z) {
        //@ assume z == null;
        try {
            ModuleDescriptor.read(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IOException | InvalidModuleDescriptorException e) {
        }
    }

    public static void nullName(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            ModuleDescriptor.newModule(z);
            //@ unreachable;
        } catch (IllegalArgumentException e) {
        }
    }
}
