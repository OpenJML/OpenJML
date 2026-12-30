import java.io.*;

public class TestFileDescriptor {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        construct();
        wrong_construct();
        standard();
        wrong_standard_1();
        wrong_standard_2();
        sync();
        wrong_sync();
        System.out.println("DONE");
    }

    public static void construct() {
        FileDescriptor d = new FileDescriptor();
        //@ check !d.valid();
    }

    public static void standard() {
        //@ check FileDescriptor.in != FileDescriptor.out;
        //@ check FileDescriptor.out != FileDescriptor.err;
    }

    public static void sync() {
        FileDescriptor d = new FileDescriptor();
        try { d.sync(); } catch (SyncFailedException e) { }
        //@ check !d.valid();
    }

    public static void wrong_construct() {
        FileDescriptor d = new FileDescriptor();
        //@ check d.valid();
    }

    public static void wrong_standard_1() {
        //@ check FileDescriptor.in == FileDescriptor.out;
    }

    public static void wrong_standard_2() {
        //@ check FileDescriptor.out == FileDescriptor.err;
    }

    public static void wrong_sync() {
        FileDescriptor d = new FileDescriptor();
        try { d.sync(); } catch (SyncFailedException e) { }
        //@ check d.valid();
    }
}
