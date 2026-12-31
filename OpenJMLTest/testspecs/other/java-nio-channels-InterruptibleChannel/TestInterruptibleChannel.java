import java.nio.channels.*;

public class TestInterruptibleChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(temp());
        System.out.println("DONE");
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static InterruptibleChannel temp() throws java.io.IOException {
        java.io.File f = java.io.File.createTempFile("TestInterruptibleChannel", null);
        f.deleteOnExit();
        return new java.io.RandomAccessFile(f, "rw").getChannel();
    }

    public static void close(InterruptibleChannel c) throws java.io.IOException {
        c.close();
        boolean b = c.isOpen();
        //@ check !b;
    }
}
