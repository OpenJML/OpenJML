import java.util.concurrent.locks.*;

public class TestReadWriteLock {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        locks(new ReentrantReadWriteLock());
        System.out.println("DONE");
    }

    public static void locks(ReadWriteLock rw) {
        Lock r = rw.readLock();
        Lock w = rw.writeLock();
        //@ check r != null && w != null;
    }
}
