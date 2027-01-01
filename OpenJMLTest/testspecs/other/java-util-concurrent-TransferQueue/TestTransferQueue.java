import java.util.concurrent.*;

public class TestTransferQueue {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        tryTransfer(new LinkedTransferQueue<String>(), "a");
        System.out.println("DONE");
    }

    public static void tryTransfer(TransferQueue<String> q, String a) {
        //@ assume q.isEmpty();
        boolean b = q.tryTransfer(a);
        boolean e = q.isEmpty();
        //@ check e;
    }
}
