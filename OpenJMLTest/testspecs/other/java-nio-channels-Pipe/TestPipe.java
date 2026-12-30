import java.nio.channels.*;

public class TestPipe {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        wrong_open_3();
        System.out.println("DONE");
    }

    public static void open() throws java.io.IOException {
        Pipe p = Pipe.open();
        Pipe.SourceChannel s = p.source();
        Pipe.SinkChannel k = p.sink();
        //@ check s.isOpen() & k.isOpen();
        int a = s.validOps(), b = k.validOps();
        //@ check a == SelectionKey.OP_READ & b == SelectionKey.OP_WRITE;
        s.close();
        //@ check !s.isOpen();
    }

    public static void wrong_open_1() throws java.io.IOException {
        Pipe p = Pipe.open();
        Pipe.SourceChannel s = p.source();
        Pipe.SinkChannel k = p.sink();
        //@ check !(s.isOpen() & k.isOpen());
    }

    public static void wrong_open_2() throws java.io.IOException {
        Pipe p = Pipe.open();
        Pipe.SourceChannel s = p.source();
        Pipe.SinkChannel k = p.sink();
        int a = s.validOps(), b = k.validOps();
        //@ check !(a == SelectionKey.OP_READ & b == SelectionKey.OP_WRITE);
    }

    public static void wrong_open_3() throws java.io.IOException {
        Pipe p = Pipe.open();
        Pipe.SourceChannel s = p.source();
        Pipe.SinkChannel k = p.sink();
        int a = s.validOps(), b = k.validOps();
        s.close();
        //@ check s.isOpen();
    }
}
