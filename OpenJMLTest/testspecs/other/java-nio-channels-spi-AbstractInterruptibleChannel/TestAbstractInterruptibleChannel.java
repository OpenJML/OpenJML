import java.nio.channels.spi.*;

public class TestAbstractInterruptibleChannel {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(new MyChannel());
        wrong_close(new MyChannel());
        operate(new MyChannel());
        wrong_operate(new MyChannel());
        System.out.println("DONE");
    }

    abstract static class Closer extends AbstractInterruptibleChannel {
        public Closer() { }

        public void implClose() throws java.io.IOException { implCloseChannel(); }
    }

    static class MyChannel extends AbstractInterruptibleChannel {
        public MyChannel() { }

        protected void implCloseChannel() { }

        public void operate(boolean completed) throws java.nio.channels.AsynchronousCloseException {
            begin();
            end(completed);
        }

        public void implClose() throws java.io.IOException { implCloseChannel(); }
    }

    public static void close(AbstractInterruptibleChannel c) throws java.io.IOException {
        c.close();
        boolean b = c.isOpen();
        //@ check !b;
    }

    public static void operate(MyChannel c) throws java.io.IOException {
        c.operate(true);
        c.implClose();
        //@ check c != null;
    }

    public static void wrong_close(AbstractInterruptibleChannel c) throws java.io.IOException {
        c.close();
        boolean b = c.isOpen();
        //@ check b;
    }

    public static void wrong_operate(MyChannel c) throws java.io.IOException {
        c.operate(true);
        c.implClose();
        //@ check c == null;
    }

}
