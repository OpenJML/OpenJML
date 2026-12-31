import java.nio.channels.spi.*;
import java.nio.channels.*;

public class TestAbstractSelectionKey {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        cancel(key());
        wrong_cancel(key());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MyAbstractSelectionKey extends AbstractSelectionKey {
        public MyAbstractSelectionKey() {
            super();
            //@ check this != null;
        }
    }

    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static AbstractSelectionKey key() throws java.io.IOException {
        return (AbstractSelectionKey)Pipe.open().source().configureBlocking(false).register(Selector.open(), SelectionKey.OP_READ);
    }

    public static void cancel(AbstractSelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean b = k.isValid();
        //@ check !b;
    }

    public static void wrong_cancel(AbstractSelectionKey k) throws java.io.IOException {
        k.cancel();
        boolean b = k.isValid();
        //@ check b;
    }
}
