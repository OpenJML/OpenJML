import java.nio.channels.spi.*;
import java.nio.channels.*;

public class TestAbstractSelector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        close(SelectorProvider.provider().openSelector());
        wrong_close_1(SelectorProvider.provider().openSelector());
        wrong_close_2(SelectorProvider.provider().openSelector());
        System.out.println("DONE");
    }

    // Calls the protected members
    abstract static class MySelector extends AbstractSelector {
        public MySelector(SelectorProvider p) {
            super(p);
            //@ check provider() == p;
        }

        public void callAll(AbstractSelectableChannel c) throws java.io.IOException {
            begin();
            end();
            java.util.Set<SelectionKey> s = cancelledKeys();
            SelectionKey k = register(c, 1, "a");
            //@ check k.channel() == c;
            if (k instanceof AbstractSelectionKey a) deregister(a);
            implCloseSelector();
        }
    }

    public static void close(AbstractSelector s) throws java.io.IOException {
        SelectorProvider p = s.provider();
        //@ check p == s.provider();
        s.close();
        boolean b = s.isOpen();
        //@ check !b;
    }

    public static void wrong_close_1(AbstractSelector s) throws java.io.IOException {
        SelectorProvider p = s.provider();
        //@ check p != s.provider();
    }

    public static void wrong_close_2(AbstractSelector s) throws java.io.IOException {
        SelectorProvider p = s.provider();
        s.close();
        boolean b = s.isOpen();
        //@ check b;
    }
}
