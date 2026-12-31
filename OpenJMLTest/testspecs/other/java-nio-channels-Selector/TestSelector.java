import java.nio.channels.*;

public class TestSelector {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        open();
        wrong_open_1();
        wrong_open_2();
        select(Selector.open());
        wrong_select_1(Selector.open());
        wrong_select_2(Selector.open());
        badTimeout(Selector.open());
        wrong_badTimeout(Selector.open());
        query(ready());
        wrong_query_1(ready());
        wrong_query_2(ready());
        wrong_query_3(ready());
        waiting(ready());
        wrong_waiting(ready());
        actions(ready(), new Action());
        wrong_actions_1(ready(), new Action());
        wrong_actions_2(ready(), new Action());
        wrong_actions_3(ready(), new Action());
        badActionTimeout(ready(), new Action());
        wrong_badActionTimeout(ready(), new Action());
        System.out.println("DONE");
    }

    // Calls the protected constructor
    abstract static class MySelector extends Selector {
        public MySelector() {
            super();
            //-RAC@ check isOpen;
        }
    }

    static class Action implements java.util.function.Consumer<SelectionKey> {
        public Action() { }
        public void accept(SelectionKey k) { }
    }

    // A selector with a key that is ready
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static Selector ready() throws java.io.IOException {
        Selector s = Selector.open();
        Pipe p = Pipe.open();
        p.sink().configureBlocking(false).register(s, SelectionKey.OP_WRITE);
        return s;
    }

    public static void open() throws java.io.IOException {
        Selector s = Selector.open();
        boolean b = s.isOpen();
        //@ check b;
        s.close();
        b = s.isOpen();
        //@ check !b;
    }

    public static void select(Selector s) throws java.io.IOException {
        int n = s.selectNow();
        //@ check n >= 0;
        Selector t = s.wakeup();
        //@ check t == s;
    }

    public static void badTimeout(Selector s) throws java.io.IOException {
        boolean thrown = false;
        try { s.select(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_open_1() throws java.io.IOException {
        Selector s = Selector.open();
        boolean b = s.isOpen();
        //@ check !b;
    }

    public static void wrong_open_2() throws java.io.IOException {
        Selector s = Selector.open();
        boolean b = s.isOpen();
        s.close();
        b = s.isOpen();
        //@ check b;
    }

    public static void wrong_select_1(Selector s) throws java.io.IOException {
        int n = s.selectNow();
        //@ check !(n >= 0);
    }

    public static void wrong_select_2(Selector s) throws java.io.IOException {
        int n = s.selectNow();
        Selector t = s.wakeup();
        //@ check t != s;
    }

    public static void wrong_badTimeout(Selector s) throws java.io.IOException {
        boolean thrown = false;
        try { s.select(-1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void query(Selector s) throws java.io.IOException {
        java.util.Set<SelectionKey> k = s.keys(), t = s.selectedKeys();
        //@ check k != null;
        //@ check t != null;
        java.nio.channels.spi.SelectorProvider p = s.provider();
        //@ check p == s.provider();
    }

    public static void waiting(Selector s) throws java.io.IOException {
        int n = s.select();
        //@ check n >= 0;
    }

    public static void actions(Selector s, Action a) throws java.io.IOException {
        int n = s.select(a);
        //@ check n >= 0;
        n = s.selectNow(a);
        //@ check n >= 0;
        n = s.select(a, 5);
        //@ check n >= 0;
    }

    public static void badActionTimeout(Selector s, Action a) throws java.io.IOException {
        boolean thrown = false;
        try { s.select(a, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_query_1(Selector s) throws java.io.IOException {
        java.util.Set<SelectionKey> k = s.keys(), t = s.selectedKeys();
        //@ check k == null;
    }

    public static void wrong_query_2(Selector s) throws java.io.IOException {
        java.util.Set<SelectionKey> k = s.keys(), t = s.selectedKeys();
        //@ check t == null;
    }

    public static void wrong_query_3(Selector s) throws java.io.IOException {
        java.util.Set<SelectionKey> k = s.keys(), t = s.selectedKeys();
        java.nio.channels.spi.SelectorProvider p = s.provider();
        //@ check p != s.provider();
    }

    public static void wrong_waiting(Selector s) throws java.io.IOException {
        int n = s.select();
        //@ check !(n >= 0);
    }

    public static void wrong_actions_1(Selector s, Action a) throws java.io.IOException {
        int n = s.select(a);
        //@ check !(n >= 0);
    }

    public static void wrong_actions_2(Selector s, Action a) throws java.io.IOException {
        int n = s.select(a);
        n = s.selectNow(a);
        //@ check !(n >= 0);
    }

    public static void wrong_actions_3(Selector s, Action a) throws java.io.IOException {
        int n = s.select(a);
        n = s.selectNow(a);
        n = s.select(a, 5);
        //@ check !(n >= 0);
    }

    public static void wrong_badActionTimeout(Selector s, Action a) throws java.io.IOException {
        boolean thrown = false;
        try { s.select(a, -1); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }
}
