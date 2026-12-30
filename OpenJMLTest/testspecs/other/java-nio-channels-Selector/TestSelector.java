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
        System.out.println("DONE");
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
}
