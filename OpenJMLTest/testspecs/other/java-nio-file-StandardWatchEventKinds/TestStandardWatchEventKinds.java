import java.nio.file.*;

public class TestStandardWatchEventKinds {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        different();
        wrong_different_1();
        wrong_different_2();
        wrong_different_3();
        wrong_different_4();
        System.out.println("DONE");
    }

    public static void different() {
        //@ check StandardWatchEventKinds.ENTRY_CREATE != StandardWatchEventKinds.ENTRY_DELETE;
        //@ check StandardWatchEventKinds.ENTRY_CREATE != StandardWatchEventKinds.ENTRY_MODIFY;
        //@ check StandardWatchEventKinds.ENTRY_DELETE != StandardWatchEventKinds.ENTRY_MODIFY;
        //@ check (Object)StandardWatchEventKinds.OVERFLOW != StandardWatchEventKinds.ENTRY_MODIFY;
    }

    public static void wrong_different_1() {
        //@ check StandardWatchEventKinds.ENTRY_CREATE == StandardWatchEventKinds.ENTRY_DELETE;
    }

    public static void wrong_different_2() {
        //@ check StandardWatchEventKinds.ENTRY_CREATE == StandardWatchEventKinds.ENTRY_MODIFY;
    }

    public static void wrong_different_3() {
        //@ check StandardWatchEventKinds.ENTRY_DELETE == StandardWatchEventKinds.ENTRY_MODIFY;
    }

    public static void wrong_different_4() {
        //@ check (Object)StandardWatchEventKinds.OVERFLOW == StandardWatchEventKinds.ENTRY_MODIFY;
    }
}
