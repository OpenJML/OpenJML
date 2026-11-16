import java.util.Observable;
import java.util.Observer;

@SuppressWarnings("deprecation")
public class TestObservable {

    static class Subject extends Observable {
        //@ public normal_behavior
        //-RAC@   ensures _count == 0 && !_changed;
        //+RAC@   ensures countObservers() == 0 && !hasChanged();
        //@ pure
        Subject() {}

        //@ public normal_behavior
        //-RAC@   assignable _changed;
        //-RAC@   ensures _changed;
        //+RAC@   ensures hasChanged();
        void change() { setChanged(); }
    }

    static class Watcher implements Observer {
        //@ also public normal_behavior
        //@   assignable \nothing;
        public void update(Observable o, Object arg) {}
    }

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        observers();
        changed();
        nullObserver();
        System.out.println("DONE");
    }

    public static void observers() {
        Subject s = new Subject();
        //@ assert s.countObservers() == 0;
        s.addObserver(new Watcher());
        //@ assert s.countObservers() <= 1;
        s.deleteObservers();
        //@ assert s.countObservers() == 0;
    }

    public static void changed() {
        Subject s = new Subject();
        //@ assert !s.hasChanged();
        s.notifyObservers();
        //@ assert !s.hasChanged();
        s.change();
        //@ assert s.hasChanged();
    }

    public static void nullObserver() {
        Subject s = new Subject();
        try {
            s.addObserver(null);
            //@ unreachable;
        } catch (NullPointerException e) {
        }
    }
}
