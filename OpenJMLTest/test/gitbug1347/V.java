import java.util.Vector;

// The code after each Vector mutator is reachable: each 'check false' is reported (#1347)
public class V {
    public static void addElement() {
        Vector<Integer> a = new Vector<Integer>();
        a.addElement(5);
        //@ check false;
    }

    public static void add() {
        Vector<Integer> a = new Vector<Integer>();
        a.add(5);
        //@ check false;
    }

    public static void insertElementAt(Vector<Integer> a) {
        a.insertElementAt(5, a.size());
        //@ check false;
    }

    public static void setElementAt(Vector<Integer> a) {
        //@ assume a.size() > 0;
        a.setElementAt(5, 0);
        //@ check false;
    }

    public static void set(Vector<Integer> a) {
        //@ assume a.size() > 0;
        a.set(0, 5);
        //@ check false;
    }

    public static void removeIndex(Vector<Integer> a) {
        //@ assume a.size() > 0;
        a.remove(0);
        //@ check false;
    }

    public static void removeElement(Vector<Integer> a) {
        Integer one = 1;
        a.removeElement(one);
        //@ check false;
    }

    public static void removeElementAt(Vector<Integer> a) {
        //@ assume a.size() > 0;
        a.removeElementAt(0);
        //@ check false;
    }

    public static void removeAllElements(Vector<Integer> a) {
        a.removeAllElements();
        //@ check false;
    }

    public static void setSize(Vector<Integer> a) {
        a.setSize(0);
        //@ check false;
    }

    public static void trimToSize(Vector<Integer> a) {
        a.trimToSize();
        //@ check false;
    }

    public static void ensureCapacity(Vector<Integer> a) {
        a.ensureCapacity(100);
        //@ check false;
    }

    public static void many() {
        Vector<Integer> a = new Vector<Integer>(1);
        a.addElement(1);
        a.addElement(2);
        a.addElement(3);
        //@ check a.size() == 3;
        //@ check false;
    }
}
