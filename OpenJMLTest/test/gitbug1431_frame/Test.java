// After an exception that a recommends clause describes and the caller allows, the caller knows that the call changed
// nothing, as after an exceptional_behavior case, also where another spec case has a larger frame
class Test {
    static class Base {
        //@ spec_public
        boolean open;
        //@ spec_public
        int out;

        //@ requires true;
        //@ assignable open, out;
        void put(int i) throws Exception { }
    }

    static class Derived extends Base {
        //@ also normal_behavior
        //@   recommends i >= 0 else IndexOutOfBoundsException;
        //@   assignable out;
        void put(int i) {
            if (i < 0) throw new IndexOutOfBoundsException();
            out = i;
        }
    }

    static void caught(Derived d) {
        d.open = true;
        d.out = 5;
        boolean thrown = false;
        try { d.put(-1); } catch (IndexOutOfBoundsException e) { thrown = true; }
        //@ check thrown;
        //@ check d.open;
        //@ check d.out == 5;
    }

    static void normal(Derived d) {
        d.open = true;
        d.put(1);
        //@ check d.open;
    }

    static void wrong_normal(Derived d) {
        d.out = 5;
        d.put(1);
        //@ check d.out == 5;
    }

    static void wrong_unknown(Derived d, int i) {
        d.out = 5;
        try { d.put(i); } catch (IndexOutOfBoundsException e) { }
        //@ check d.out == 5;
    }
}
