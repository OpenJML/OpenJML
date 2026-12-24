// A compound assignment to an outer field from an inner class does not null-check the enclosing instance (#1260)
public class TestJava {
    public int f;

    class Inner {
        //@ requires -100 < f < 100;
        //@ assignable \everything;
        Inner(int k) {
            f += 5;
        }

        //@ requires -100 < f < 100;
        //@ assignable \everything;
        void m() {
            f += 5;
            f++;
        }

        //@ assignable \nothing;
        Inner() {}

        class Inner2 {
            //@ requires -100 < f < 100;
            //@ assignable \everything;
            void m2() {
                f -= 5;
            }
        }
    }

    // A null outer instance is still reported where the inner object is created
    static void q(/*@ nullable */ TestJava o) {
        Inner i = o.new Inner();
    }
}
