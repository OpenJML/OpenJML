// In an inner class, a frame clause naming an outer field by its simple name denotes the enclosing instance's field (#1314)
public class TestJava {
    public int f;
    public int g;

    class Inner {
        public int h;

        //@ assignable f;
        void a() { f = 5; }

        //@ requires -100 < f < 100;
        //@ assignable f;
        void b() { f += 5; f++; }

        //@ assignable f;
        void c() { TestJava.this.f = 5; }

        //@ assignable h;
        void d() { h = 5; }

        //@ assignable f;
        void bad() { g = 5; }

        //@ requires -100 < f < 100;
        //@ assignable g;
        void badCompound() { f += 5; f++; }

        //@ assignable f;
        void setF() { f = 1; }

        //@ assignable f;
        void caller() { setF(); }

        //@ assignable g;
        void badCaller() { setF(); }

        class Inner2 {
            //@ assignable f;
            void e() { f = 5; }

            //@ assignable h;
            void k() { h = 5; }

            public int p;

            //@ assignable h;
            void bad2() { f = 5; }

            //@ requires -100 < h < 100;
            //@ assignable f;
            void bad2Compound() { h += 5; p = 1; }

            //@ assignable h;
            void bad2Caller() { setF(); }

            class Inner3 {
                //@ assignable f, h, p;
                void ok3() { f = 1; h = 2; p = 3; }

                //@ assignable \nothing;
                void bad3() { f = 1; h = 2; p = 3; }
            }
        }
    }
}
