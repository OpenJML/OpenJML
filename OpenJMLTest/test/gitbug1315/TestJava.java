// A frame clause naming a field through a qualified this, in an inner class with a precondition (#1315)
public class TestJava {
    public int f;

    class Inner {
        //@ requires -100 < f < 100;
        //@ assignable TestJava.this.f;
        void a() { f = 5; }

        //@ requires -100 < f < 100;
        //@ assignable TestJava.this.f;
        void b() { f += 5; }

        //@ requires -100 < f < 100;
        //@ assignable TestJava.this.f;
        void c() { TestJava.this.f += 5; }

        //@ requires -100 < f < 100;
        //@ assignable \nothing;
        void bad() { f = 5; }

        //@ requires -100 < f < 100;
        //@ assignable TestJava.this.f;
        //@ ensures TestJava.this.f == \old(TestJava.this.f) + 1;
        void e() { f++; }

        //@ requires -100 < f < 100;
        //@ assignable TestJava.this.f;
        //@ ensures TestJava.this.f == \old(TestJava.this.f);
        void bad2() { f++; }

        class Inner2 {
            //@ requires -100 < f < 100;
            //@ assignable TestJava.this.f;
            void d() { f -= 5; }
        }
    }
}
