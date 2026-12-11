// Qualified this and super where X encloses the current class by more than one level (#1129)
class Base {
    //@ ensures \result >= 5;
    public int m() { return 5; }
}

public class Outer extends Base {
    public int f;

    //@ also ensures \result == 6;
    public int m() { return 6; }

    class Mid {
        public int g;

        class In {
            public int h;

            //@ ensures \result == Outer.this.f;
            int a1() { return Outer.this.f; } // verifies

            //@ ensures \result == Mid.this.g;
            int a2() { return Mid.this.g; } // verifies

            //@ ensures \result >= 5;
            int a3() { return Outer.super.m(); } // verifies

            //@ ensures \result == 6;
            int a4() { return Outer.super.m(); } // fails: Base.m is called, not Outer.m

            //@ ensures \result == Mid.this.g;
            int a5() { return Outer.this.f; } // fails: Outer.this is not Mid.this

            //@ ensures \result == Outer.this.f;
            int a6() { return f; } // verifies: f is Outer.this.f
        }
    }
}
