// An anonymous class in a field initializer uses members of the enclosing instance by their simple names (#1344)
import java.util.function.IntSupplier;

public class TestJava {
    /*@ spec_public */ int k = 3;
    static int s = 4;
    int[] a = { 1, 2 };

    //@ requires true;
    //@ ensures \result == k;
    //@ pure
    int g() { return k; }

    class Inner { int q = k; }

    IntSupplier read = new IntSupplier() { public int getAsInt() { return k; } };
    IntSupplier field = new IntSupplier() { int z = k; public int getAsInt() { return z; } };
    IntSupplier block = new IntSupplier() { int z; { z = k; } public int getAsInt() { return z; } };
    IntSupplier qualified = new IntSupplier() { public int getAsInt() { return TestJava.this.k; } };
    IntSupplier method = new IntSupplier() { public int getAsInt() { return g(); } };
    IntSupplier statics = new IntSupplier() { public int getAsInt() { return s; } };
    IntSupplier local = new IntSupplier() { public int getAsInt() { int q = k; return q; } };
    IntSupplier array = new IntSupplier() { public int getAsInt() { return a[1]; } };
    IntSupplier inner = new IntSupplier() { Inner i = new Inner(); public int getAsInt() { return i.q + k; } };
    IntSupplier lambda = () -> new IntSupplier() { public int getAsInt() { return k; } }.getAsInt();
    IntSupplier nested = new IntSupplier() {
        IntSupplier i = new IntSupplier() { public int getAsInt() { return k; } };
        public int getAsInt() { return i.getAsInt(); }
    };
    IntSupplier inBlock;
    { inBlock = new IntSupplier() { public int getAsInt() { return k; } }; }

    // The assertion is evaluated, not skipped
    IntSupplier wrong_assert = new IntSupplier() {
        public int getAsInt() {
            //@ assert k == 3;
            //@ assert k == 4;
            return k;
        }
    };

    IntSupplier write = new IntSupplier() { public int getAsInt() { k = 7; k++; return k; } };

    public static void main(String... args) {
        TestJava t = new TestJava();
        System.out.println("read " + t.read.getAsInt());
        System.out.println("field " + t.field.getAsInt());
        System.out.println("block " + t.block.getAsInt());
        System.out.println("qualified " + t.qualified.getAsInt());
        System.out.println("method " + t.method.getAsInt());
        System.out.println("statics " + t.statics.getAsInt());
        System.out.println("local " + t.local.getAsInt());
        System.out.println("array " + t.array.getAsInt());
        System.out.println("inner " + t.inner.getAsInt());
        System.out.println("lambda " + t.lambda.getAsInt());
        System.out.println("nested " + t.nested.getAsInt());
        System.out.println("inBlock " + t.inBlock.getAsInt());
        System.out.println("wrong_assert " + t.wrong_assert.getAsInt());
        System.out.println("write " + t.write.getAsInt() + " " + t.k);
        System.out.println("END");
    }
}
