// Warnings for line annotations on lines that have nothing they could apply to (#1440): only the lines labeled 'warning'
import java.util.*;

public class Test {
    public int f;
    static int s;
    int[] a = new int[10];

    static void callee() { }

    static void effect(/*@ nullable */ Test o, Object x, int[] b, int i, Integer w, List<String> list, String str) throws Exception {
        int k = o.f; //@ allow NullPointerException;
        k = o.f; //@ allow IndexOutOfBoundsException; // no warning, though it is the wrong exception
        k = b[i]; //@ ignore;
        b[i] = 0; //@ ignore;
        k = 10 / i; //@ ignore ArithmeticException;
        k %= i; //@ ignore ArithmeticException;
        k = w; //@ ignore NullPointerException;
        k = w + 1; //@ ignore NullPointerException;
        k = (Integer)null; //@ forbid;
        Test t = (Test)x; //@ ignore ClassCastException;
        b = new int[i]; //@ ignore NegativeArraySizeException;
        callee(); //@ forbid;
        new Test(); //@ forbid;
        for (String e: list) { } //@ forbid;
        for (int e: b) { } //@ ignore NullPointerException;
        synchronized (x) { } //@ ignore NullPointerException;
        switch (str) { default: } //@ ignore NullPointerException;
        Runnable r = o::member; //@ ignore NullPointerException;
        Runnable q = () -> callee(); //@ forbid;
        try (AutoCloseable c = null) { } //@ allow;
        list
            .get(i); //@ allow IndexOutOfBoundsException;
    }
    void member() { }

    static void rethrow(RuntimeException e) {
        throw e; //@ ignore NullPointerException;
    }

    static void nextLine(/*@ nullable */ Test o) {
        //@ allow NullPointerException; // warning: applies to this line only
        int k = o.f;
    }
    static void firstLine(List<String> list, int i) {
        list //@ allow IndexOutOfBoundsException; // warning: the call is on the next line
            .get(i);
    }
    void noEffect(int i) {
        int k = 0; //@ forbid NullPointerException; // warning
        k = i + 1; //@ ignore; // warning
        k = s; //@ ignore; // warning
        k = Test.s; //@ ignore; // warning
        k = this.f; //@ ignore; // warning
        k = f; //@ ignore; // warning
        double d = 1.0; //@ allow; // warning
        d = (double)k; //@ allow; // warning
        Object x = (Object)this; //@ allow; // warning
        if (i > 0) k++; //@ allow; forbid NullPointerException; // two warnings
        class Local {
            int g = 0; //@ allow; // warning
        }
    }
    static void throwing(int i) {
        if (i > 0) throw new RuntimeException(); //@ forbid RuntimeException; // warning
        throw new RuntimeException("" + 10/i); //@ ignore ArithmeticException;
    }
}
interface I {
    int c = 1; //@ allow; // warning
}
enum E {
    A; //@ allow; // creates an object
    static int c = 1; //@ allow; // warning
}
record R(int i) {
    static int c = 1; //@ allow; // warning
}
