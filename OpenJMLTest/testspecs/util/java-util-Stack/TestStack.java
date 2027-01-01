import java.util.*;

public class TestStack {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        empty();
        push("a");
        pushPop(sample(), "a");
        pop(sample());
        pushNull();
        popEmpty();
        peekEmpty();
        search();
        searchNone(sample(), "z");
        asVector(sample());
        System.out.println("DONE");
    }

    static Stack<String> sample() {
        Stack<String> s = new Stack<String>();
        s.push("a");
        s.push("b");
        return s;
    }

    public static void empty() {
        Stack<String> s = new Stack<String>();
        boolean b = s.empty();
        //@ check b && s.size() == 0;
    }

    public static void push(String a) {
        Stack<String> s = new Stack<String>();
        String b = s.push(a);
        String c = s.peek();
        boolean d = s.empty();
        //@ check b == a && c == a && !d && s.size() == 1;
    }

    public static void pushPop(Stack<String> s, String a) {
        int n = s.size();
        s.push(a);
        String c = s.pop();
        //@ check c == a && s.size() == n;
    }

    public static void pop(Stack<String> s) {
        //@ assume s.size() == 2;
        String a = s.peek();
        String b = s.pop();
        //@ check a == b && s.size() == 1;
    }

    public static void pushNull() {
        Stack<@org.jmlspecs.annotation.Nullable String> s = new Stack<@org.jmlspecs.annotation.Nullable String>();
        s.push(null);
        /*@ nullable */ String a = s.pop();
        //@ check a == null;
    }

    public static void popEmpty() {
        Stack<String> s = new Stack<String>();
        try {
            s.pop();
            //@ unreachable;
        } catch (EmptyStackException e) {
        }
    }

    public static void peekEmpty() {
        Stack<String> s = new Stack<String>();
        try {
            s.peek();
            //@ unreachable;
        } catch (EmptyStackException e) {
        }
    }

    public static void search() {
        Stack<String> s = new Stack<String>();
        s.push("a");
        int n = s.search("a");
        //@ check n == 1;
    }

    public static void searchNone(Stack<String> s, String a) {
        int n = s.search(a);
        //@ check n == -1 || 1 <= n && n <= s.size();
    }

    public static void asVector(Stack<String> s) {
        //@ assume s.size() == 2;
        String a = s.peek();
        String b = s.lastElement();
        //@ check a == b;
    }
}
