// Object's methods called on a receiver whose static type is an interface that does not declare them, under RAC (#1378)
public class TestJava {
    public interface I { }

    public static class A implements I {
        public int k;
        public A(int k) { this.k = k; }
        //@ also public normal_behavior
        //@   ensures \result == k + 1; // ERROR
        public int hashCode() { return k; }
        public boolean equals(/*@ nullable */ Object o) { return o instanceof A a && a.k == k; }
        public String toString() { return "A" + k; }
    }

    public static void main(String... args) {
        I a = new A(1), b = new A(1), c = new A(2);
        System.out.println(a.equals(b) + " " + a.equals(c) + " " + a.equals(null));
        System.out.println(a.toString() + " " + (a.getClass() == b.getClass()));
        System.out.println(a.hashCode());
        //@ check a.getClass() == b.getClass();
        //@ check a.getClass() != b.getClass(); // ERROR
        System.out.println("END");
    }
}
