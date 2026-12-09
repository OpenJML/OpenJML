// RAC with non-pure equals (#8): isEqualTo is ESC-only; the RAC-visible equals cases are still checked
import java.util.*;

public class A {
    static class Point {
        final int x, y;
        int cache; //@ in privateState;
        Point(int x, int y) { this.x = x; this.y = y; }
        @Override
        public boolean equals(/*@ nullable */ Object o) {
            cache++;
            return o instanceof Point p && x == p.x && y == p.y;
        }
        @Override
        public int hashCode() { return 31 * x + y; }
    }

    // Breaks Object's RAC-visible self case (this == obj ensures \result)
    static class Never {
        @Override
        public boolean equals(/*@ nullable */ Object o) { return false; }
    }

    public static void main(String... args) {
        Point p = new Point(1, 2);
        Point q = new Point(1, 2);
        System.out.println("equals " + p.equals(q) + " " + p.equals(new Point(2, 1)) + " " + p.equals(null));
        System.out.println("Objects.equals " + Objects.equals(p, q));
        System.out.println("contains " + List.of(p).contains(q));
        System.out.println("Arrays.equals " + Arrays.equals(new Point[]{p}, new Point[]{q}));
        System.out.println("List.equals " + List.of(p).equals(List.of(q)) + " " + List.of(p).equals(List.of()));
        System.out.println("cache " + (p.cache > 0));
        Never n = new Never();
        System.out.println("never " + n.equals(n));
    }
}
