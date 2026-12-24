public class W2 {
    enum E { A, B }
    public static void main(String... args) {
        int k = 0;
        int j = switch (k) { case 0 -> 10; default -> 20; };
        System.out.println("a " + j);
        int m = args.length;
        int j3 = switch (m) { case 0: yield 10; default: yield 20; };
        System.out.println("c " + j3);
        switch (m) { case 0 -> System.out.println("d 10"); default -> System.out.println("d 20"); }
        int j4 = switch (m) { case 0, 1 -> 10; default -> 20; };
        System.out.println("e " + j4);
        char c = 'x';
        int j5 = switch (c) { case 'x' -> 1; default -> 2; };
        System.out.println("f " + j5);
        String s = "b";
        int j6 = switch (s) { case "a" -> 1; case "b" -> 2; default -> 3; };
        System.out.println("g " + j6);
        E e = E.B;
        int j7 = switch (e) { case A -> 1; case B -> 2; };
        System.out.println("h " + j7);
        Integer bx = 1;
        int j8 = switch (bx) { case 0 -> 10; case 1 -> 11; default -> 20; };
        System.out.println("i " + j8);
        int j9 = switch (m) { case 0 -> { for (int q = 0; q < 5; q++) { if (q == 2) yield q; } yield 7; } default -> 8; };
        System.out.println("j " + j9);
        int j10 = switch (m) { case 0 -> switch (k + 1) { case 1 -> 31; default -> 32; } + 100; default -> 40; };
        System.out.println("k " + j10);
        int j11 = switch (m) { case 0 -> { try { yield 50; } finally { System.out.println("finally"); } } default -> 60; };
        System.out.println("l " + j11);
    }
}
