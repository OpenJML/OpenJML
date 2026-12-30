// #1379: RAC, like ESC (#1372), checks that an array converted to a type with non-null elements has no null element
import org.jmlspecs.annotation.*;

public class Test {
    static int count = 0;

    static @Nullable String[] make(@Nullable String s) {
        count++;
        return new @Nullable String[]{"a", s};
    }

    static void take(String[] a) { }

    static String[] give(@Nullable String[] a) {
        return a; // NullElement for {"a", null}
    }

    static String[] field = new String[1]; // NullElement
    static String[] field2 = {"a", null}; // NullElement
    String[] field3 = new String[1]; // NullElement
    static String[] fieldOK = {"a", "b"};
    @Nullable String[] fieldNullable = new String[1];

    static { // initializer block
        for (String s : fieldOK) { }
        String[] a = new String[1]; // NullElement
    }

    public static void main(String... args) {
        System.out.println("instance field");
        new Test();
        System.out.println("no reports");
        System.out.println(fieldOK[1] + field.length + field2.length);
        String[] a = make("b");
        a = make("b");
        take(make("b"));
        a = give(make("b"));
        a = new String[0];
        a = new String[]{"a", "b"};
        String[][] aa = new String[2][0];
        @Nullable String[] n = new String[2];
        n = make(null);
        int[] p = new int[2];

        System.out.println("initialization");
        String[] b = make(null); // NullElement
        System.out.println("assignment");
        a = make(null); // NullElement
        System.out.println("argument");
        take(make(null)); // NullElement
        System.out.println("result");
        give(make(null));
        System.out.println("new array");
        a = new String[2]; // NullElement
        System.out.println("array initializer");
        @Nullable String x = make(null)[1];
        a = new String[]{"a", x}; // NullElement
        System.out.println("two dimensions");
        aa = new String[2][1]; // NullElement
        System.out.println("two dimensions, partial");
        aa = new String[2][]; // NullElement
        System.out.println("rows of an initializer");
        aa = new String[][]{make("b"), make(null)}; // NullElement
        System.out.println("END " + count); // each argument is evaluated once
    }
}
