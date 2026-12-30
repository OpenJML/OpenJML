// #1379: RAC checks each element that a for-each loop reads into a non-null variable, if the element type is nullable
import org.jmlspecs.annotation.*;
import java.util.*;

public class Test {
    public static void main(String... args) {
        @Nullable String[] arr = new @Nullable String[2];
        arr[0] = "a";
        List<@Nullable String> list = new ArrayList<>();
        list.add("a");
        list.add(null);

        System.out.println("array, null element not read");
        for (String s : arr) { break; }
        System.out.println("array");
        for (String s : arr) { System.out.println(s); } // null
        System.out.println("array, nullable variable");
        for (@Nullable String s : arr) { System.out.println(s); }

        System.out.println("list, null element not read");
        for (String s : list) { break; }
        System.out.println("list");
        for (String s : list) { System.out.println(s); } // null
        System.out.println("list, nullable variable");
        for (@Nullable String s : list) { System.out.println(s); }
        System.out.println("END");
    }
}
