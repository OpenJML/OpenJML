import java.lang.*;
import java.util.*;

public class TestCharacterUnicodeNames {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        byName();
        nullBlock(null);
        nullScript(null);
        System.out.println("DONE");
    }

    public static void byName() {
        try {
            Character.UnicodeBlock b = Character.UnicodeBlock.forName("Basic Latin");
            Character.UnicodeScript s = Character.UnicodeScript.forName("Latin");
            //@ check b != null && s != null;
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullBlock(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            Character.UnicodeBlock.forName(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }

    public static void nullScript(/*@ nullable */ String z) {
        //@ assume z == null;
        try {
            Character.UnicodeScript.forName(z);
            //@ unreachable;
        } catch (NullPointerException e) {
        } catch (IllegalArgumentException e) {
        }
    }
}
