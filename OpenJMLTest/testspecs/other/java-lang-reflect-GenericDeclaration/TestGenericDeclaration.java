import java.lang.reflect.*;
import java.util.*;

public class TestGenericDeclaration {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        parameters(List.class);
        System.out.println("DONE");
    }

    public static void parameters(GenericDeclaration g) {
        TypeVariable<?>[] a = g.getTypeParameters();
        //@ check a.length > 0 ==> a[0] != null;
    }
}
