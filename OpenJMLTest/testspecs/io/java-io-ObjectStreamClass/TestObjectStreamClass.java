import java.io.*;

public class TestObjectStreamClass {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) {
        fields(ObjectStreamClass.lookupAny(String.class));
        wrong_fields_1(ObjectStreamClass.lookupAny(String.class));
        wrong_fields_2(ObjectStreamClass.lookupAny(String.class));
        wrong_fields_3(ObjectStreamClass.lookupAny(String.class));
        query(ObjectStreamClass.lookupAny(String.class));
        wrong_query_1(ObjectStreamClass.lookupAny(String.class));
        wrong_query_2(ObjectStreamClass.lookupAny(String.class));
        wrong_query_3(ObjectStreamClass.lookupAny(String.class));
        System.out.println("DONE");
    }

    public static void fields(ObjectStreamClass c) {
        String n = c.getName(), k = c.getName();
        //@ check n == k;
        ObjectStreamField[] a = c.getFields(), b = c.getFields();
        //@ check a != b;
        //@ check \nonnullelements(a);
    }

    public static void wrong_fields_1(ObjectStreamClass c) {
        String n = c.getName(), k = c.getName();
        //@ check n != k;
    }

    public static void wrong_fields_2(ObjectStreamClass c) {
        String n = c.getName(), k = c.getName();
        ObjectStreamField[] a = c.getFields(), b = c.getFields();
        //@ check a == b;
    }

    public static void wrong_fields_3(ObjectStreamClass c) {
        String n = c.getName(), k = c.getName();
        ObjectStreamField[] a = c.getFields(), b = c.getFields();
        //@ check !(\nonnullelements(a));
    }

    public static void query(ObjectStreamClass c) {
        long n = c.getSerialVersionUID();
        //@ check n == c.getSerialVersionUID();
        /*@ nullable */ Class<?> k = c.forClass();
        //@ check k == c.forClass();
        /*@ nullable */ ObjectStreamField f = c.getField("nosuchfield");
        /*@ nullable */ ObjectStreamClass d = ObjectStreamClass.lookup(Object.class);
        String s = c.toString();
        //@ check s != null;
    }

    public static void wrong_query_1(ObjectStreamClass c) {
        long n = c.getSerialVersionUID();
        //@ check n != c.getSerialVersionUID();
    }

    public static void wrong_query_2(ObjectStreamClass c) {
        long n = c.getSerialVersionUID();
        /*@ nullable */ Class<?> k = c.forClass();
        //@ check k != c.forClass();
    }

    public static void wrong_query_3(ObjectStreamClass c) {
        long n = c.getSerialVersionUID();
        /*@ nullable */ Class<?> k = c.forClass();
        /*@ nullable */ ObjectStreamField f = c.getField("nosuchfield");
        /*@ nullable */ ObjectStreamClass d = ObjectStreamClass.lookup(Object.class);
        String s = c.toString();
        //@ check s == null;
    }
}
