import java.io.*;

public class TestObjectOutputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException {
        construct();
        wrong_construct_1();
        wrong_construct_2();
        write(new ObjectOutputStream(new ByteArrayOutputStream()));
        badVersion(new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_badVersion(new ObjectOutputStream(new ByteArrayOutputStream()));
        objects(new ObjectOutputStream(new ByteArrayOutputStream()), new Fields(), new Simple());
        wrong_objects(new ObjectOutputStream(new ByteArrayOutputStream()), new Fields(), new Simple());
        override();
        wrong_override();
        callProtected(new MyOutput(new ByteArrayOutputStream()), ObjectStreamClass.lookupAny(String.class));
        wrong_callProtected(new MyOutput(new ByteArrayOutputStream()), ObjectStreamClass.lookupAny(String.class));
        ownFields();
        wrong_ownFields();
        primitives(new ObjectOutputStream(new ByteArrayOutputStream()));
        System.out.println("DONE");
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws IOException {
        oldWrite(null, null);
    }

    // Writes its fields one by one
    static class Fields implements Serializable {
        boolean z;
        byte b;
        char c;
        short s;
        int i;
        long l;
        float f;
        double d;
        /*@ nullable */ Object o;

        public Fields() { }

        private void writeObject(ObjectOutputStream s) throws IOException {
            ObjectOutputStream.PutField p = s.putFields();
            p.put("z", true);
            p.put("b", (byte)1);
            p.put("c", 'x');
            p.put("s", (short)2);
            p.put("i", 3);
            p.put("l", 4L);
            p.put("f", 1.5f);
            p.put("d", 2.5);
            p.put("o", "ab");
            s.writeFields();
        }
    }

    static class Simple implements Serializable {
        int i;

        public Simple() { }

        private void writeObject(ObjectOutputStream s) throws IOException { s.defaultWriteObject(); }
    }

    static class MyFields extends ObjectOutputStream.PutField {
        public MyFields() { }
        public void put(String name, boolean val) { }
        public void put(String name, byte val) { }
        public void put(String name, char val) { }
        public void put(String name, short val) { }
        public void put(String name, int val) { }
        public void put(String name, long val) { }
        public void put(String name, float val) { }
        public void put(String name, double val) { }
        public void put(String name, /*@ nullable */ Object val) { }
        public void write(ObjectOutput out) { }
    }

    // Gives access to the protected methods
    static class MyOutput extends ObjectOutputStream {
        public MyOutput() throws IOException { }

        public MyOutput(OutputStream o) throws IOException { super(o); }

        public void callAll(Object obj, ObjectStreamClass c) throws IOException {
            boolean b = enableReplaceObject(true);
            writeStreamHeader();
            annotateClass(String.class);
            annotateProxyClass(String.class);
            /*@ nullable */ Object r = replaceObject(obj);
            writeClassDescriptor(c);
            drain();
        }

        protected void writeObjectOverride(/*@ nullable */ Object obj) throws IOException { super.writeObjectOverride(obj); }
    }

    public static void construct() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        //-RAC@ check o.isOpen;
        o.close();
        //-RAC@ check !o.isOpen;
    }

    public static void write(ObjectOutputStream o) throws IOException {
        //-RAC@ assume o.isOpen;
        o.writeInt(5);
        o.writeUTF("a");
        o.writeBoolean(true);
        o.reset();
        o.writeObject("abc");
    }

    public static void badVersion(ObjectOutputStream o) throws IOException {
        boolean thrown = false;
        try { o.useProtocolVersion(3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check thrown;
    }

    public static void wrong_construct_1() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        //-RAC@ check !o.isOpen;
    }

    public static void wrong_construct_2() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.close();
        //-RAC@ check o.isOpen;
    }

    public static void wrong_badVersion(ObjectOutputStream o) throws IOException {
        boolean thrown = false;
        try { o.useProtocolVersion(3); } catch (IllegalArgumentException e) { thrown = true; }
        //@ check !thrown;
    }

    public static void objects(ObjectOutputStream o, Serializable f, Serializable s) throws IOException {
        o.writeObject(f);
        o.writeObject(s);
        o.writeUnshared(f);
        //@ check f != null;
    }

    public static void override() throws IOException {
        MyOutput o = new MyOutput();
        //@ check o != null;
        o.writeObject("abc");
    }

    public static void callProtected(MyOutput o, ObjectStreamClass c) throws IOException {
        o.callAll("abc", c);
        //@ check c != null;
    }

    public static void ownFields() throws IOException {
        ObjectOutputStream.PutField f = new MyFields();
        f.put("a", 1);
        //@ check f != null;
    }

    public static void wrong_objects(ObjectOutputStream o, Serializable f, Serializable s) throws IOException {
        o.writeObject(f);
        o.writeObject(s);
        o.writeUnshared(f);
        //@ check f == null;
    }

    public static void wrong_override() throws IOException {
        MyOutput o = new MyOutput();
        //@ check o == null;
        o.writeObject("abc");
    }

    public static void wrong_callProtected(MyOutput o, ObjectStreamClass c) throws IOException {
        o.callAll("abc", c);
        //@ check c == null;
    }

    public static void wrong_ownFields() throws IOException {
        ObjectOutputStream.PutField f = new MyFields();
        f.put("a", 1);
        //@ check f == null;
    }

    public static void oldWrite(ObjectOutputStream.PutField f, ObjectOutput o) throws IOException {
        f.write(o);
    }

    public static void primitives(ObjectOutputStream o) throws IOException {
        byte[] b = { 1, 2, 3 };
        o.write(1);
        o.write(b);
        o.write(b, 1, 2);
        o.writeByte(1);
        o.writeShort(2);
        o.writeChar('c');
        o.writeLong(3L);
        o.writeFloat(1.0f);
        o.writeDouble(2.0);
        o.writeBytes("ab");
        o.writeChars("cd");
        o.flush();
        //@ check b[0] == 1 & b[2] == 3;
    }
}
