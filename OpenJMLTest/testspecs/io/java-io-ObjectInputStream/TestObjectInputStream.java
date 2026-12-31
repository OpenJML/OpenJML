import java.io.*;

public class TestObjectInputStream {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException, ClassNotFoundException {
        read(stream("abc"));
        wrong_read(stream("abc"));
        filter(stream("abc"));
        wrong_filter(stream("abc"));
        fieldByField(stream(new Fields()));
        wrong_fieldByField(stream(new Fields()));
        defaultFields(stream(new Simple()));
        wrong_defaultFields(stream(new Simple()));
        unshared(stream("abc"));
        wrong_unshared(stream("abc"));
        override();
        wrong_override();
        callProtected(ObjectStreamClass.lookupAny(String.class));
        wrong_callProtected(ObjectStreamClass.lookupAny(String.class));
        ownFields(5);
        wrong_ownFields(5);
        primitives();
        System.out.println("DONE");
    }

    // Not in main, whose RAC version would be too large
    @org.jmlspecs.annotation.SkipEsc
    public static void primitives() throws IOException, ClassNotFoundException {
        integers(zeros());
        others(zeros());
        arrays(zeros());
    }

    // A stream with 80 bytes of primitive data
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ObjectInputStream zeros() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.write(new byte[80]);
        o.close();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    // Reads its fields one by one
    static class Fields implements Serializable, ObjectInputValidation {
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

        public void validateObject() { }

        private void readObject(ObjectInputStream in) throws IOException, ClassNotFoundException {
            ObjectInputStream.GetField g = in.readFields();
            ObjectStreamClass k = g.getObjectStreamClass();
            boolean e = g.defaulted("z");
            z = g.get("z", false);
            b = g.get("b", (byte)0);
            c = g.get("c", 'a');
            s = g.get("s", (short)0);
            i = g.get("i", 0);
            l = g.get("l", 0L);
            f = g.get("f", 0.0f);
            d = g.get("d", 0.0);
            o = g.get("o", (/*@ nullable */ Object)null);
            in.registerValidation(this, 0);
        }
    }

    static class Simple implements Serializable {
        int i;

        public Simple() { }

        private void readObject(ObjectInputStream in) throws IOException, ClassNotFoundException { in.defaultReadObject(); }
    }

    static class MyFields extends ObjectInputStream.GetField {
        public MyFields() { }
        @org.jmlspecs.annotation.SkipEsc
        public ObjectStreamClass getObjectStreamClass() { return ObjectStreamClass.lookupAny(String.class); }
        public boolean defaulted(String name) { return true; }
        public boolean get(String name, boolean val) { return val; }
        public byte get(String name, byte val) { return val; }
        public char get(String name, char val) { return val; }
        public short get(String name, short val) { return val; }
        public int get(String name, int val) { return val; }
        public long get(String name, long val) { return val; }
        public float get(String name, float val) { return val; }
        public double get(String name, double val) { return val; }
        public /*@ nullable */ Object get(String name, /*@ nullable */ Object val) { return val; }
    }

    // Gives access to the protected methods
    static class MyInput extends ObjectInputStream {
        public MyInput() throws IOException { }

        public MyInput(InputStream i) throws IOException { super(i); }

        public void callAll(ObjectStreamClass c) throws IOException, ClassNotFoundException {
            boolean b = enableResolveObject(true);
            Class<?> k = resolveClass(c), p = resolveProxyClass(new String[]{ "java.lang.Runnable" });
            /*@ nullable */ Object r = resolveObject("abc");
        }

        public void header() throws IOException { readStreamHeader(); }

        public ObjectStreamClass descriptor() throws IOException, ClassNotFoundException { return readClassDescriptor(); }

        protected /*@ nullable */ Object readObjectOverride() throws IOException, ClassNotFoundException { return super.readObjectOverride(); }
    }

    // Not called: these need arguments that RAC cannot be given here
    @org.jmlspecs.annotation.SkipEsc
    public static void escOnly() throws IOException, ClassNotFoundException {
        oldReadLine(null);
        readDescriptor(null);
        wrong_readDescriptor(null);
    }

    // A stream with the object obj, followed by a byte
    @org.jmlspecs.annotation.SkipEsc @org.jmlspecs.annotation.SkipRac
    static ObjectInputStream stream(Object obj) throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeObject(obj);
        o.writeByte(7);
        o.flush();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    public static void read(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = i.readObject();
        int b = i.readUnsignedByte();
        //@ check 0 <= b <= 255;
    }

    public static void filter(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ ObjectInputFilter f = i.getObjectInputFilter();
        i.setObjectInputFilter(null);
        f = i.getObjectInputFilter();
        //@ check f == null;
    }

    public static void wrong_read(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = i.readObject();
        int b = i.readUnsignedByte();
        //@ check !(0 <= b <= 255);
    }

    public static void wrong_filter(ObjectInputStream i) throws IOException, ClassNotFoundException {
        /*@ nullable */ ObjectInputFilter f = i.getObjectInputFilter();
        i.setObjectInputFilter(null);
        f = i.getObjectInputFilter();
        //@ check f != null;
    }

    public static void fieldByField(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readObject();
        //@ check s != null;
    }

    public static void defaultFields(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readObject();
        //@ check s != null;
    }

    public static void unshared(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readUnshared();
        //@ check s != null;
    }

    public static void override() throws IOException, ClassNotFoundException {
        MyInput i = new MyInput();
        //@ check i != null;
        /*@ nullable */ Object o = i.readObject();
    }

    public static void callProtected(ObjectStreamClass c) throws IOException, ClassNotFoundException {
        MyInput i = new MyInput();
        i.callAll(c);
        //@ check i != null;
    }

    public static void readDescriptor(MyInput i) throws IOException, ClassNotFoundException {
        i.header();
        ObjectStreamClass c = i.descriptor();
        //@ check c != null;
    }

    public static void ownFields(int k) throws IOException, ClassNotFoundException {
        ObjectInputStream.GetField f = new MyFields();
        int n = f.get("a", k);
        boolean b = f.defaulted("a");
        ObjectStreamClass c = f.getObjectStreamClass();
        //@ check c != null;
    }

    public static void wrong_fieldByField(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readObject();
        //@ check s == null;
    }

    public static void wrong_defaultFields(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readObject();
        //@ check s == null;
    }

    public static void wrong_unshared(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ Object o = s.readUnshared();
        //@ check s == null;
    }

    public static void wrong_override() throws IOException, ClassNotFoundException {
        MyInput i = new MyInput();
        //@ check i == null;
        /*@ nullable */ Object o = i.readObject();
    }

    public static void wrong_callProtected(ObjectStreamClass c) throws IOException, ClassNotFoundException {
        MyInput i = new MyInput();
        i.callAll(c);
        //@ check i == null;
    }

    public static void wrong_readDescriptor(MyInput i) throws IOException, ClassNotFoundException {
        i.header();
        ObjectStreamClass c = i.descriptor();
        //@ check c == null;
    }

    public static void wrong_ownFields(int k) throws IOException, ClassNotFoundException {
        ObjectInputStream.GetField f = new MyFields();
        int n = f.get("a", k);
        boolean b = f.defaulted("a");
        ObjectStreamClass c = f.getObjectStreamClass();
        //@ check c == null;
    }

    public static void oldReadLine(ObjectInputStream s) throws IOException, ClassNotFoundException {
        /*@ nullable */ String t = s.readLine();
    }

    public static void integers(ObjectInputStream i) throws IOException, ClassNotFoundException {
        byte b = i.readByte();
        char c = i.readChar();
        short s = i.readShort();
        int u = i.readUnsignedShort();
        int n = i.readInt();
        long l = i.readLong();
        //@ check 0 <= u <= 65535;
    }

    public static void others(ObjectInputStream i) throws IOException, ClassNotFoundException {
        boolean z = i.readBoolean();
        float f = i.readFloat();
        double d = i.readDouble();
        String s = i.readUTF();
        int k = i.skipBytes(3);
        //@ check s != null & k <= 3;
    }

    public static void arrays(ObjectInputStream i) throws IOException, ClassNotFoundException {
        byte[] b = new byte[4];
        int a = i.available();
        int c = i.read();
        int n = i.read(b, 1, 2);
        i.readFully(b);
        i.readFully(b, 0, 3);
        i.close();
        //@ check a >= 0 & -1 <= c <= 255 & -1 <= n <= 2;
    }
}
