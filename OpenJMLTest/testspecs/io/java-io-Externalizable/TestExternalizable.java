import java.io.*;

public class TestExternalizable {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws IOException, ClassNotFoundException {
        write(new Ext(), new ObjectOutputStream(new ByteArrayOutputStream()));
        wrong_write(new Ext(), new ObjectOutputStream(new ByteArrayOutputStream()));
        read(new Ext(), input());
        wrong_read(new Ext(), input());
        System.out.println("DONE");
    }

    static class Ext implements Externalizable {
        public int k;
        //@ public normal_behavior ensures true;
        //@ pure
        public Ext() { }
        public void writeExternal(ObjectOutput out) throws IOException { out.writeInt(k); }
        public void readExternal(ObjectInput in) throws IOException, ClassNotFoundException { k = in.readInt(); }
    }
    //@ skipesc
    static ObjectInput input() throws IOException {
        ByteArrayOutputStream b = new ByteArrayOutputStream();
        ObjectOutputStream o = new ObjectOutputStream(b);
        o.writeLong(1); o.writeLong(2);
        o.flush();
        return new ObjectInputStream(new ByteArrayInputStream(b.toByteArray()));
    }

    public static void write(Externalizable x, ObjectOutput o) throws IOException, ClassNotFoundException {
        x.writeExternal(o);
        //@ check o != null;
    }

    public static void read(Externalizable x, ObjectInput i) throws IOException, ClassNotFoundException {
        x.readExternal(i);
        //@ check i != null;
    }

    public static void wrong_write(Externalizable x, ObjectOutput o) throws IOException, ClassNotFoundException {
        x.writeExternal(o);
        //@ check o == null;
    }

    public static void wrong_read(Externalizable x, ObjectInput i) throws IOException, ClassNotFoundException {
        x.readExternal(i);
        //@ check i == null;
    }
}
