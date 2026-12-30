import java.nio.channels.*;
import java.io.*;

public class TestChannels {

    @org.jmlspecs.annotation.SkipEsc
    public static void main(String... args) throws java.io.IOException {
        convert();
        wrong_convert_1();
        wrong_convert_2();
        wrong_convert_3();
        wrong_convert_4();
        wrong_convert_5();
        streams(AsynchronousSocketChannel.open());
        wrong_streams_1(AsynchronousSocketChannel.open());
        wrong_streams_2(AsynchronousSocketChannel.open());
        readers(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.charset.StandardCharsets.UTF_8);
        wrong_readers_1(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.charset.StandardCharsets.UTF_8);
        wrong_readers_2(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.charset.StandardCharsets.UTF_8);
        wrong_readers_3(Channels.newChannel(new java.io.ByteArrayInputStream(new byte[4])), java.nio.charset.StandardCharsets.UTF_8);
        writers(Channels.newChannel(new java.io.ByteArrayOutputStream()), java.nio.charset.StandardCharsets.UTF_8);
        wrong_writers_1(Channels.newChannel(new java.io.ByteArrayOutputStream()), java.nio.charset.StandardCharsets.UTF_8);
        wrong_writers_2(Channels.newChannel(new java.io.ByteArrayOutputStream()), java.nio.charset.StandardCharsets.UTF_8);
        System.out.println("DONE");
    }

    public static void convert() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        //@ check c.isOpen();
        InputStream i = Channels.newInputStream(c);
        //-RAC@ check i.isOpen;
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        //@ check w.isOpen();
        OutputStream o = Channels.newOutputStream(w);
        //-RAC@ check o.isOpen;
        Writer x = Channels.newWriter(w, java.nio.charset.StandardCharsets.UTF_8);
        //-RAC@ check x.isOpen;
    }

    public static void wrong_convert_1() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        //@ check !c.isOpen();
    }

    public static void wrong_convert_2() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        //-RAC@ check !i.isOpen;
    }

    public static void wrong_convert_3() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        //@ check !w.isOpen();
    }

    public static void wrong_convert_4() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        OutputStream o = Channels.newOutputStream(w);
        //-RAC@ check !o.isOpen;
    }

    public static void wrong_convert_5() throws java.io.IOException {
        ReadableByteChannel c = Channels.newChannel(new ByteArrayInputStream(new byte[4]));
        InputStream i = Channels.newInputStream(c);
        WritableByteChannel w = Channels.newChannel(new ByteArrayOutputStream());
        OutputStream o = Channels.newOutputStream(w);
        Writer x = Channels.newWriter(w, java.nio.charset.StandardCharsets.UTF_8);
        //-RAC@ check !x.isOpen;
    }

    public static void streams(AsynchronousByteChannel c) throws java.io.IOException {
        java.io.InputStream i = Channels.newInputStream(c);
        //-RAC@ check i.isOpen;
        java.io.OutputStream o = Channels.newOutputStream(c);
        //-RAC@ check o.isOpen;
    }

    public static void readers(ReadableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Reader r = Channels.newReader(c, "UTF-8");
        //-RAC@ check r.isOpen;
        r = Channels.newReader(c, s);
        //-RAC@ check r.isOpen;
        r = Channels.newReader(c, s.newDecoder(), -1);
        //-RAC@ check r.isOpen;
    }

    public static void writers(WritableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Writer w = Channels.newWriter(c, "UTF-8");
        //-RAC@ check w.isOpen;
        w = Channels.newWriter(c, s.newEncoder(), -1);
        //-RAC@ check w.isOpen;
    }

    public static void wrong_streams_1(AsynchronousByteChannel c) throws java.io.IOException {
        java.io.InputStream i = Channels.newInputStream(c);
        //-RAC@ check !i.isOpen;
    }

    public static void wrong_streams_2(AsynchronousByteChannel c) throws java.io.IOException {
        java.io.InputStream i = Channels.newInputStream(c);
        java.io.OutputStream o = Channels.newOutputStream(c);
        //-RAC@ check !o.isOpen;
    }

    public static void wrong_readers_1(ReadableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Reader r = Channels.newReader(c, "UTF-8");
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_readers_2(ReadableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Reader r = Channels.newReader(c, "UTF-8");
        r = Channels.newReader(c, s);
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_readers_3(ReadableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Reader r = Channels.newReader(c, "UTF-8");
        r = Channels.newReader(c, s);
        r = Channels.newReader(c, s.newDecoder(), -1);
        //-RAC@ check !r.isOpen;
    }

    public static void wrong_writers_1(WritableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Writer w = Channels.newWriter(c, "UTF-8");
        //-RAC@ check !w.isOpen;
    }

    public static void wrong_writers_2(WritableByteChannel c, java.nio.charset.Charset s) throws java.io.IOException {
        java.io.Writer w = Channels.newWriter(c, "UTF-8");
        w = Channels.newWriter(c, s.newEncoder(), -1);
        //-RAC@ check !w.isOpen;
    }
}
