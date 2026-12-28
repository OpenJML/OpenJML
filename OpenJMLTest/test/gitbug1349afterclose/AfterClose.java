import java.io.*;

// What the streams of java.io do after close(). Each wrong_ method makes one false statement.
public class AfterClose {
    // ByteArrayInputStream: close() has no effect

    //@ requires d.length == 4;
    static void bytesIn(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.read();
        //@ assert -1 <= k <= 255;
        //@ assert s.pos == 1;
        int n = s.available();
        //@ assert n == 3;
        long j = s.skip(1);
        //@ assert j == 1;
        s.reset();
        n = s.available();
        //@ assert n == 4;
        //@ assert !s.isOpen;
    }

    //@ requires d.length == 4;
    static void bytesInArrays(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.read(new byte[3], 0, 3);
        //@ assert k == 3;
        byte[] r = s.readAllBytes();
        //@ assert r.length == 1;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInRead(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.read();
        //@ assert k == -1;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInRange(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.read(new byte[3], 0, 3);
        //@ assert k == -1;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInArray(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.read(new byte[3]);
        //@ assert k == -1;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInSkip(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        long k = s.skip(2);
        //@ assert k == 0;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInAvailable(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        int k = s.available();
        //@ assert k == 0;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInReadAll(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        byte[] r = s.readAllBytes();
        //@ assert r.length == 0;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInMark(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        s.mark(1);
        //@ assert false;
    }

    //@ requires d.length == 4;
    static void wrong_bytesInReset(byte[] d) throws IOException {
        ByteArrayInputStream s = new ByteArrayInputStream(d);
        s.close();
        s.reset();
        //@ assert false;
    }

    // FileInputStream: reads throw

    static void fileIn_read(FileInputStream s) throws IOException {
        s.close();
        try {
            s.read();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_readArray(FileInputStream s) throws IOException {
        s.close();
        try {
            s.read(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_readRange(FileInputStream s) throws IOException {
        s.close();
        try {
            s.read(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_readAll(FileInputStream s) throws IOException {
        s.close();
        try {
            s.readAllBytes();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_readN(FileInputStream s) throws IOException {
        s.close();
        try {
            s.readNBytes(2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_skip(FileInputStream s) throws IOException {
        s.close();
        try {
            s.skip(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileIn_available(FileInputStream s) throws IOException {
        s.close();
        try {
            s.available();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileInNoBytes(FileInputStream s) throws IOException {
        s.close();
        s.close();
        int k = s.read(new byte[0]);
        //@ assert k <= 0;
    }

    static void wrong_fileInRead(FileInputStream s) throws IOException {
        s.close();
        try { s.read(); } catch (IOException e) {
            //@ assert false;
        }
    }

    static void wrong_fileInNoBytes(FileInputStream s) throws IOException {
        s.close();
        s.read(new byte[0]);
        //@ assert false;
    }

    static void wrong_fileInMark(FileInputStream s) throws IOException {
        s.close();
        s.mark(1);
        //@ assert false;
    }

    // InputStream.nullInputStream(): reads throw

    static void nullIn_read() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.read();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_readArray() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.read(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_readRange() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.read(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_readAll() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.readAllBytes();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_readN() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.readNBytes(2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_skip() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.skip(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullIn_available() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try {
            s.available();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void wrong_nullIn() throws IOException {
        InputStream s = InputStream.nullInputStream();
        s.close();
        try { s.read(); } catch (IOException e) {
            //@ assert false;
        }
    }

    // BufferedInputStream: reads throw, whatever the underlying stream does; close() closes the underlying stream

    static void bufferedIn_read(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.read();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_readArray(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.read(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_readRange(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.read(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_readAll(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.readAllBytes();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_readN(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.readNBytes(2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_skip(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.skip(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_available(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.available();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedIn_reset(BufferedInputStream s) throws IOException {
        s.close();
        try {
            s.reset();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void bufferedInUnder(InputStream u) throws IOException {
        BufferedInputStream s = new BufferedInputStream(u);
        s.close();
        //@ assert !u.isOpen;
    }

    static void bufferedInUnderFile(FileInputStream u) throws IOException {
        BufferedInputStream s = new BufferedInputStream(u);
        s.close();
        try {
            u.read();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    //@ requires u.isOpen;
    static void wrong_bufferedInUnder(InputStream u) throws IOException {
        BufferedInputStream s = new BufferedInputStream(u);
        s.close();
        //@ assert u.isOpen;
    }

    static void wrong_bufferedInUnderClosed(FileInputStream u) throws IOException {
        BufferedInputStream s = new BufferedInputStream(u);
        u.close();
        try { s.read(); } catch (IOException e) {
            //@ assert false;
        }
    }

    static void wrong_bufferedInRead(BufferedInputStream s) throws IOException {
        s.close();
        try { s.read(); } catch (IOException e) {
            //@ assert false;
        }
    }

    // FilterInputStream: does what the underlying stream does

    static class Filter extends FilterInputStream {
        //-RAC@ public normal_behavior
        //-RAC@   requires in.isOpen;
        //-RAC@   ensures isOpen & this.in == in & throwsIfClosed == in.throwsIfClosed;
        //@ pure
        public Filter(InputStream in) { super(in); }
    }

    //@ requires u.isOpen;
    static void filterInFile(FileInputStream u) throws IOException {
        Filter s = new Filter(u);
        s.close();
        //@ assert !u.isOpen;
        try {
            s.read();
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    //@ requires u.isOpen;
    static void wrong_filterInBytes(ByteArrayInputStream u) throws IOException {
        Filter s = new Filter(u);
        s.close();
        s.read();
        //@ assert false;
    }

    // An InputStream of any class: may throw

    static void wrong_anyInNormal(InputStream s) throws IOException {
        s.close();
        s.read();
        //@ assert false;
    }

    static void wrong_anyInThrows(InputStream s) throws IOException {
        s.close();
        try { s.read(); } catch (IOException e) {
            //@ assert false;
        }
    }

    // ByteArrayOutputStream: close() has no effect

    static void bytesOut() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        try {
            s.write(1);
            s.write(new byte[3], 0, 3);
            s.close();
        } catch (IOException e) {
            //@ assert false; // never throws
        }
        //@ assert !s.isOpen;
    }

    static void wrong_bytesOut_write() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.write(1);
        //@ assert false;
    }

    static void wrong_bytesOut_writeArray() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.write(new byte[3]);
        //@ assert false;
    }

    static void wrong_bytesOut_writeRange() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.write(new byte[3], 0, 2);
        //@ assert false;
    }

    static void wrong_bytesOut_flush() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.flush();
        //@ assert false;
    }

    static void wrong_bytesOut_reset() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.reset();
        //@ assert false;
    }

    static void wrong_bytesOut_bytes() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.toByteArray();
        //@ assert false;
    }

    static void wrong_bytesOut_size() throws IOException {
        ByteArrayOutputStream s = new ByteArrayOutputStream();
        s.close();
        s.size();
        //@ assert false;
    }

    // FileOutputStream: writes throw

    static void fileOut_write(FileOutputStream s) throws IOException {
        s.close();
        try {
            s.write(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileOut_writeArray(FileOutputStream s) throws IOException {
        s.close();
        try {
            s.write(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void fileOut_writeRange(FileOutputStream s) throws IOException {
        s.close();
        try {
            s.write(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void wrong_fileOutWrite(FileOutputStream s) throws IOException {
        s.close();
        try { s.write(1); } catch (IOException e) {
            //@ assert false;
        }
    }

    static void wrong_fileOutFlush(FileOutputStream s) throws IOException {
        s.close();
        s.flush();
        //@ assert false;
    }

    static void wrong_fileOutClose(FileOutputStream s) throws IOException {
        s.close();
        s.close();
        //@ assert false;
    }

    // OutputStream.nullOutputStream(): writes throw

    static void nullOut_write() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        try {
            s.write(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullOut_writeArray() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        try {
            s.write(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void nullOut_writeRange() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        try {
            s.write(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void wrong_nullOut() throws IOException {
        OutputStream s = OutputStream.nullOutputStream();
        s.close();
        try { s.write(1); } catch (IOException e) {
            //@ assert false;
        }
    }

    // FilterOutputStream: does what the underlying stream does; close() closes the underlying stream

    static void filterOut_write(FileOutputStream u) throws IOException {
        FilterOutputStream s = new FilterOutputStream(u);
        s.close();
        //@ assert !u.isOpen;
        try {
            s.write(1);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void filterOut_writeArray(FileOutputStream u) throws IOException {
        FilterOutputStream s = new FilterOutputStream(u);
        s.close();
        //@ assert !u.isOpen;
        try {
            s.write(new byte[3]);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    static void filterOut_writeRange(FileOutputStream u) throws IOException {
        FilterOutputStream s = new FilterOutputStream(u);
        s.close();
        //@ assert !u.isOpen;
        try {
            s.write(new byte[3], 0, 2);
            //@ assert false; // always throws
        } catch (IOException e) {}
    }

    //@ requires u.isOpen;
    static void wrong_filterOutUnder(OutputStream u) throws IOException {
        FilterOutputStream s = new FilterOutputStream(u);
        s.close();
        //@ assert u.isOpen;
    }

    static void wrong_filterOutBytes(ByteArrayOutputStream u) throws IOException {
        FilterOutputStream s = new FilterOutputStream(u);
        s.close();
        s.write(1);
        //@ assert false;
    }

    // BufferedOutputStream: may just put the bytes in its buffer

    static void bufferedOutUnder(OutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        //@ assert !u.isOpen;
    }

    static void wrong_bufferedOut_write(FileOutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        s.write(1);
        //@ assert false;
    }

    static void wrong_bufferedOut_writeArray(FileOutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        s.write(new byte[3]);
        //@ assert false;
    }

    static void wrong_bufferedOut_writeRange(FileOutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        s.write(new byte[3], 0, 2);
        //@ assert false;
    }

    static void wrong_bufferedOut_flush(FileOutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        s.flush();
        //@ assert false;
    }

    static void wrong_bufferedOutThrows(FileOutputStream u) throws IOException {
        BufferedOutputStream s = new BufferedOutputStream(u);
        s.close();
        try { s.write(1); s.flush(); } catch (IOException e) {
            //@ assert false;
        }
    }

    // PrintStream: throws nothing, sets error (see gitbug1349closed); close() closes the underlying stream

    //@ requires u.isOpen;
    static void printStream(OutputStream u) throws IOException {
        PrintStream s = new PrintStream(u);
        s.close();
        //@ assert !u.isOpen;
        s.write(1);
        //@ assert s.error;
    }

    //@ requires u.isOpen;
    static void wrong_printStreamUnder(OutputStream u) throws IOException {
        PrintStream s = new PrintStream(u);
        s.close();
        //@ assert u.isOpen;
    }
}
