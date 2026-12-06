package org.openjml.lsp.test;

import java.io.IOException;
import java.io.InputStream;
import java.io.OutputStream;

/**
 * An in-memory byte pipe that any thread may read or write, connecting an in-process server
 * to its test client. Unlike {@code PipedInputStream}, a read does not fail once the last
 * writing thread has ended; unlike a {@code java.nio} pipe, interrupting a thread that uses
 * it does not close it (the server interrupts its own threads when it cancels work). Writes
 * never block. Closing either end ends the stream: reads drain what is buffered, then see
 * end of stream.
 */
final class MemoryPipe {

    private byte[] buf = new byte[8192];
    private int start = 0;
    private int count = 0;
    private boolean closed = false;

    final InputStream in = new InputStream() {
        @Override public int read() throws IOException {
            byte[] b = new byte[1];
            return read(b, 0, 1) < 0 ? -1 : b[0] & 0xff;
        }

        @Override public int read(byte[] b, int off, int len) throws IOException {
            if (len == 0) return 0;
            synchronized (MemoryPipe.this) {
                boolean interrupted = false;
                while (count == 0 && !closed) {
                    try {
                        MemoryPipe.this.wait();
                    } catch (InterruptedException e) {
                        interrupted = true;
                    }
                }
                if (interrupted) Thread.currentThread().interrupt();
                if (count == 0) return -1;
                int n = Math.min(len, Math.min(count, buf.length - start));
                System.arraycopy(buf, start, b, off, n);
                start = (start + n) % buf.length;
                count -= n;
                return n;
            }
        }

        @Override public int available() {
            synchronized (MemoryPipe.this) { return count; }
        }

        @Override public void close() { MemoryPipe.this.close(); }
    };

    final OutputStream out = new OutputStream() {
        @Override public void write(int b) throws IOException {
            write(new byte[] { (byte) b }, 0, 1);
        }

        @Override public void write(byte[] b, int off, int len) throws IOException {
            synchronized (MemoryPipe.this) {
                if (closed) throw new IOException("Pipe closed");
                ensureCapacity(count + len);
                for (int i = 0; i < len; i++) {
                    buf[(start + count + i) % buf.length] = b[off + i];
                }
                count += len;
                MemoryPipe.this.notifyAll();
            }
        }

        @Override public void close() { MemoryPipe.this.close(); }
    };

    private synchronized void close() {
        closed = true;
        notifyAll();
    }

    private void ensureCapacity(int needed) {
        if (needed <= buf.length) return;
        byte[] bigger = new byte[Math.max(needed, 2 * buf.length)];
        for (int i = 0; i < count; i++) bigger[i] = buf[(start + i) % buf.length];
        buf = bigger;
        start = 0;
    }
}
