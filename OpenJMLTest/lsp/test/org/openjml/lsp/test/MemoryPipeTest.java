package org.openjml.lsp.test;

import org.junit.Test;

import java.io.InputStream;
import java.util.concurrent.atomic.AtomicInteger;

import static org.junit.Assert.*;

/** The test pipe survives what the in-process server does to its threads. */
public class MemoryPipeTest {

    /** Data written by a thread that has since ended can still be read. */
    @Test(timeout = 10000)
    public void readAfterWriterThreadEnds() throws Exception {
        MemoryPipe p = new MemoryPipe();
        Thread w = new Thread(() -> {
            try { p.out.write(new byte[] { 1, 2, 3 }); } catch (Exception e) { throw new RuntimeException(e); }
        });
        w.start();
        w.join();
        byte[] b = new byte[3];
        assertEquals(3, p.in.read(b, 0, 3));
        assertArrayEquals(new byte[] { 1, 2, 3 }, b);
    }

    /** Interrupting a blocked reader neither closes the pipe nor loses the interrupt. */
    @Test(timeout = 10000)
    public void interruptDoesNotClose() throws Exception {
        MemoryPipe p = new MemoryPipe();
        AtomicInteger got = new AtomicInteger(-2);
        AtomicInteger flag = new AtomicInteger();
        Thread r = new Thread(() -> {
            try {
                got.set(p.in.read());
                flag.set(Thread.currentThread().isInterrupted() ? 1 : 0);
            } catch (Exception e) { got.set(-3); }
        });
        r.start();
        while (r.getState() != Thread.State.WAITING) Thread.onSpinWait();
        r.interrupt();
        Thread.sleep(100);
        assertTrue("reader must still be blocked", r.isAlive());
        p.out.write(7);
        r.join();
        assertEquals(7, got.get());
        assertEquals("interrupt flag restored", 1, flag.get());
        p.out.write(8);
        assertEquals(8, p.in.read());
    }

    /** Closing either end gives end of stream once buffered data is read. */
    @Test(timeout = 10000)
    public void closeEndsStream() throws Exception {
        MemoryPipe p = new MemoryPipe();
        p.out.write(new byte[20000]);
        p.out.close();
        InputStream in = p.in;
        assertEquals(20000, in.readAllBytes().length);
        assertEquals(-1, in.read());
    }
}
