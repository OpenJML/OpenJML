package org.openjml.lsp.test;

import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;
import org.openjml.lsp.OpenJMLCommands;

import java.io.File;
import java.nio.file.Files;
import java.util.concurrent.TimeUnit;

import static org.junit.Assert.*;

/**
 * A {@code shutdown} request stops ESC: once the server has answered it, no proof is
 * running and none can start. Otherwise ESC goes on until the JVM exits, whose shutdown
 * hooks kill the running solvers mid-proof and refuse to start new ones.
 */
public class ShutdownEscTest extends ProtocolTestBase {

    @Rule
    public TemporaryFolder tmp = new TemporaryFolder();

    /** Shutdown during an ESC run of many methods leaves the ESC pool terminated. */
    @Test
    public void testShutdownStopsRunningEsc() throws Exception {
        StringBuilder sb = new StringBuilder("public class ManyMethods {\n");
        // m0 fails fast, so its diagnostics show that ESC is under way
        sb.append("    //@ ensures false;\n    public int m0(int x) { return x; }\n");
        for (int i = 1; i <= 40; i++) {
            sb.append("    //@ requires 0 <= x && x < 1000 && 0 <= y && y < 1000;\n")
              .append("    //@ ensures \\result == x * y + ").append(i).append(";\n")
              .append("    public int m").append(i).append("(int x, int y) { return y * x + ")
              .append(i).append("; }\n");
        }
        String source = sb.append("}\n").toString();
        File f = tmp.newFile("ManyMethods.java");
        Files.writeString(f.toPath(), source);
        String uri = f.toPath().toUri().toString();

        didOpen(uri, source);
        nextDiagsForUri(uri, TIMEOUT_SECONDS, TimeUnit.SECONDS);
        client.sendRequest("workspace/executeCommand",
                "{\"command\":\"" + OpenJMLCommands.RUN_ESC
                + "\",\"arguments\":[\"\",\"" + jsonEscape(f.getAbsolutePath()) + "\"]}");
        client.nextResponse(SHORT_TIMEOUT, TimeUnit.SECONDS);
        assertNotNull("ESC must report m0 before the shutdown",
                nextNonEmptyDiagsForUri(uri, TIMEOUT_SECONDS, TimeUnit.SECONDS));

        client.sendRequest("shutdown", "{}");
        assertNotNull("Server must answer shutdown", client.nextResponse(TIMEOUT_SECONDS, TimeUnit.SECONDS));
        assertTrue("ESC must be stopped when shutdown is answered", server.isEscStopped());
    }
}
