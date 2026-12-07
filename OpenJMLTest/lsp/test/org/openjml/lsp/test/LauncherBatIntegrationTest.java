package org.openjml.lsp.test;

import org.junit.After;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Test;

import java.io.IOException;
import java.nio.file.*;
import java.time.Duration;
import java.util.*;
import java.util.stream.Stream;

import static org.junit.Assert.*;

/**
 * Subprocess tests of the Windows launcher {@code openjml-lsp.bat} (Windows only; elsewhere they are
 * skipped). {@link LauncherIntegrationTest} covers the bash launcher, whose log handling differs:
 * <ul>
 *   <li>{@code OPENJML_LSP_LOG}, if set, names the log file;</li>
 *   <li>otherwise the log is {@code openjml-lsp-<random>.log} in {@code %TEMP%} (development layout)
 *       or in {@code %USERPROFILE%\.openjml\logs} (release layout: a {@code jdk\} folder beside the
 *       script);</li>
 *   <li>at startup, logs there older than a day are deleted.</li>
 * </ul>
 * Issue #1177.
 */
public class LauncherBatIntegrationTest {

    private static final String LSP4J_VERSION = "1.0.0";

    private static final Path LSP_ROOT;
    private static final Path SRC_ROOT;
    private static final Path LAUNCHER_BAT;

    static {
        String testdata = System.getProperty("lsp.testdata");
        if (testdata != null) {
            Path td = Paths.get(testdata);
            LSP_ROOT     = td.getParent().getParent().getParent().resolve("OpenJMLlsp");
            SRC_ROOT     = LSP_ROOT.getParent().resolve("OpenJMLsrc");
            LAUNCHER_BAT = LSP_ROOT.resolve("openjml-lsp.bat");
        } else {
            LSP_ROOT     = null;
            SRC_ROOT     = null;
            LAUNCHER_BAT = null;
        }
    }

    private final List<Process> processes = new ArrayList<>();
    private final List<Path> tempDirs = new ArrayList<>();

    @Before
    public void checkPrerequisites() {
        Assume.assumeTrue("openjml-lsp.bat runs only on Windows", LauncherIntegrationTest.IS_WINDOWS);
        assertNotNull("System property lsp.testdata must be set", LSP_ROOT);
        assertTrue("openjml-lsp.bat must exist: " + LAUNCHER_BAT, Files.exists(LAUNCHER_BAT));
        assertTrue("openjml-lsp.jar must be built (run 'make jar' in OpenJMLlsp/)",
                Files.exists(LSP_ROOT.resolve("build/openjml-lsp.jar")));
    }

    @After
    public void tearDown() {
        for (Process p : processes) {
            p.descendants().forEach(ProcessHandle::destroyForcibly);
            if (p.isAlive()) p.destroyForcibly();
        }
        for (Path dir : tempDirs) LauncherIntegrationTest.deleteRecursive(dir);
    }

    /** OPENJML_LSP_LOG names the log, which the script starts and the server writes to. */
    @Test
    public void gitbug1177_LogOverrideHonored() throws Exception {
        Path dir = createTempDir("openjml-bat-override-");
        Path log = dir.resolve("custom.log");

        Process proc = spawn(LAUNCHER_BAT, Map.of("OPENJML_LSP_LOG", log.toString()));
        LauncherIntegrationTest.doHandshakeAndShutdown(proc);

        assertTrue("log must exist at OPENJML_LSP_LOG: " + log, Files.exists(log));
        String text = Files.readString(log);
        assertTrue("log must start with the script's banner; got: " + firstLine(text),
                text.contains("openjml-lsp.bat invoked"));
    }

    /** In the development layout the default log goes to %TEMP%. */
    @Test
    public void gitbug1177_DevModeDefaultLogInTemp() throws Exception {
        Path temp = createTempDir("openjml-bat-temp-");

        Process proc = spawn(LAUNCHER_BAT, Map.of("TEMP", temp.toString(), "TMP", temp.toString()));
        LauncherIntegrationTest.doHandshakeAndShutdown(proc);

        List<Path> logs = logsIn(temp);
        assertEquals("exactly one openjml-lsp-*.log in %TEMP%; got " + logs, 1, logs.size());
        assertTrue("default log must be non-empty", Files.size(logs.get(0)) > 0);
    }

    /** In the release layout the default log goes to %USERPROFILE%\.openjml\logs. */
    @Test
    public void gitbug1177_ReleaseModeLogInUserProfile() throws Exception {
        Path home = createTempDir("openjml-bat-home-");
        Path install = createReleaseInstall();

        Process proc = spawn(install.resolve("openjml-lsp.bat"), Map.of("USERPROFILE", home.toString()));
        LauncherIntegrationTest.doHandshakeAndShutdown(proc);

        List<Path> logs = logsIn(home.resolve(".openjml").resolve("logs"));
        assertEquals("exactly one release-mode log; got " + logs, 1, logs.size());
        assertTrue("release-mode log must be non-empty", Files.size(logs.get(0)) > 0);
    }

    /** At startup, logs older than a day are deleted and recent ones kept. */
    @Test
    public void gitbug1177_StaleLogCleanup() throws Exception {
        Path home = createTempDir("openjml-bat-home-");
        Path logDir = home.resolve(".openjml").resolve("logs");
        Files.createDirectories(logDir);
        Path stale = logDir.resolve("openjml-lsp-11111.log");
        Files.writeString(stale, "stale");
        stale.toFile().setLastModified(System.currentTimeMillis() - Duration.ofDays(3).toMillis());
        Path recent = logDir.resolve("openjml-lsp-22222.log");
        Files.writeString(recent, "recent");

        Path install = createReleaseInstall();
        Process proc = spawn(install.resolve("openjml-lsp.bat"), Map.of("USERPROFILE", home.toString()));
        LauncherIntegrationTest.doHandshakeAndShutdown(proc);

        assertFalse("log older than a day must be deleted: " + stale, Files.exists(stale));
        assertTrue("recent log must be kept: " + recent, Files.exists(recent));
    }

    // -----------------------------------------------------------------------

    private Process spawn(Path bat, Map<String, String> env) throws IOException {
        ProcessBuilder pb = new ProcessBuilder("cmd.exe", "/c", bat.toAbsolutePath().toString());
        pb.environment().putAll(env);
        pb.redirectError(ProcessBuilder.Redirect.DISCARD);
        Process proc = pb.start();
        processes.add(proc);
        return proc;
    }

    /**
     * A release-layout installation: a copy of the script, {@code version-info.txt} (which makes
     * setup-vars.bat take its release branch), copies of setup-vars.bat and setup-exports.bat, and
     * links to the built JDK, jSMTLIB.jar, the server jar and the LSP4J jars.
     */
    private Path createReleaseInstall() throws IOException {
        Path install = createTempDir("openjml-bat-release-");
        Files.copy(LAUNCHER_BAT, install.resolve("openjml-lsp.bat"));
        Files.copy(SRC_ROOT.resolve("setup-vars.bat"), install.resolve("setup-vars.bat"));
        Files.copy(SRC_ROOT.resolve("setup-exports.bat"), install.resolve("setup-exports.bat"));
        Files.writeString(install.resolve("version-info.txt"), "test release\n");
        Files.createSymbolicLink(install.resolve("jdk"), LauncherIntegrationTest.resolveBuiltJdk());

        Path libs = Files.createDirectories(install.resolve("libs"));
        Files.copy(SRC_ROOT.resolve("libs/jSMTLIB.jar"), libs.resolve("jSMTLIB.jar"));

        Path lsp = Files.createDirectories(install.resolve("lsp"));
        Files.copy(LSP_ROOT.resolve("build/openjml-lsp.jar"), lsp.resolve("openjml-lsp.jar"));
        for (String jar : List.of("org.eclipse.lsp4j-" + LSP4J_VERSION + ".jar",
                                  "org.eclipse.lsp4j.jsonrpc-" + LSP4J_VERSION + ".jar")) {
            Files.copy(LSP_ROOT.resolve("libs/" + jar), lsp.resolve(jar));
        }
        return install;
    }

    private static List<Path> logsIn(Path dir) throws IOException {
        if (!Files.isDirectory(dir)) return List.of();
        try (Stream<Path> s = Files.list(dir)) {
            return s.filter(p -> p.getFileName().toString().matches("openjml-lsp-.*\\.log")).toList();
        }
    }

    private static String firstLine(String s) {
        int i = s.indexOf('\n');
        return i < 0 ? s : s.substring(0, i);
    }

    private Path createTempDir(String prefix) throws IOException {
        Path dir = Files.createTempDirectory(prefix);
        tempDirs.add(dir);
        return dir;
    }
}
