package org.openjml;

import java.io.*;

import com.sun.tools.javac.file.JavacFileManager;
import javax.tools.JavaFileObject;
import com.sun.tools.javac.file.RelativePath;
import java.util.zip.ZipEntry;
import java.util.zip.ZipFile;
import java.util.*;
import com.sun.tools.javac.util.Context;


/** This class holds MockFiles. As it does not intend to hold very many, the
 * files are recorded in a Map that maps full (mock) path name to JavaFileObject.
 * Instances of the class org.openjml.MockJavaFileObject can be used as
 * mock files.
 * <p>
 * A second map keyed by normalized URI supports file-manager interception:
 * when a real filesystem path (on the javac command line) has a corresponding
 * mock URI entry, the file manager returns the mock instead of reading disk.
 */
public class MockFiles {

    Map<String, JavaFileObject> map = new HashMap<>();

    /** Secondary map keyed by normalized URI for file-manager interception.
     * Use {@link #addMockByUri} / {@link #getByUri} to populate and query. */
    private Map<String, JavaFileObject> uriMap = new HashMap<>();

    public void addMockFile(String filename, JavaFileObject file) {
        map.put(filename, file);
    }

    public JavaFileObject get(String filename) {
        return map.get(filename);
    }

    /** Register a mock by its normalized real-file URI so that
     * {@link MockAwareFileManager} can intercept file-system reads for that path. */
    public void addMockByUri(java.net.URI normalizedUri, JavaFileObject file) {
        uriMap.put(key(normalizedUri), file);
    }

    /** Return the mock registered for {@code normalizedUri}, or {@code null}. */
    public JavaFileObject getByUri(java.net.URI normalizedUri) {
        return uriMap.get(key(normalizedUri));
    }

    // OPENJML -- cf Issue 1177
    /** The map key: scheme and decoded path, drive letter upper-cased, so that a client's
     * {@code file:///c%3A/A.java} and {@code Path.toUri()}'s {@code file:///C:/A.java} match. */
    private static String key(java.net.URI uri) {
        String path = uri.normalize().getPath();
        if (path == null) return uri.toString();
        if (path.length() >= 3 && path.charAt(0) == '/' && path.charAt(2) == ':'
                && Character.isLetter(path.charAt(1))) {
            path = "/" + Character.toUpperCase(path.charAt(1)) + path.substring(2);
        }
        return uri.getScheme() + ":" + path;
    }

    /** True when at least one URI-keyed mock has been registered. */
    public boolean hasUriEntries() {
        return !uriMap.isEmpty();
    }

    public boolean isEmpty() {
        return map.isEmpty() && uriMap.isEmpty();
    }

    public void clear() {
        map.clear();
        uriMap.clear();
    }

    public MockFiles() {
    }

    /** Convenience constructor: registers each file by its normalized URI
     * in the URI map, ready for interception by
     * {@code MockAwareFileManager} and {@code JmlOptions.JmlArguments}.
     * URI matching mirrors {@code MockJavaFileObject.makeURI}. */
    @SuppressWarnings("this-escape")
    public MockFiles(java.util.Collection<? extends JavaFileObject> files) {
        for (JavaFileObject jfo : files) {
            addMockByUri(jfo.toUri().normalize(), jfo);
        }
    }

}
