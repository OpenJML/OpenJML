package org.jmlspecs.openjmltest.testsuites;

import static org.junit.Assert.*;

import java.util.Set;
import java.util.TreeSet;

import org.jmlspecs.openjml.Extensions;
import org.jmlspecs.openjml.IJmlClauseKind;
import org.jmlspecs.openjml.JmlExtension;
import org.jmlspecs.openjmltest.JmlTestSuite;
import org.junit.Test;

/** Tests of the shared registry of JML clause kinds (#1176) */
public class extensions extends JmlTestSuite {

    /** The fallback list names exactly the top-level JmlExtension classes that findClasses finds */
    @Test public void fallbackListComplete() throws Exception {
        Extensions.register(context);
        Package p = ClassLoader.getSystemClassLoader().getDefinedPackage("org.jmlspecs.openjml.ext");
        Set<String> found = new TreeSet<>();
        for (Class<?> c : Extensions.findClasses(context, p)) {
            if (JmlExtension.class.isAssignableFrom(c) && c.getEnclosingClass() == null) found.add(c.getSimpleName());
        }
        Set<String> fallback = new TreeSet<>();
        for (Class<?> c : Extensions.fallbackExtensions) fallback.add(c.getSimpleName());
        assertEquals(found, fallback);
    }

    /** Registering a kind while iterating over the kinds does not throw ConcurrentModificationException */
    @Test public void registerDuringIteration() {
        Extensions.register(context);
        int n = 0;
        for (IJmlClauseKind k : Extensions.kinds()) {
            if (n++ < 2) Extensions.synonym("#1176-test-" + n, k);
        }
        assertNotNull(Extensions.instance(context).findKeyword("#1176-test-1"));
    }
}
