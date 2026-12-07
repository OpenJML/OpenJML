package org.openjml.lsp.test;

import org.jmlspecs.openjmltest.PerTestCoverage;
import org.junit.internal.TextListener;
import org.junit.runner.Description;
import org.junit.runner.JUnitCore;
import org.junit.runner.Result;
import org.junit.runner.notification.Failure;
import org.junit.runner.notification.RunListener;

/** Runs the given test classes as JUnitCore does, with per-test coverage (make cov-test-by-test):
 *  each test method's coverage goes to its own .exec file, through {@link PerTestCoverage}. */
public class PerTestCoverageRunner {

    public static void main(String[] args) throws Exception {
        PerTestCoverage coverage = PerTestCoverage.init();
        JUnitCore core = new JUnitCore();
        core.addListener(new TextListener(System.out));
        if (coverage != null) core.addListener(new RunListener() {
            private boolean failed;

            @Override
            public void testStarted(Description d) {
                failed = false;
                coverage.start(d.getTestClass(), d.getMethodName());
            }

            @Override
            public void testFailure(Failure f) {
                failed = true;
            }

            @Override
            public void testFinished(Description d) throws Exception {
                coverage.finish(d.getTestClass(), d.getMethodName(), failed ? "FAIL" : "PASS");
            }
        });
        Class<?>[] classes = new Class<?>[args.length];
        for (int i = 0; i < args.length; i++) classes[i] = Class.forName(args[i]);
        Result result = core.run(classes);
        System.exit(result.wasSuccessful() ? 0 : 1);
    }
}
