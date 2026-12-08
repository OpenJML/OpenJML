mkfile_path := $(abspath $(lastword $(MAKEFILE_LIST)))
mkfile_dir  := $(dir $(mkfile_path))
LSPTEST     := $(patsubst %/,%,$(mkfile_dir))

## Machine-specific settings: ../../include.mk at the top of the checkout, a gitignored file (usually a
## symlink to a file shared by several projects), read if present (see CONTRIBUTING.md). Variables used from it:
##   SMT_SOLVER_DIR - folder of this platform's solver binaries (default: ../../Solvers/Solvers-<os> beside the checkout)
-include $(LSPTEST)/../../include.mk
ifdef SMT_SOLVER_DIR
  export SMT_SOLVER_DIR
endif

## Sibling directories
SRC      := $(LSPTEST)/../../OpenJMLsrc
LSPROOT  := $(LSPTEST)/../../OpenJMLlsp
BUILDJDK := $(firstword $(wildcard $(SRC)/build/*/jdk))
NJAVAC   := $(or $(wildcard $(BUILDJDK)/bin/javac.exe),$(BUILDJDK)/bin/javac)
NJAVA    := $(or $(wildcard $(BUILDJDK)/bin/java.exe),$(BUILDJDK)/bin/java)
## On Windows (WSL) java.exe and javac.exe are Windows programs: they need Windows paths (wslpath -m gives
## D:/a/..., which needs no shell quoting) and ';' between classpath entries, as in unittests/runtests
ifeq ($(shell grep -qi microsoft /proc/version 2>/dev/null && echo y),y)
  CPS := ;
  wp   = $(foreach f,$(1),$(shell wslpath -m '$(f)'))
else
  CPS := :
  wp   = $(1)
endif
empty :=
space := $(empty) $(empty)
## A classpath from a space-separated list of paths
cp = $(subst $(space),$(CPS),$(strip $(call wp,$(1))))

## LSP4J version must match the one in OpenJMLlsp/Makefile
LSP4J_VERSION := 1.0.0

## Classpath components
JUNITDIR  := $(LSPTEST)/../libs
JUNIT_JARS := $(JUNITDIR)/junit-4.13.2.jar $(JUNITDIR)/hamcrest-core-1.3.jar $(JUNITDIR)/junit-jupiter-api-5.5.2.jar $(JUNITDIR)/apiguardian-api-1.1.0.jar $(JUNITDIR)/opentest4j-1.3.0.jar
## LSP4J jars needed at compile time (for LSP Diagnostic types) and at runtime.
## Gson is intentionally excluded: jdk.compiler bundles and exports Gson, and putting
## a separate Gson jar on the classpath would create a split-package conflict.
LSP4J_JARS := $(LSPROOT)/libs/org.eclipse.lsp4j-$(LSP4J_VERSION).jar $(LSPROOT)/libs/org.eclipse.lsp4j.jsonrpc-$(LSP4J_VERSION).jar
LSP_JAR   := $(LSPROOT)/build/openjml-lsp.jar
LSP_SRCS  := $(shell find $(LSPROOT)/src -name '*.java')

## Build output
CLASSES    := $(LSPTEST)/build/classes
RESULT_DIR := $(LSPTEST)/build/results

## Coverage support.
## When COV is set (to any value, including empty) the JaCoCo agent is attached
## to each test JVM.  Each test class writes its own exec file
## (cov/lsp-ClassName.exec) to avoid concurrent-write races between parallel
## JVMs.  The files land in the shared OpenJMLTest/cov/ directory so the parent
## cov-report target merges them together with the unit-test exec files.
## When running standalone (cov-test / cov-report here), they land in
## $(LSPTEST)/cov/ and the standalone cov-report reads from there.
COV_DIR   := $(LSPTEST)/../cov
COV_AGENT := $(LSPTEST)/../jacoco/lib/jacocoagent.jar
COV_CLI   := $(LSPTEST)/../jacoco/lib/jacococli.jar
## JAVA_AGENT is intentionally a recursively-expanded variable (=, not :=) so
## that $* (the test-class stem) is substituted at rule-firing time.
## The options are those of ../setup-coverage: only OpenJML's packages, including the RAC runtime in java.base.
## Servers that a test starts through the openjml-lsp script (LauncherIntegrationTest) get the same agent,
## through OPENJML_JVM, and add their coverage to the test class's file.
## With per-test coverage (COV_BY_TEST set too, by make cov-test-by-test) each test method's coverage goes to
## its own file in ../cov/by-test, through PerTestCoverageRunner, as for the unit tests (../setup-coverage).
COV_OPTS := inclbootstrapclasses=true,includes=org.jmlspecs.*:org.openjml.*:com.sun.tools.*:com.sun.source.*
TEST_RUNNER := org.junit.runner.JUnitCore
ifneq ($(origin COV),undefined)
ifneq ($(origin COV_BY_TEST),undefined)
  BY_TEST_DIR := $(COV_DIR)/by-test
  JAVA_AGENT = "-javaagent:$(call wp,$(COV_AGENT))=destfile=$(call wp,$(BY_TEST_DIR))/_outside-tests.exec,$(COV_OPTS)"
  CHILD_JVM = mkdir -p $(BY_TEST_DIR); \
	export COV_BY_TEST_DIR=$(call wp,$(BY_TEST_DIR)) COV_BY_TEST_INDEX=$(call wp,$(BY_TEST_DIR))/index-lsp-$*.tsv; \
	export WSLENV="$${WSLENV:+$$WSLENV:}COV_BY_TEST_DIR:COV_BY_TEST_INDEX:OPENJML_JVM"; \
	export OPENJML_JVM='"-javaagent:$(call wp,$(COV_AGENT))=destfile=$(call wp,$(BY_TEST_DIR))/@COV_TEST@.exec,sessionid=@COV_TEST@,$(COV_OPTS)"';
  TEST_RUNNER := org.openjml.lsp.test.PerTestCoverageRunner
else
  JAVA_AGENT = "-javaagent:$(call wp,$(COV_AGENT))=destfile=$(call wp,$(COV_DIR))/lsp-$*.exec,$(COV_OPTS)"
  CHILD_JVM = export OPENJML_JVM='$(JAVA_AGENT)';
endif
else
  JAVA_AGENT =
  CHILD_JVM =
endif

## Source and test trees (infrastructure in src/, test cases in test/)
INFRA_SRCS := $(shell find $(LSPTEST)/src  -name '*.java')
## PerTestCoverage (shared with the unit tests) is compiled in for PerTestCoverageRunner
INFRA_SRCS += $(LSPTEST)/../src/org/jmlspecs/openjmltest/PerTestCoverage.java
TEST_SRCS  := $(shell find $(LSPTEST)/test -name '*.java')

## All test classes — each runs in its own JVM process.
## Ordered longest-first so -j5 keeps the pool busy and finishes sooner.
## Approximate sequential timings: PropertiesFileOptionsTest 121s, FastTests 108s,
## RenameTest1 75s, RenameTest2 71s, ReferenceFinderJmlTest 54s, DoEscTest 53s,
## DiagnosticsTest 49s, EscStatusTest 44s, MethodAndClassTest 40s,
## DefinitionFinderJmlTest 34s,
## CommandDispatchTest 31s, DocumentSymbolTest 31s,
## RenameJmlTest 24s, RenameTest3 24s,
## RenameTest4 23s, RacTest 23s, RenameJmlTest2 22s,
## MultiFileEscTest 19s, DocumentLifecycleTest 18s.
TEST_CLASSES := \
  PropertiesFileOptionsTest \
  ToolOptionsTest \
  FastTests \
  RenameTest1 \
  RenameTest2 \
  ReferenceFinderJmlTest \
  DoEscTest \
  EscCancellationTest \
  ConcurrentEscTest \
  CheckRunnerEscAndRacTest \
  DiagnosticsTest \
  EscStatusTest \
  MethodAndClassTest \
  DefinitionFinderJmlTest \
  CommandDispatchTest \
  DocumentSymbolTest \
  DocumentSymbolProtocolTest \
  RenameJmlTest \
  RenameJmlTest2 \
  RenameMethodAndClassTest \
  RenameProtocolTest \
  RenameTest3 \
  RenameTest4 \
  RacTest \
  MultiFileEscTest \
  EscDirWithContextTest \
  DocumentLifecycleTest \
  CodeLensAndStatusTest \
  CodeLensAfterCheckJmlTest \
  CheckJmlTwoPathsTest \
  InitOptionsClassPathTest \
  HoverTest \
  RenamePreflightTest \
  DebouncingAndCancellationTest \
  BatchAndWatchedFilesTest \
  WatchedFilesHandlerTest \
  IncrementalSyncProtocolTest \
  MultiProjectTest \
  SplitEscTest \
  WorkspaceIndexTest \
  IndexProjectMultiSelectionTest \
  DocumentHighlightTest \
  ModelMethodEscTest \
  MultiClassEscTest \
  LauncherIntegrationTest \
  LauncherBatIntegrationTest \
  PerMethodEscStatusTest \
  JmlCompanionSemanticTokensTest \
  GoToDefinitionCrossFileTest \
  LanguageServerLifecycleTest \
  CheckRunnerEscContextTest \
  LegacyEscSmokeTest \
  SymlinkWorkspaceTest \
  EscSessionGenTest \
  SymbolsForProjectTest \
  EscPerMethodMarkerTest \
  ShutdownEscTest \
  EscAtLineTest \
  EscInvocationVariantsTest \
  ClearAndReescTest \
  ClearMarkersTest \
  DidCloseTest \
  WorkspaceFoldersTest

LOG_FILES := $(patsubst %,$(RESULT_DIR)/%.log,$(TEST_CLASSES))

.PHONY: all compile run-tests run-tests-seq _run-logs clean cov-test cov-report cov-show check-commands .FORCE

all: run-tests

## Verify that command-name constants in extension.js match OpenJMLCommands.java.
## Requires node (any modern version) on the PATH.
check-commands:
	node $(LSPROOT)/check-commands.js

## Build the LSP server jar when any server source file is newer than the jar.
$(LSP_JAR) jar: $(LSP_SRCS)
	$(MAKE) -C $(LSPROOT) jar

## Compile test infrastructure and test cases.
## NOJML=1 disables JML processing in the extended javac so that spec-path
## lookup is skipped during compilation.  A non-empty value is required on Windows
## (Win32 API treats an empty env var as absent).  WSLENV forwards NOJML to
## Windows PE processes (java.exe/javac.exe via binfmt_misc).
compile: $(LSP_JAR)
	@mkdir -p $(CLASSES)
	@( . $(SRC)/setup-exports; \
	   NOJML=1 WSLENV="$${WSLENV:+$$WSLENV:}NOJML" \
	   $(NJAVAC) $$OPENJML_EXPORTS \
	     -cp "$(call cp,$(LSP_JAR) $(LSP4J_JARS) $(JUNIT_JARS))" \
	     -d $(call wp,$(CLASSES)) \
	     $(call wp,$(INFRA_SRCS) $(TEST_SRCS)) )

## Sentinel: compile once, used as dependency by all per-class log targets.
$(RESULT_DIR)/.compiled: compile
	@mkdir -p $(RESULT_DIR)
	@touch $@

## Per-class pattern rule — one JVM process per test class.
## Output is captured to a log file; on failure the log is printed and make exits non-zero.
## Runs under bash so OPENJML_JVM is split as the launchers split it (setup-jvm, #915).
$(RESULT_DIR)/%.log: SHELL := /bin/bash
$(RESULT_DIR)/%.log: $(RESULT_DIR)/.compiled
	@echo "[TEST] $*"
	@_start=$$(date +%s); \
	if ( cd $(LSPTEST); \
	      . $(SRC)/setup-exports; \
	      . $(SRC)/setup-jvm; \
	      $(CHILD_JVM) \
	      OPENJML_INSTALL="$(BUILDJDK)" \
	      OPENJML_SPECS="$(SRC)/../../Specs/specs" \
	      SMT_SOLVER_DIR="$${SMT_SOLVER_DIR:-$(SRC)/../../Solvers/Solvers-$$($(SRC)/os-name.sh)}" \
	      WSLENV="$${WSLENV:+$$WSLENV:}OPENJML_INSTALL/p:OPENJML_SPECS/p:SMT_SOLVER_DIR/p" \
	      "$(NJAVA)" "--patch-module=jdk.compiler=$(call wp,$(SRC)/libs/jSMTLIB.jar)" $(JAVA_AGENT) "$${JVMARGS[@]}" $$OPENJML_EXPORTS \
	        -Dlsp.testdata=$(call wp,$(LSPTEST)/testdata) \
	        -Djml.grammar.lsp=$(call wp,$(LSPROOT)/vscode-extension/syntaxes/jml.tmLanguage.json) \
	        -Djml.grammar.ui=$(call wp,$(LSPTEST)/../../OpenJMLUI/syntaxes/jml.tmLanguage.json) \
	        -cp "$(call cp,$(CLASSES) $(LSP_JAR) $(LSP4J_JARS) $(JUNIT_JARS))" \
	        $(TEST_RUNNER) \
	        org.openjml.lsp.test.$* \
	    ) > $@ 2>&1; \
	then \
	  _elapsed=$$(( $$(date +%s) - _start )); \
	  grep -E "^OK|Tests run" $@ | tail -1 | sed "s/^/[PASS] $* ($${_elapsed}s): /"; \
	  if grep -qE '\[toolError\]' $@; then \
	    grep -E '\[toolError\]' $@ | sed 's/^/[WARN] $*: /' | head -10; \
	  fi; \
	else \
	  _elapsed=$$(( $$(date +%s) - _start )); \
	  echo "[FAIL] $* ($${_elapsed}s) — log: $@"; \
	  cat $@; \
	  exit 1; \
	fi

## Run all test classes in parallel (default: 4 concurrent JVMs).
## Override with: make run-tests JOBS=3
JOBS ?= 4

## Two-phase: compile first (serial), then dispatch log targets in parallel.
_run-logs: $(LOG_FILES)

run-tests: $(RESULT_DIR)/.compiled
	@$(MAKE) --no-print-directory -j$(JOBS) _run-logs
	@_warn_files=$$(grep -rl '\[toolError\]' $(LOG_FILES) 2>/dev/null); \
	if [ -n "$$_warn_files" ]; then \
	  echo "ERRORS: tool errors found in logs — treating as test failures:"; \
	  for f in $$_warn_files; do \
	    echo "  $$(basename $$f .log):"; \
	    grep '\[toolError\]' "$$f" | head -5 | sed 's/^/    /'; \
	  done; \
	  exit 1; \
	fi
	@echo "All LSP tests passed."

## Sequential fallback — useful for debugging; shows [PASS]/[FAIL] per class.
run-tests-seq: $(RESULT_DIR)/.compiled
	@rm -f $(LOG_FILES)
	@$(MAKE) --no-print-directory -j1 _run-logs
	@_warn_files=$$(grep -rl '\[toolError\]' $(LOG_FILES) 2>/dev/null); \
	if [ -n "$$_warn_files" ]; then \
	  echo "ERRORS: tool errors found in logs — treating as test failures:"; \
	  for f in $$_warn_files; do \
	    echo "  $$(basename $$f .log):"; \
	    grep '\[toolError\]' "$$f" | head -5 | sed 's/^/    /'; \
	  done; \
	  exit 1; \
	fi
	@echo "All LSP tests passed (sequential)."

## Run a single test group, e.g.: make test-RenameTest1
## Multiple groups: make test-RenameTest1 test-FastTests
test-%: .FORCE $(RESULT_DIR)/.compiled
	@$(MAKE) --no-print-directory -B $(RESULT_DIR)/$*.log

clean: .FORCE
	rm -rf $(LSPTEST)/build
	$(MAKE) -C $(LSPROOT) clean

### Coverage targets (standalone — operate on $(LSPTEST)/cov/)

## Run all LSP tests under JaCoCo and generate an HTML coverage report.
## Usage: make cov-test   (writes report to $(LSPTEST)/cov/html/)
cov-test: .FORCE
	@rm -rf $(LSPTEST)/cov
	@mkdir -p $(LSPTEST)/cov
	@$(MAKE) --no-print-directory COV=1 COV_DIR=$(LSPTEST)/cov run-tests
	@$(MAKE) --no-print-directory COV_DIR=$(LSPTEST)/cov cov-report

## Generate (or refresh) the HTML coverage report from existing exec files.
## Can be run without re-running tests if the exec files are already present.
cov-report: .FORCE
	@rm -rf "$(LSPTEST)/cov/html"
	@( rm -f $(LSPTEST)/cov/combined.exec; \
	   java -jar $(COV_CLI) merge --quiet $(LSPTEST)/cov/lsp-*.exec \
	        --destfile $(LSPTEST)/cov/combined.exec )
	@( java -jar $(COV_CLI) report --quiet $(LSPTEST)/cov/combined.exec \
	        --html $(LSPTEST)/cov/html \
	        --sourcefiles $(LSPROOT)/src \
	        --classfiles $(LSPROOT)/build/classes )
	@echo "Coverage report: $(LSPTEST)/cov/html/index.html"

## Open the coverage report in a browser.
cov-show: .FORCE
	@if [ "$$(uname)" = "Darwin" ]; then open $(LSPTEST)/cov/html/index.html; \
	 else xdg-open $(LSPTEST)/cov/html/index.html 2>/dev/null || true; fi

.FORCE:
