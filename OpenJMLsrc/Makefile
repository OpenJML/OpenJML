#
# Copyright (c) 2012, 2015, Oracle and/or its affiliates. All rights reserved.
# DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
#
# This code is free software; you can redistribute it and/or modify it
# under the terms of the GNU General Public License version 2 only, as
# published by the Free Software Foundation.  Oracle designates this
# particular file as subject to the "Classpath" exception as provided
# by Oracle in the LICENSE file that accompanied this code.
#
# This code is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
# FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
# version 2 for more details (a copy is included in the LICENSE file that
# accompanied this code).
#
# You should have received a copy of the GNU General Public License version
# 2 along with this work; if not, write to the Free Software Foundation,
# Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301 USA.
#
# Please contact Oracle, 500 Oracle Parkway, Redwood Shores, CA 94065 USA
# or visit www.oracle.com if you need additional information or have any
# questions.
#

###
### This file is just a very small wrapper needed to run the real make/Init.gmk.
### It also performs some sanity checks on make.
###

### OPENJML: This file is slightly modified to create make targets for openjml
### See the material following the comment line below

# The shell code below will be executed on /usr/bin/make on Solaris, but not in GNU Make.
# /usr/bin/make lacks basically every other flow control mechanism.
.TEST_FOR_NON_GNUMAKE:sh=echo You are not using GNU Make/gmake, this is a requirement. Check your path. 1>&2 && exit 1

# The .FEATURES variable is likely to be unique for GNU Make.
ifeq ($(.FEATURES), )
  $(info Error: '$(MAKE)' does not seem to be GNU Make, which is a requirement.)
  $(info Check your path, or upgrade to GNU Make 3.81 or newer.)
  $(error Cannot continue)
endif

# Assume we have GNU Make, but check version.
ifeq ($(strip $(foreach v, 3.81% 3.82% 4.%, $(filter $v, $(MAKE_VERSION)))), )
  $(info Error: This version of GNU Make is too low ($(MAKE_VERSION)).)
  $(info Check your path, or upgrade to GNU Make 3.81 or newer.)
  $(error Cannot continue)
endif

# In Cygwin, the MAKE variable gets prepended with the current directory if the
# make executable is called using a Windows mixed path (c:/cygwin/bin/make.exe).
ifneq ($(findstring :, $(MAKE)), )
  MAKE := $(patsubst $(CURDIR)%, %, $(patsubst $(CURDIR)/%, %, $(MAKE)))
endif

# Locate this Makefile
ifeq ($(filter /%, $(lastword $(MAKEFILE_LIST))),)
  makefile_path := $(CURDIR)/$(strip $(lastword $(MAKEFILE_LIST)))
else
  makefile_path := $(lastword $(MAKEFILE_LIST))
endif
topdir := $(strip $(patsubst %/, %, $(dir $(makefile_path))))

# Machine-specific settings: ../include.mk at the top of the checkout, a gitignored file (usually a
# symlink to a file shared by several projects), read if present (see CONTRIBUTING.md). Variables used from it:
#   CODEQL    - the CodeQL command for 'make codeql' (default: codeql on the PATH)
#   DOWNLOADS - folder where the documentation targets put and read the PDFs they build (default: ~/Desktop)
-include $(topdir)/../include.mk

# OPENJML: for 'make openjml', stop on a configuration that cannot work (#1148). This runs before Init.gmk,
# which would otherwise first run the configured (possibly missing) tools. Not repeated when make restarts.
ifeq ($(filter openjml, $(MAKECMDGOALS))$(MAKE_RESTARTS), openjml)
  ifneq ($(shell $(topdir)/../tools/check-toolchain $(topdir) >&2 || echo failed), )
    $(error Fix the configuration problem reported above)
  endif
endif

# ... and then we can include the real makefile
include $(topdir)/make/Init.gmk

#### OpenJML-specific build targets

.PHONY: release clean-jml clean-release version version-info tutorial annotation post \
        openjml-lsp openjml-ui userguide-examples update-docs check-common-latex push-docs \
        trial release-test openjml smt git-hooks codeql

## This Makefile assumes that the OpenJML, JMLAnnotations, Specs, openjml.github.io, OpenJML_Demo, Solvers
## repos are cloned into sibling folders under one common folder
## I expect this Makefile and auxiliary scripts to fail if there are spaces in folder and file paths

## A temporary folder (relative to the location of the Makefile) used to stage materials in assembling a release
## May not contain whitespace
TEMP=release-temp

## A temporary folder (relative to the location of the Makefile) used to stage materials in assembling jmlruntime.jar
## Must be a simple name, not a multi-segment path, and not contain whitespace
TEMPLIB=templib

## Relative path to the tutorial source files
TUT=../../openjml.github.io/tutorial

## A permanent folder that holds auxiliary material to be included in a release
RELFILES=release-files

## The built JDK bin tools (jar, java, javac) from the most recent build target
BUILDJDK := $(firstword $(wildcard $(topdir)/build/*/jdk))
## Use the installed jar from PATH (the same one alongside javac)
JAR      := jar

## The zip tool used to assemble the release archive; override on the command line if needed
ZIPCMD := zip
## Longest entry allowed in the release zip (now 163). On Windows an install folder can be at most
## 258 minus this many characters long (MAX_PATH, #1021), so the build fails if an entry gets longer.
MAX_ZIP_ENTRY := 175

## OS/arch suffix for the Solvers subdirectory (e.g. Solvers-macos).
## Computed by os-name.sh — keep in sync with Utils.identifyOS in Java
## and with the actual folder names in the sibling Solvers/ repository.
OS_NAME := $(shell $(topdir)/os-name.sh)

## Used in both the github build.yml action and the development environment

## Builds a full release. Modify (and commit) ../version.txt to set the version number that will be builtin to the release
## Note that the openjml.zip file produced by a release is specific to a particular machine architecture
## The created release zip is in $TEMP (./release-temp)
release: .FORCE
	$(MAKE) version-info
	$(MAKE) annotation
	$(MAKE) openjml
	$(MAKE) jmlruntime.jar
	$(MAKE) tutorial
	$(MAKE) post

clean-jml:
	rm -rf release-temp temp-release "temp space" $(TEMPLIB) jmlruntime.jar $(USERGUIDE)
	$(MAKE) -C ../OpenJMLTest clean
	$(MAKE) -C ../OpenJMLlsp clean
	# FIXME - OpenJMLUI has no Makefile, so its clean always fails; restore when it has one
	# $(MAKE) -C ../OpenJMLUI clean
	$(MAKE) -C ../OpenJMLGUITests clean

## The options of the existing configuration, which clean-release reconfigures with (e.g. --with-xcode-path);
## override with 'CONFIGURE_ARGS=... make clean-release'
ifeq ($(origin CONFIGURE_ARGS), undefined)
  CONFIGURE_ARGS := $(shell sed -n 's/^CONFIGURE_COMMAND_LINE:=//p' $(firstword $(wildcard $(topdir)/build/*/spec.gmk)) /dev/null)
endif

## Cleans and makes release
## (clean-jml separately and rm -rf build: clean and dist-clean fail for a configuration whose tools no longer exist)
clean-release:
	-$(MAKE) clean-jml
	-$(MAKE) clean dist-clean
	rm -rf build
	rm -rf $(makefile_path)/html
	rm -rf $(TEMP)
	rm -rf src/java.base/share/classes/org/jmlspecs/annotation
	rm -rf $(RELFILES)/tutorial
	./configure $(CONFIGURE_ARGS)
	$(MAKE) release

## Creates/updates the version.properties source file from ../version.txt
version: .FORCE
	@ ./version.sh


## Creates the version-info.txt file, containing the public version number (from ../version.txt) and the commit shas
## of the commit points compiled into the release.
version-info: .FORCE
	@ if [ ! -e ../version.txt ]; then echo "No version.txt file"; exit 1; else echo "Building version" `cat ../version.txt`; fi
	@ $(MAKE) version > /dev/null
	@ cat ../version.txt > version-info.txt
	@ echo "OpenJML" `git rev-parse HEAD` >> version-info.txt
	@ (cd ../../Specs; echo "Specs" `git rev-parse HEAD`) >> version-info.txt
	@ (cd ../../JMLAnnotations; echo JMLAnnotations `git rev-parse HEAD` ) >> version-info.txt
	@ (cd ../../Solvers; echo Solvers `git rev-parse HEAD` ) >> version-info.txt
	@ (cd ../../openjml.github.io; echo openjml.github.io `git rev-parse HEAD` ) >> version-info.txt
	@ cat version-info.txt
	@ mv version-info.txt $(RELFILES)

## Updates the tutorial files into the repo
tutorial: .FORCE
	rm -rf $(RELFILES)/tutorial
	mkdir $(RELFILES)/tutorial
	cp -pR $(TUT)/*.java $(TUT)/*.out $(RELFILES)/tutorial

## Copies current annotation files into the development code
annotation: .FORCE
	cp -pR ../../JMLAnnotations/src/org  src/java.base/share/classes

## Assembles all the components of a release into an openjml.zip file for the host OS. Presumes a build has been successful.
## (Could delete $(TEMP) when finished, but we don't to make it easier to check the contents of the result
post: .FORCE
	echo "Assembling release"
	rm -rf $(TEMP)
	mkdir $(TEMP)
	cp -pRL jmlruntime.jar $(TEMP)
	(cd $(TEMP); rm -rf `find . -name .DS_Store`)
	uname
	uname -m
	cp -pR ../../Specs/specs $(TEMP)
	cp -pR $(RELFILES)/* $(TEMP)
	cp setup-exports setup-vars setup-jvm openjml openjml-* os-name.sh $(TEMP)
	cp -pR libs $(TEMP)
	cp setup-exports.bat setup-vars.bat openjml.bat openjml-*.bat $(TEMP)
	$(MAKE) openjml-lsp
	chmod ugo+x $(TEMP)/openjml $(TEMP)/openjml-* $(TEMP)/install-vscode-extension $(TEMP)/os-name.sh
	(cd $(TEMP); $(ZIPCMD) -qr ./openjml.zip * )
	## The release contains the exploded JDK image, which jlink does not make, so its jdk/release file lacks the
	## JAVA_VERSION key that jlink adds; tools such as maven-surefire need it to identify the JVM (#1012)
	f=$$(echo build/*release/jdk/release); \
	  if ! grep -q '^JAVA_VERSION=' "$$f"; then \
	    v=$$(sed -n 's/^JAVA_RUNTIME_VERSION="\([0-9.]*\).*/\1/p' "$$f"); \
	    echo "JAVA_VERSION=\"$$v\"" >> "$$f"; \
	  fi
	## The following append directly to the archive from their source locations, avoiding
	## a time-consuming copy into $(TEMP). zip appends new entries without recopying
	## existing compressed data — only the new entries and the central directory are written.
	(cd $$(echo build/*release) && $(ZIPCMD) -qr $(topdir)/$(TEMP)/openjml.zip jdk -x '*.DS_Store')
	(cd ../../Solvers && $(ZIPCMD) -qr $(topdir)/$(TEMP)/openjml.zip Solvers-$(OS_NAME) -x '*.DS_Store')
	@ m=$$(unzip -Z1 $(TEMP)/openjml.zip | awk '{ if (length($$0) > m) m = length($$0) } END { print m }'); \
	  echo "Longest release entry: $$m characters; on Windows, install in a folder of at most $$((258 - m)) characters"; \
	  if [ "$$m" -gt $(MAX_ZIP_ENTRY) ]; then \
	    echo "ERROR: a release entry is longer than MAX_ZIP_ENTRY ($(MAX_ZIP_ENTRY)); see #1021"; exit 1; fi

openjml-lsp:
	$(MAKE) -C ../OpenJMLlsp release
	cp -pR ../OpenJMLlsp/release-stage/. $(TEMP)

openjml-ui:
	../OpenJMLUI/release.sh --version `cat ../version.txt` --overwrite


USERGUIDE=tempUserGuide
REFMANID=5ceee26404c2854a1590029f
USERGUIDEID=620c2512d552cc226f5f4c94
ZIPNAME=userguide-examples.zip
## Creates a zip file of the user guide examples
userguide-examples:
	@ ( rm -rf $(USERGUIDE); mkdir -p ${USERGUIDE}; cd ${USERGUIDE}; git clone https://git@git.overleaf.com/${USERGUIDEID} ; )
	@ if [ -e ${USERGUIDE}/${USERGUIDEID}/examples ] ; then \
	        (cd ${USERGUIDE}/${USERGUIDEID}; $(ZIPCMD) -rq $(ZIPNAME) installLocation test-userguide-examples examples; mv ${ZIPNAME} ../../../../openjml.github.io/examples ); \
	        rm -rf ${USERGUIDE}; ls -la ../../openjml.github.io/examples/${ZIPNAME}; \
	else echo Userguide examples are not available; fi

TEMPDOCS=tempDocs
# Mac-specific path; adjust for other platforms
DOWNLOADS ?= $(HOME)/Desktop
## Pulls the JML reference manual and the OpenJML User Guide LaTeX sources from Overleaf and then builds the pdfs locally (not using Overleaf to build)
## Requires a local installation of pdflatex
## Ends with a non-blocking check that the LaTeX files common to the two documents are identical
update-docs:
	rm -rf ${DOWNLOADS}/OpenJMLUserGuide.pdf ${DOWNLOADS}/JML_Reference_Manual.pdf
	$(MAKE) userguide-examples
	@ ( rm -rf $(TEMPDOCS); mkdir -p ${TEMPDOCS}; cd ${TEMPDOCS}; git clone https://git@git.overleaf.com/${REFMANID} ; cd ${REFMANID}; pdflatex JMLReferenceManual.tex --interaction batchmode ; bibtex JMLReferenceManual ; pdflatex JMLReferenceManual.tex --interaction batchmode; pdflatex JMLReferenceManual.tex --interaction batchmode ; mv *.pdf ${DOWNLOADS}/JML_Reference_Manual.pdf; )
	@ ( cd ${TEMPDOCS}; git clone https://git@git.overleaf.com/${USERGUIDEID} ; cd ${USERGUIDEID} ; pdflatex OpenJMLUserGuide.tex --interaction batchmode; bibtex OpenJMLUserGuide; pdflatex OpenJMLUserGuide.tex --interaction batchmode ; pdflatex OpenJMLUserGuide.tex --interaction batchmode ; mv *.pdf ${DOWNLOADS}; )
	cp "${DOWNLOADS}/OpenJMLUserGuide.pdf" ../../openjml.github.io/documentation
	cp "${DOWNLOADS}/OpenJMLUserGuide.pdf" "$(RELFILES)"
	cp "${DOWNLOADS}/JML_Reference_Manual.pdf" ../../openjml.github.io/documentation
	cp "${DOWNLOADS}/JML_Reference_Manual.pdf" "$(RELFILES)"
	cp ../OpenJMLUI/html/JMLHelp.html ../../openjml.github.io/documentation
	-@ $(MAKE) --no-print-directory check-common-latex
	rm -rf $(TEMPDOCS)

## LaTeX files that must be the same in the JML reference manual and the OpenJML User Guide
COMMONLATEX = jml-grammar.tex jml-listings.tex jmlbookdefinitions.tex jmlbookpackages.tex
## The folders to compare; the defaults are the clones made (and then deleted) by update-docs,
## so set these to run check-common-latex by itself
REFMANDIR ?= $(TEMPDOCS)/$(REFMANID)
USERGUIDEDIR ?= $(TEMPDOCS)/$(USERGUIDEID)
## Fails if any of the common LaTeX files differ or are missing
check-common-latex:
	@ X=0; for f in $(COMMONLATEX); do \
	    cmp "$(REFMANDIR)/$$f" "$(USERGUIDEDIR)/$$f" || { X=1; echo "ERROR: $$f must be the same in the JML reference manual and the OpenJML User Guide"; }; \
	  done; \
	  if [ $$X = 0 ]; then echo "The LaTeX files common to the two manuals are identical"; fi; exit $$X

## Commits and pushes the builds produced by `update-docs` to openjml.github.io
## (Does not commit them to the current branch of OpenJMLsrc)
push-docs:
	( cd ../../openjml.github.io; git pull; git add documentation/JMLHelp.html documentation/OpenJMLUserGuide.pdf documentation/JML_Reference_Manual.pdf examples/${ZIPNAME} ; git commit -m "Updating docs"; git push )

## Smoke test of a newly constructed release
trial: .FORCE
	$(TEMP)/openjml --version
	$(TEMP)/openjml --esc --progress $(TEMP)/demos/Max.java

## Tests the most recently created release (release-temp/openjml.zip)
release-test: .FORCE
	@ echo Running release tests on newly created trial release
	@ ZIPARCHIVE="$(topdir)/$(TEMP)/openjml.zip" "$(topdir)/../OpenJMLTest/releaseTests/runtests"
	@ "$(topdir)/../OpenJMLTest/scripttests/launcher-jdk-test"
	@ "$(topdir)/../OpenJMLTest/scripttests/plain-javac-test" "$(topdir)/temp-release/jdk/bin"
	@ "$(topdir)/../OpenJMLTest/scripttests/install-vscode-test"
	@ "$(topdir)/../OpenJMLTest/scripttests/setup-jvm-test"
	@ "$(topdir)/../OpenJMLTest/scripttests/coverage-space-test"
	@ "$(topdir)/../OpenJMLTest/scripttests/jacoco-marker-test"
	@ "$(topdir)/../OpenJMLTest/scripttests/space-path-test" "$(topdir)/$(TEMP)/openjml.zip" "$(topdir)/temp space/oj (1)"
	@ if grep -qi microsoft /proc/version 2>/dev/null; then echo "lsp-smoke: skipped under WSL (runtests.ps1 runs it natively)"; \
	  elif ! command -v node > /dev/null; then echo "lsp-smoke: skipped, no node"; \
	  else node "$(topdir)/../OpenJMLTest/scripttests/lsp-smoke.js" "$(topdir)/temp-release/openjml-lsp"; fi

## Development build targets

## Builds the openjml executable (without updating version, annotation and tutorial files)
## NOJML= disables JML during the build of OpenJML itself (since the openjml executable is the javac executable)
## The configuration is checked near the top of this file (#1148)
openjml: git-hooks .FORCE
	NOJML= $(MAKE)

## CodeQL's security and code-quality queries on OpenJML's own code, run locally (see ../tools/codeql-local);
## needs the CodeQL CLI on the PATH or CODEQL=<path to codeql>
CODEQL ?= codeql
codeql: .FORCE
	CODEQL="$(CODEQL)" $(topdir)/../tools/codeql-local

## Points git at the repo's hooks (tools/git-hooks) unless the clone already uses other hooks
git-hooks:
	@h=$$(git config core.hooksPath 2>/dev/null); \
	case "$$h" in ""|*.git/hooks) git config core.hooksPath tools/git-hooks 2>/dev/null \
	    && echo "Set git core.hooksPath to tools/git-hooks" || true ;; esac

## Updates jSMTLIB.jar in libs/ from the jSMTLIB repo
## The repo must be cloned locally and resident at ../../../jSMTLIB or ../../jSMTLIB relative to this Makefile
## This action is rarely needed
smt:
	if [ -e $(topdir)/../../../jSMTLIB/SMT ]; then \
	    cp -p $(topdir)/../../../jSMTLIB/SMT/jSMTLIB.jar libs/jSMTLIB.jar ; \
	elif [ -e $(topdir)/../../jSMTLIB/SMT ]; then \
	    cp -p $(topdir)/../../jSMTLIB/SMT/jSMTLIB.jar libs/jSMTLIB.jar ; \
	else \
	    echo "No jSMTLIB.jar copied"; \
	fi

## Builds the jmlruntime.jar, which holds classes needed for running rac
jmlruntime.jar: .FORCE
	@rm -rf $(TEMPLIB)
	@mkdir $(TEMPLIB)
	@mkdir -p $(TEMPLIB)/org/jmlspecs/runtime
	@mkdir -p $(TEMPLIB)/org/jmlspecs/annotation
	@cp build/*/jdk/modules/java.base/org/jmlspecs/runtime/*.class $(TEMPLIB)/org/jmlspecs/runtime
	@ ## RAC code uses the JML math types (bigint, real, ...) in org.jmlspecs.lang (#1165)
	@cp -R build/*/jdk/modules/java.base/org/jmlspecs/lang $(TEMPLIB)/org/jmlspecs/
	@ ## Annotations are generally not needed at runtime, but they are included just in case one is executed in the future
	@cp build/*/jdk/modules/java.base/org/jmlspecs/annotation/*.class $(TEMPLIB)/org/jmlspecs/annotation
	@touch $(TEMPLIB)/JMLRUNTIME_MARKER
	@## jmlruntime.jar has bin-runtime, org.jmlspecs.lang, the annotations, and the marker file JMLRUNTIME_MARKER
	@## If Java is incorrectly setup, the jar command fails - so we check it this first time
	@(cd $(TEMPLIB); $(JAR) -cf ../jmlruntime.jar . ) || exit 1
	@rm -rf $(TEMPLIB)
	@echo "   " jmlruntime.jar created

