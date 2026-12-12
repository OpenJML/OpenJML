package org.jmlspecs.openjml.esc;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;

import org.jmlspecs.openjml.JmlTree.JmlStatementExpr;

import com.sun.tools.javac.tree.JCTree.JCStatement;

/** Locates a method's feasibility checks in its basic-block program, so that the checks can be made in block
 *  order and a check that every path reaches only through an infeasible check need not be made (#1271).
 *  The program is acyclic. */
final class FeasibilityPaths {

    /** An occurrence of a check: its block's reverse-postorder index and its statement index in the block */
    private record Site(int block, int stat) {
    }

    private static final Comparator<Site> SITE_ORDER = Comparator.comparingInt(Site::block).thenComparingInt(Site::stat);

    /** The predecessors of each block, by reverse-postorder index (only blocks reachable from the start) */
    private final int[][] preds;

    /** The occurrences of each check, by check number */
    private final Map<Integer, List<Site>> sites = new HashMap<>();

    FeasibilityPaths(BasicProgram program) {
        List<BasicProgram.BasicBlock> post = postorder(program.startBlock());
        int n = post.size();
        Map<BasicProgram.BasicBlock, Integer> rpo = new IdentityHashMap<>();
        for (int i = 0; i < n; i++) {
            rpo.put(post.get(n - 1 - i), i);
        }
        preds = new int[n][];
        for (int b = 0; b < n; b++) {
            preds[b] = post.get(n - 1 - b).preceders().stream().map(rpo::get)
                    .filter(java.util.Objects::nonNull).mapToInt(Integer::intValue).toArray();
        }
        for (BasicProgram.BasicBlock block : post) {
            int b = rpo.get(block);
            int k = 0;
            for (JCStatement st : block.statements()) {
                if (st instanceof JmlStatementExpr s && s.label == Label.FEASIBILITY_CHECK) {
                    sites.computeIfAbsent(s.associatedPos, x -> new ArrayList<>()).add(new Site(b, k));
                }
                k++;
            }
        }
    }

    /** The blocks reachable from start, in postorder */
    private static List<BasicProgram.BasicBlock> postorder(BasicProgram.BasicBlock start) {
        record Frame(BasicProgram.BasicBlock block, int next) {
        }
        List<BasicProgram.BasicBlock> out = new ArrayList<>();
        Map<BasicProgram.BasicBlock, Boolean> visited = new IdentityHashMap<>();
        ArrayDeque<Frame> stack = new ArrayDeque<>(); // iterative, since a method's program can be deep
        visited.put(start, true);
        stack.push(new Frame(start, 0));
        while (!stack.isEmpty()) {
            Frame f = stack.pop();
            List<BasicProgram.BasicBlock> fs = f.block().followers();
            if (f.next() < fs.size()) {
                stack.push(new Frame(f.block(), f.next() + 1));
                BasicProgram.BasicBlock c = fs.get(f.next());
                if (visited.put(c, true) == null) stack.push(new Frame(c, 0));
            } else {
                out.add(f.block());
            }
        }
        return out;
    }

    /** The checks sorted by their first occurrence in reverse postorder, so a check on every path to another
     *  comes before it; checks not in the program keep their relative order, at the end */
    List<JmlStatementExpr> order(Collection<JmlStatementExpr> checks) {
        Site none = new Site(Integer.MAX_VALUE, 0);
        List<JmlStatementExpr> out = new ArrayList<>(checks);
        out.sort(Comparator.comparing(c -> sites.getOrDefault(c.associatedPos, List.of(none)).stream()
                .min(SITE_ORDER).get(), SITE_ORDER));
        return out;
    }

    /** The checks found infeasible so far */
    private final List<Integer> infeasible = new ArrayList<>();

    /** For each block, whether every path to its start passes an infeasible check; null when not yet computed */
    private boolean[] deadAtEntry;

    /** Records that a check is infeasible */
    void addInfeasible(int check) {
        infeasible.add(check);
        deadAtEntry = null;
    }

    /** Whether every path to every occurrence of the check passes a check found infeasible */
    boolean isDead(int check) {
        List<Site> ss = sites.get(check);
        if (ss == null || infeasible.isEmpty()) return false;
        if (deadAtEntry == null) computeDead();
        for (Site s : ss) {
            if (!deadAtEntry[s.block()] && !infeasibleBefore(s.block(), s.stat())) return false;
        }
        return true;
    }

    private boolean infeasibleBefore(int block, int stat) {
        for (int k : infeasible) {
            for (Site q : sites.getOrDefault(k, List.of())) {
                if (q.block() == block && q.stat() < stat) return true;
            }
        }
        return false;
    }

    private void computeDead() {
        int n = preds.length;
        deadAtEntry = new boolean[n];
        for (int b = 1; b < n; b++) { // predecessors come first in reverse postorder
            boolean dead = preds[b].length > 0;
            for (int p : preds[b]) {
                if (!deadAtEntry[p] && !infeasibleBefore(p, Integer.MAX_VALUE)) {
                    dead = false;
                    break;
                }
            }
            deadAtEntry[b] = dead;
        }
    }
}
