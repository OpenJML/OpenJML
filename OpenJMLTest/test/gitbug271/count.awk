# Reads --show=bb output. For each method, reports the mentions of THIS != null (only the
# prologue's 'assume THIS != null' should remain), which spec-case preconditions Pre_N guard a branch
# (none for a single spec case, whose precondition is assumed, nor for one that is always false), and
# whether its branch points ('goto' with two targets) are within the limit given in 'limits' (the
# counts when #271 was fixed; before the fix they were A() 10, bad() 12, m() 37, n() 7).
FNR == NR { limit[$1] = $2; next }
/^BasicBlock2 FORM of / { report(); m = $4; b = 0; t = 0; split("", p); next }
m && /^ *goto [^,]*, / { b++ }
m && /`THIS != null/ { t++ }
m && /assume BranchThen Pre_/ { match($0, /Pre_[0-9]+/); p[substr($0, RSTART, RLENGTH)] = 1 }
END { report() }
function report() {
    if (!m) return
    g = ""
    for (k in p) g = g " " k
    n = split(g, ks, " ")
    g = ""
    for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (ks[j] < ks[i]) { x = ks[i]; ks[i] = ks[j]; ks[j] = x }
    for (i = 1; i <= n; i++) g = g ks[i] " "
    print m, "THIS != null:", t, "Pre_N guards:", (g == "" ? "none " : g) "branches:", (b <= limit[m] ? "within limit" : b " > " limit[m])
}
