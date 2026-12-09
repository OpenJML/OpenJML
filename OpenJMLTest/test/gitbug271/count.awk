# Reads --show=bb output. For each method, reports the mentions of THIS != null (only the
# prologue's 'assume THIS != null' should remain), whether any branch is guarded by a spec case's
# precondition Pre_N (not when there is a single spec case, whose precondition is assumed), and
# whether its branch points ('goto' with two targets) are within the limit given in 'limits' (the
# counts when #271 was fixed; before the fix they were A() 10, bad() 12, m() 37, n() 7).
FNR == NR { limit[$1] = $2; next }
/^BasicBlock2 FORM of / { report(); m = $4; b = 0; t = 0; p = 0; next }
m && /^ *goto [^,]*, / { b++ }
m && /`THIS != null/ { t++ }
m && /assume BranchThen Pre_/ { p++ }
END { report() }
function report() {
    if (!m) return
    print m, "THIS != null:", t, "Pre_N guards:", (p ? "yes" : "no"), "branches:", (b <= limit[m] ? "within limit" : b " > " limit[m])
}
