"""Return pivot columns and a kernel basis over the ternary field."""


def kernel(rows):
    a = [list(x) for x in rows]
    m = len(a)
    n = len(a[0])
    piv = []
    for j in range(n):
        k = len(piv)
        r = next((r for r in range(k, m) if a[r][j] % 3), None)
        if r is None:
            continue
        a[r], a[k] = a[k], a[r]
        a[k] = [v * a[k][j] % 3 for v in a[k]]
        for l in range(m):
            if l != k:
                a[l] = [(u - a[l][j] * v) % 3 for u, v in zip(a[l], a[k])]
        piv.append(j)
    free = []
    for j in range(n):
        if j in piv:
            continue
        v = [0] * n
        v[j] = 1
        for i, ii in enumerate(piv):
            v[ii] = (-a[i][j]) % 3
        free.append(v)
    return piv, free
