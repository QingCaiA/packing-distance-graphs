# From bounded strips to infinitely many distance graphs

All theorem names below are in namespace `Pack`. [Audit.lean](Audit.lean) prints their types and dependencies. The signed vertical coordinate is essential. Reversing it changes the sign of the shift.

## 1. Start with walks

[Graph.lean](Graph.lean) defines `D` on all integers. A walk of length zero starts and ends at the same vertex. The other constructor prepends any allowed edge. In `Packs P k t`, a single function on **all** integers must work for every pair of distinct vertices of equal color and for **every** finite walk between them. The label must be below the walk length. Taking a shortest walk gives the graph-distance formulation. Conversely, every walk has length at least the distance. No injectivity, surjectivity onto the palette or restriction to short test walks is assumed.

The descent map is $(x,y)\mapsto kx+ty$. Suppose the grid coloring $F$ separates equal colors in Manhattan distance and satisfies

$$F(x+t,y)=F(x,y+k).$$

For coprime $k,t$, choose integers $a,b$ with $ak+bt=1$ and color $i$ by $F(ai,bi)$. The helical identity makes this equal to $F(x,y)$ for every preimage of $i$. Each walk lifts step by step from a chosen preimage, with endpoint displacement at most its length. Distinct endpoints stay distinct. These are the ingredients of `descend`. For a positive dilation $d$, `scale` uses integer division by $d$ and also tracks the endpoint remainder of the lifted walk.

## 2. Keep a common boundary

In [Strips.lean](Strips.lean) and [Join.lean](Join.lean), let $b$ be a boundary coloring, $L$ the overlap length and $P$ the palette size. A witness of `Link P L b w s` is a packing strip on $0\le x<w+L$, with $y$ ranging over all integers. At each $0\le x<L$ the two windows read

$$f(x,y)=b(x,y),\qquad f(w+x,y)=b(x,y+s).$$

**Composition.** To follow $(u,s)$ by $(v,r)$, use the first strip up to column $u-1$, then read the second at $(x-u,y+s)$. On the entire overlap both definitions agree. Pairs covered by either input strip are safe. A pair missing from both tests must span more than $L$ columns. Its left endpoint has a label at most $P$, so $P\le L$ suffices even if the second strip uses a larger palette $Q\ge P$. See `Band.splice_left`, `Band.join`, `Link.add`, and `chain`.

**Closing.** [Close.lean](Close.lean) uses

$$F(x,y)=f(x\bmod w,\ y+\lfloor x/w\rfloor k).$$

In `Band.close`, require $w>0$, $P\le w$, shift $k$, coprimality, and labels at most $L$ in the first $P$ columns. Translate a potentially conflicting pair so the left point is in the first period. If the horizontal gap exceeds $P$ the pair is safe. Otherwise the right point can cross at most one seam. Up to the end of the overlap the strip test applies. Beyond the overlap, the wrapped right point is among the first $P$ columns and its label is too small to bridge the gap. For $P\le L$ the extra condition holds automatically (`Link.close`).

**Exceptional last strip.** In `exceptional`, an ordinary block of positive width $w\ge Q$ and palette $P\le\min(L,Q)$ supplies the protected front. A final block of width $v$, shift zero and palette $Q$ can then be added and closed when $\gcd(k,w+v)=1$. This explains why a 24-column overlap works even in the 26-color construction.

## 3. Exactly when do residues suffice?

[Coverage.lean](Coverage.lean), `coverage_iff`. Fix $P\le L$, a boundary with positive vertical period $H$ and a zero-shift link of positive width $D$. Pick any set of desired width and shift residues modulo $(D,H)$. The following statements are equivalent.

* Beyond some width, every width and integer shift with desired residues has a link.
* For each desired residue pair there is at least one link representing it.

For necessity take a sufficiently large representative. For sufficiency choose a finite bound on the representative widths. The zero-shift link pads by multiples of $D$ (`pump`), and a multiple of $H$ in the shift does not change the boundary (`Period.reduce`, `Link.shift`). More precisely, a representative of width $w$ serves target $u$ of the same residue as soon as $w<u+D$ (`extend`). This is a criterion for the specified boundary. It gives no obstruction to colorings using other boundaries and imposes no a priori bound on the search for representatives.

## 4. Concrete certificates

In [Cert.lean](Cert.lean) a list of columns stores a strip of vertical period $H$. `check_sound` proves label bounds and separation for **unbounded** vertical coordinates. The checker requires each color to be smaller than $H$, packs three vertical copies into bit masks and tests only horizontal offsets up to the color. It excludes the tested site itself. `match_sound` lifts window comparisons to every integer row. [Seed.lean](Seed.lean) combines the checks in `of_checks`. All underlying Boolean equalities are kernel computations.

The boundary is the 24-by-24 pattern of [Soukal and Holub](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1n17/pdf/#page=2), using printed rows as columns. `basic` and `spacer18` certify width 24 and shift 0. The following table lists the other (net width, signed shift) certificates in file order. The stated palettes are upper bounds.

| Files | Colors | Pairs |
|---|---:|---|
| TileA–TileH | 19 | (77,9), (53,−11), (59,7), (61,5), (65,−11), (65,1), (73,−7), (73,9) |
| TileU, TileV | 18 | (77,1), (77,−11) |
| TileI–TileP | 18 | (107,7), (109,5), (113,−11), (113,1), (117,−3), (121,−7), (121,5), (121,9) |
| [TileX](TileX.lean) | 21 | (49,−1) |
| [Transition](Transition.lean) | 26 | (73,0), using vertical period 48 and the doubled boundary |

The interiors were found by randomized local search with fixed ends, displacing conflicting vertices and penalizing recent moves. The arrays are the reproducible mathematical witnesses. The search did not certify infeasibility at smaller palettes.

## 5. Read the residue tables

The tables contain actual words in certified pairs. Their checks include membership, nonemptiness, residues and width limits. They make no shortest-word claim.

| File and check | Targets $(u,r)$ | Certified width at most | Sufficient $u$ |
|---|---|---:|---:|
| [Routes](Routes.lean), `routes_ok` | $r\equiv u\pmod 4$, 24 × 6 entries | 313 | 290 |
| [Congruences](Congruences.lean), `oddRoutes_ok` | odd $u$, $r\equiv 5u\pmod{12}$, 12 × 2 | 307 | 284 |
| [Main](Main.lean), `allOddRoutes_ok` | odd $u$, $r\equiv u\pmod 4$, 12 × 6 | 549 | 526 |

The resulting links are `aligned`, `family18` and `aligned18`. For odd $k,t$ choose shift $k$ or $-k$ and reflect the entire strip when necessary (`Link.mirror`). This gives `odd_odd`, `congruent18` under its stated extra congruence, and `odd18`. The length-specific `slope18` also works for any coprime pair admitting $n>0$ with $77n\le t$, $t\equiv77n\pmod{24}$ and $k\equiv\pm n\pmod{12}$. In `twoChoice`, repeating TileU or replacing one copy by TileV gives the two shifts needed modulo 24.

For opposite parity, reserve the final 73 columns of net width for `parityBreak`. If $k$ is odd and $t$ even the remaining width is odd, so the 19-color table and a possible reflection suffice (`odd_even`). In general `equalParity` gives a 21-color ordinary link for width at least 339 and matching parity, inserting TileX when the residues differ by 2 modulo 4. Thus `opposite` applies at $t\ge412$, including `even_odd`. All conclusions about the distance graphs require coprimality before using `scale`.
