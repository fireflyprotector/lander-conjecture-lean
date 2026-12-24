# A counterexample to Lander's conjecture

Lean 4 formalization showing that Lander's conjecture on abelian difference sets is false.

## The result

A $k$-element subset $D$ of an abelian group $G$ of order $v$, written additively, is a
$(v,k,\lambda)$ *difference set* if $|D\cap(D+g)|=\lambda$ for every $g\ne0$; its *order* is
$n=k-\lambda$. Lander conjectured (*Symmetric Designs: An Algebraic Approach*, Cambridge University
Press, 1983, p. 224) that if an abelian group of order $v$ contains a difference set of order $n$,
with $1<k<v/2$, and a prime $p$ divides both $v$ and $n$, then the Sylow $p$-subgroup of the group is
noncyclic.

This repository proves that $G=C_9\times C_8^3\times C_2^5$ contains a $(147456,73536,36672)$
difference set. This is a Hadamard difference set, with parameters $(4u^2,2u^2-u,u^2-u)$ for
$u=192$. Both $|G|=2^{14}\cdot3^2$ and $n=192^2$ are divisible by $3$, while the Sylow $3$-subgroup
$C_9$ is cyclic, so Lander's conjecture is false. Moreover, for all $r,s\ge0$ the group
$C_9\times C_8^3\times C_4^r\times C_2^{5+2s}$ contains a Hadamard difference set with
$u=192\cdot2^{r+s}$. This answers Question 6.8 of Feng, Leung, Schmidt and Smith (*Hadamard
difference sets related to Lander's conjecture*, J. Algebra 403 (2014), 29–47) affirmatively for
every $a\ge7$: there is an abelian group $H$ of order $2^{2a}$ such that $C_9\times H$ contains a
Hadamard difference set.

The paper is Qiyuan (Alex) Gu, *A counterexample to Lander's conjecture on abelian difference sets*,
[doi:10.5281/zenodo.25230721](https://doi.org/10.5281/zenodo.25230721). All nine of its numbered
theorems, corollaries, lemmas and propositions are stated and proved here.

## Statements

[`Challenge.lean`](Challenge.lean) imports only Mathlib. It contains the definitions used in the
statements and the following nine theorems.

| Paper | Declaration | Statement |
|---|---|---|
| Theorem 1.3 | `Lander.thm_main` | $C_9\times C_8^3\times C_2^5$ contains a $(147456,73536,36672)$ difference set, and `LanderConjecture` is false |
| Corollary 1.4 | `Lander.cor_family` | for all $r,s\ge0$, $C_9\times C_8^3\times C_4^r\times C_2^{5+2s}$ contains a Hadamard difference set with $u=192\cdot2^{r+s}$; and `FLSSQuestion a` holds for every $a\ge7$ |
| Lemma 2.1 | `Lander.lem_sum` | if $E_\nu Y_\nu Y_\nu^*=9E_\nu$ for every character $\nu$ of $A$, $\operatorname{aug}Y_0=3$ and every coefficient of $F=\sum_\nu E_\nu Y_\nu$ is $2$ or $-2$, then the positions of the negative coefficients of $F$ form a Hadamard difference set with $u=192$ |
| Lemma 2.2 | `Lander.lem_identities` | $Y=\varepsilon[g]T+\delta[h](3-T)$ with $\varepsilon,\delta=\pm1$, and $Y=[g](-1+2[z]+2[3z])$ with $\nu(4z)=-1$, satisfy $E_\nu YY^*=9E_\nu$ |
| Proposition 3.2 | `Lander.prop_partition` | triples assigned characters as in (5) and (6), and pairs at the marked points, satisfying (i)–(iii), with the principal character in (6) with $\varepsilon=1$, give a Hadamard difference set with $u=192$ in $G$ |
| Lemma 4.1 | `Lander.lem_planes` | for distinct nonzero $v_1,v_2,v_3\in V$ and $d\notin\{0,v_1,v_2,v_3\}$, each affine plane $\{\tau:\tau\cdot d=i\}$ can be ordered as $\tau_0,\dots,\tau_3$ with $\sum_k\tau_k=0$ and $\tau_k\cdot v_k=1$ for $k=1,2,3$ |
| Lemma 4.2 | `Lander.lem_slopes` | for each $j$, the $42$ points $\langle w,wp\rangle$ ($w\in\mathbb F_8^*$, $p\ne0,1$) can be partitioned into pairs, three about each $P_j(c)$, with three distinct directions at each $P_j(c)$ |
| Lemma 4.3 | `Lander.lem_fibers` | for $t\in\{2,5,8\}$, if each $v\in R$ occurs four times among the directions assigned to the marked points at $t$, pairs with these centres and directions partition the $48$ remaining points at $t$ |
| Lemma 4.4 | `Lander.lem_interchange` | the characters of $R\times V$ can be assigned bijectively to the pairs at $t=5,8$ so that (i) and (ii) of Proposition 3.2 hold on these two copies of $U$ |

The definitions:

- `IsDifferenceSet D v k lam` says $|G|=v$, $|D|=k$ and $|D\cap(D+g)|=\lambda$ for every $g\ne0$;
  `IsHadamardDifferenceSet D u` is the case $(4u^2,2u^2-u,u^2-u)$.
- `LanderConjecture` says: for every finite abelian group $G$, every $(v,k,\lambda)$ difference set
  in $G$ with $1<k$ and $2k<v$, and every prime $p$ dividing $v$ and $k-\lambda$, no Sylow
  $p$-subgroup of $G$ is cyclic. Sylow subgroups are taken in `Multiplicative G`, since Mathlib's
  Sylow subgroups are multiplicative.
- `FLSSQuestion a` says that some abelian group $H$ of order $2^{2a}$ has a Hadamard difference set
  in $C_9\times H$.
- `GGroup` is `ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)`. The group ring $\mathbb Z[G]$ is
  `AddMonoidAlgebra ℤ GGroup`, with the involution $[x]^*=[-x]$ (`invol`) and `aug` the sum of the
  coefficients. $A=H[2]$ is the kernel of multiplication by $2$ on $H=C_8^3\times\mathbb F_2^5$, its
  characters are `AddChar A ℤˣ`, `E ν` is $\sum_{a\in A}\nu(a)[a]$ and `T` is $[0]+[3]+[6]$ for
  $B=\{0,3,6\}\le C_9$.
- In Proposition 3.2 and Lemmas 4.1–4.4 the characters of $A$ are written as elements of
  $V\times\mathbb F_2^5$, $V=\mathbb F_2^3$, through the paper's identification
  $(\tau,s)(4h,y)=(-1)^{\tau\cdot h+s\cdot y}$. The points of $G/A$ are elements of
  `ZMod 9 × (Fin 3 → ZMod 4)` with $\langle x,b\rangle=x+2b$, a pair about $M$ is $\{M+d,M-d\}$ with
  $d$ of order $4$, its direction is $d\bmod2$, and $\mathbb F_8$ is $V$ with the multiplication given
  by $\alpha^3=\alpha+1$ in the basis $1,\alpha,\alpha^2$.

[`Solution.lean`](Solution.lean) imports [`Lander.lean`](Lander.lean), which collects the proofs in
[`Lander/`](Lander). [`Lander/Defs.lean`](Lander/Defs.lean) repeats the definitions of
`Challenge.lean`. [`comparator.json`](comparator.json) lists the nine theorems for
[Comparator](https://github.com/leanprover/comparator) with the axioms `propext`, `Quot.sound` and
`Classical.choice`.

## Proof outline

The proofs follow the paper.

| Step | Lean source |
|---|---|
| The group ring, the elements $E_\nu$ and their orthogonality relations; Lemmas 2.1 and 2.2 | [GroupRing.lean](Lander/GroupRing.lean): `E_mul_E`, `sum_E`, `lem_sum`, `lem_identities` |
| Proposition 3.2: the elements $Y_\nu$ of (5), (6) and (8) satisfy (4) by Lemma 2.2; the coefficients above marked points and auxiliary triples are $\pm2$ by (7); Lemma 2.1 concludes | [Partition.lean](Lander/Partition.lean): `termOne`, `termTwo`, `termPair`, `partition_pm2`, `prop_partition` |
| Lemmas 4.1–4.4 | [Lemmas.lean](Lander/Lemmas.lean): `lem_planes`, `lem_slopes`, `lem_fibers`, `lem_interchange` |
| The construction of Section 4, checked against the hypotheses of Proposition 3.2 | [Main.lean](Lander/Main.lean): `exists_data` |
| Theorem 1.3 | [Main.lean](Lander/Main.lean): `sylow3_cyclic`, `thm_main` |
| Corollary 1.4 | [Main.lean](Lander/Main.lean): `HadFn.prod`, `family_hadFn`, `cor_family` |

`exists_data` makes the choices of Section 4. In $X_0$ and $X_1$, the $21$ triples
$(i+B)\times\{P_j(c)\}$ are used in (5), with the pairs of Lemma 4.2, the characters $V\times S$
ordered by Lemma 4.1 and a bijection $(j,c)\mapsto s(j,c)$ onto $S$; the triples $(i+B)\times\{0\}$
are the two auxiliary triples. In $X_2$, the eight triples at $\langle e,x\rangle$ are used in (5)
with the eight planes (12) and the maps $L$ and $J$, and the eight triples at
$\langle0,s\rangle$ are used in (6) with the character $(0,s)$, the auxiliary triple
$(i+B)\times\{0\}$ for $s\in W+ie$, and the sign $-1$ exactly for $s=a+b+ie$. Lemma 4.3 at $t=2$ and
Lemma 4.4 at $t=5,8$ give the pairs in $X_2$. Proposition 3.2 then gives a Hadamard difference set
with $u=192$, which is a $(147456,73536,36672)$ difference set. For the second half of Theorem 1.3,
`sylow3_cyclic` embeds every Sylow $3$-subgroup of $G$ into $C_9$ by the first projection.

For Corollary 1.4, a Hadamard difference set $D$ in a group $X$ of order $4u^2$ is turned into
the function $f$ equal to $-1$ on $D$ and $1$ elsewhere, which satisfies $\sum_x f(x)=2u$ and
$\sum_x f(x)f(x-g)=0$ for $g\ne0$ (`HadFn`), and back. The product of such a function on
$X$ with $u$ and one on a group $K$ of order $4$ with $u=1$ is such a function on $X\times K$ with
$2u$ (`HadFn.prod`). This is applied $r$ times with $K=C_4$ and $s$ times with $K=C_2^2$, and the
result is transported to $C_9\times C_8^3\times C_4^r\times C_2^{5+2s}$ along group isomorphisms.
Taking $r=a-7$ and $s=0$ gives `FLSSQuestion a` for $a\ge7$.

## Building and verifying

The project uses Lean v4.35.0-rc4 and Mathlib at commit
[`1f414401`](https://github.com/leanprover-community/mathlib4/commit/1f414401f69059aa7eead47b53ee40bd38455eeb),
and every Lean file uses the module system.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

## AI use

The result and the Lean development were obtained with LLM assistance.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)).
