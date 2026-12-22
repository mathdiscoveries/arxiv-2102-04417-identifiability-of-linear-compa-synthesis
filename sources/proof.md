# Proof of the exact range

We use the determinant and signed cofactors in equation (2) of
[Chan et al., arXiv:2102.04417v2](https://arxiv.org/pdf/2102.04417v2),
as in Definitions 2.6 and 2.10 and Proposition 2.11. We address the
amount of nonidentifiability in Conjecture 2.15. For earlier counterexamples
to the yes-or-no assertion see [Gogishvili, arXiv:2406.16132](https://arxiv.org/abs/2406.16132).
All arguments below are independent of those examples.

Throughout, \(p\) counts edges plus the one leak, \(m\) counts inputs,
\(s\) counts excess coefficient slots and \(d\) is the nullity in the
edge variables after removal. We can retain constant slots when computing
ranks. Polynomial maps have their maximal rank on a nonempty Zariski
open set, also dense in the positive orthant. There the constant rank
theorem gives the local fiber dimension as the number of variables minus
that rank. This also gives the local identifiability criterion used here.

## 1. Restrictions on any such model

Suppose first that \(n\ge2\). Let \(B\) be the leakless matrix with
positive edge rates. Its columns sum to zero. For a sufficiently small
\(\epsilon>0\), \(\mathrm{Id}+\epsilon B\) is irreducible, nonnegative
and column stochastic with positive diagonal. By Perron–Frobenius, zero
is a simple eigenvalue of \(B\) with a strictly positive right eigenvector
\(\pi\), normalized by \(\mathbf1^T\pi=1\). Hence
\[
 \operatorname{adj}(-B)=\gamma\pi\mathbf1^T,\qquad \gamma\ne0
\]
by the left and right nullspaces and rank \(n-1\). For the parent
\(A=B-h e_\ell e_\ell^T\) we have
\[
 D(0)=h\operatorname{adj}(-B)_{\ell\ell}.
 \tag{1}
\]
In particular the leak column adds exactly one rank to the surviving
columns at \(h=0\). The full Jacobian there has generic rank \(p-d\).
For any \(p\)-row submatrix expand its determinant multilinearly in
the columns about \(h=0\). A term using fewer than \(d\) positive-order
columns has more than \(p-d\) constant columns, hence vanishes over
the surviving rate field. This gives \(\nu\ge d\).

At \(h=0\) the \(m\) numbers \(N_i(0)\) all equal \(\gamma\pi_O\).
They are genuine parent slots, since at zero leak they are nonzero
homogeneous polynomials of degree \(n-1>0\) in the edge rates.
These \(m-1\) independent equalities together with \(D(0)=0\)
give \(m\) independent linear restrictions on the \(p+s\) target
coordinates. Thus \(p-1-d\le p+s-m\), the required lower bound.

For the upper bound, consider an open neighborhood in the parent rate
space of any positive edge point with \(h=0\). The simple eigenvalue zero
continues to a real analytic eigenvalue \(\lambda\) with a positive
left eigenvector \(v^T\), scaled to \(v_O=1\). Indeed the implicit
function theorem applies to \(v^T(A-\lambda\mathrm{Id})=0,\ v_O=1\).
At the base point its homogeneous linearization in \(v,\lambda\) gives
\(\delta v^TB=\delta\lambda\mathbf1^T\). Multiplication by \(\pi\)
gives \(\delta\lambda=0\), and the normalization gives \(\delta v=0\).

With \(T=\operatorname{diag}(v)\), the matrix
\(B'=TAT^{-1}-\lambda\mathrm{Id}\) has zero column sums and positive
off-diagonal entries on exactly the given edges. It is therefore a
leakless matrix on the same graph. Conjugating the resolvent gives
\[
 D_A(z)=D_{B'}(z-\lambda),\qquad
 N_{i,A}(z)=(v_i/v_O)N_{i,B'}(z-\lambda).
\]
Consequently the parent map factors locally through the leakless
coefficient map, one scalar shift and at most \(m-1_{O\in I}\)
extra scalars. The parent attains full rank somewhere in this open
neighborhood by polynomial nonvanishing. The chain rule yields
\(p\le(p-1-d)+1+m-1_{O\in I}\). This proves the upper bounds.
For \(n=1\) the only input is the output and the only parameter is
the leak. The map is \(h\mapsto h\), so \(s=d=\nu=0\).

## 2. The family and its number of slots

Use \(U\to O\) of rate \(a\) and a leak \(h\) at \(U\). For each
\(i=1,\ldots,m\) use
\[
 O\xrightarrow{f_i} W_i,\qquad
 W_i\xrightarrow{b_i}U,\quad W_i\xrightarrow{r_i}V_i,\quad
 V_i\xrightarrow{u_i}U,\quad V_i\xrightarrow{e_i}O .
\]
Here \(u_i\) is an edge rate. On branch 1 the arrow of rate \(f_1\)
starts a chain with \(q\) new vertices whose outgoing rates in order
are \(\rho_1,\ldots,\rho_q\), ending at \(W_1\).
In A set \(g=0\). In B add \(O\to U\) of rate \(g\) and omit \(e_1\).
Omit \(t\) further \(e_i\)'s, setting absent rates to zero. Denote the
number of present \(e_i\)'s by \(k\). Include \(W_1\to V_j\) for \(2\le j\le m\), with rates
\(\eta_j\). Call these and the following edges cross edges. Of the
\(2(m-1)^2\) possible edges
from \(W_i\), \(i\ge2\), to \(W_j,V_j\) with \(j\ne i\), keep all
but any \(c\). Inputs are \(U,W_2,\ldots,W_m\), and \(O\) is the only
output. Every vertex reaches \(O\) and is reachable from \(O\) via the
listed branches even without cross edges or any \(e_i\).

Here \(n=2m+2+q\). The distances to the output are 1 for \(U\) and
2 for all measured \(W_i\). There are \(n\) denominator slots and
\(n-L\) numerator slots per input of distance \(L\). To see this
directly, expansion of the inverse at infinity starts in entry
\((O,i)\) at \(z^{-L-1}\), since shorter walks cannot reach \(O\).
For nonvanishing of every allowed coefficient specialize to a directed
spanning tree toward \(O\) with positive rates, containing a shortest
path for the input in question (choose distance-decreasing exits).
With leak zero the numerator is the path rate product times the product
of \(z+\text{exit rate}\) over vertices off that path, by triangular
solution on the tree. All its coefficients occur. The tree also gives
all nonconstant powers below the monic term of the denominator, and
(1) gives its constant term on the original graph. Each slot is
homogeneous of positive degree in rates. Thus
\[
 \#F=n+(n-1)+(m-1)(n-2)=2m^2+2m+3+(m+1)q,
 \qquad p=2+5m+q+(m-1)+2(m-1)^2-t-c.
\]
The replacement in B preserves the count. These formulas give \(s=mq+t+c\).

## 3. At least \(k\) independent invisible variations

Work first at \(h=0\), with arbitrary cross rates. For every present
\(e_i\) consider
\[
 T_i(\alpha)=\mathrm{Id}+(\alpha-1)(e_{V_i}-e_U)e_{V_i}^T
\]
where subscripted vertex names denote coordinate vectors. This matrix
fixes each input vector, preserves the output row and has column sums
one. Its inverse is \(T_i(1/\alpha)\). Conjugation preserves the entire
coefficient map. It remains within the leakless model near \(\alpha=1\).
In fact, for a column other than \(V_i\), the rate into \(V_i\) is
multiplied by \(\alpha\) and the difference is transferred to the entry
at \(U\). Every predecessor of \(V_i\) already points to \(U\).
Column \(V_i\) can have support only at \(V_i,U,O\) after conjugation
because the inverse mixes in just column \(U\), supported at \(U,O\).
Column sums stay zero and positivity persists locally. The derivative
changes \(r_i\) by \(r_i\) and leaves all \(r_j,\ j\ne i\), fixed.
Thus the \(k\) tangent vectors are independent. This proves \(d\ge k\)
and the argument applies even at zero cross rates for the corresponding
polynomial identities.

## 4. An exact Jacobian calculation at zero cross rates

Specialize all cross rates to zero, keeping their derivative columns for
Section 5. First handle the other variables. Put
\[
 B_i=b_i+r_i,\quad C_i=u_i+e_i,\quad
 Q_i=(z+B_i)(z+C_i),\quad
 P=\prod_{\ell=1}^q(z+\rho_\ell),\quad Q=P\prod_i Q_i ,
\]
\[
 M_i=b_i+r_i e_i/a,\qquad Z_i=r_i e_i/a,\qquad
 L_i=M_i z+B_i C_i+h Z_i,\qquad R=g+\sum_i f_i .
\]
Empty products equal one. For \(H_j=((z\,\mathrm{Id}-A)^{-1})_{Oj}\),
the row equation \(H(z\,\mathrm{Id}-A)=e_O^T\) gives
\[
 \frac{H_O}{H_U}=\frac{z+a+h}{a},\qquad
 \frac{H_{V_i}}{H_U}=\frac{C_i+(e_i/a)(z+h)}{z+C_i},\qquad
 \frac{H_{W_i}}{H_U}=\frac{L_i}{Q_i}.
\]
Indeed \((z+B_i)H_{W_i}=b_iH_U+r_iH_{V_i}\).
Following the chain multiplies the branch 1 ratio by \(P(0)/P(z)\).
Deleting row and column \(O\) leaves a triangularizable matrix of
determinant \((z+a+h)Q\), since all remaining edges are acyclic.
Hence \(N_U=aQ\) and the equation in column \(O\) gives
\[
 \frac{N_{W_i}}{N_U}=\frac{L_i}{Q_i}\quad(i\ge2),\qquad
 \frac{D}{Q}=(z+a+h)(z+R)-ag
 -a\left(f_1\frac{P(0)L_1}{P Q_1}+
           \sum_{i=2}^m f_i\frac{L_i}{Q_i}\right).
 \tag{2}
\]

Change source coordinates on each branch to \(B_i,C_i,M_i\) and,
only when \(e_i\) is present, \(Z_i\). This is locally invertible even
at \(h=0\). Indeed \(b_i=M_i-Z_i,\ r_i=B_i-b_i,\ e_i=aZ_i/r_i,\ u_i=C_i-e_i\), with \(Z_i=0\) on omitted branches. Keep \(a,h,f_i\),
the chain rates and \(g\) when present. Next replace each free \(Z_i\)
by \(Y_i=hZ_i\). The latter step has Jacobian determinant \(h^k\)
up to sign. Regard the \(Y_i\)'s as independent variables in (2),
with absent ones fixed at zero.

We show that in these new variables the differential of (2) together
with \(N_U=aQ\) is injective at a generic point with \(h=0,Y=0\).
The following reconstruction is locally analytic there.

1. Read \(a,Q\) from \(N_U\). Locally label the simple roots of \(Q\)
   to recover all \(B_i,C_i,\rho_\ell\). Their values can be taken
   pairwise distinct and nonzero since the rates of different exits
   are independent. The measured ratios now give \(L_i\) for \(i\ge2\).
2. The proper fraction part of \(D/Q\) splits uniquely into terms
   with denominators \(P Q_1,Q_2,\ldots,Q_m\). These are pairwise
   coprime. Multiplication by \(Q\) and reduction modulo each factor
   gives an invertible linear computation of its numerator, depending
   analytically on the factors. Thus we know \(f_iL_i\) for every
   \(i\), including 1 since \(aP(0)\ne0\). For \(i\ge2\) this gives
   \(f_i\), since \(L_i(0)=B_iC_i\ne0\) at the base point.
3. The polynomial part gives the two numbers
   \(a+h+R,\ (a+h)R-ag\). In A, \(g=0\), so \(a+h,R\) are locally
   determined in their chosen order since generically \(a\ne R\)
   at \(h=0\). This determines \(h,f_1\).
   In B the fixed value \(Y_1=0\) gives \(f_1\) from
   \((f_1 L_1)(0)/(B_1C_1)\). With all \(f_i\) known the derivative
   of the two numbers in \((h,g)\) is
   \(\left(\begin{smallmatrix}1&1\\R&h\end{smallmatrix}\right)\),
   invertible since at zero leak \(R>0\). Thus \(h,g\) are determined.
4. Divide by \(f_1\) to get \(L_1\). Each \(L_i\) gives \(M_i\)
   and every free \(Y_i\) by its linear and constant terms.

All choices are local near generic positive remaining rates.
In particular no division by \(h\) was used. The reconstruction proves
full column rank for this intermediate map.

## 5. Independence of the extra columns and exact multiplicity

At zero cross rates and \(h=0\), all intermediate variations in Section 4
of the measured ratio \(H_{W_i}/H_U=L_i/Q_i\) have poles only at
\(-B_i,-C_i\). This holds even when the \(Y_i\)'s vary independently.
For \(i\ge2\) and a cross edge \(W_i\to X\), \(X=W_j\) or \(V_j\), differentiate
the column equation
\[
 (z+B_i+\textstyle\sum_X k_{X,W_i})H_{W_i}
 =b_iH_U+r_iH_{V_i}+\sum_X k_{X,W_i}H_X
\]
after division by \(H_U\). The ratios for \(O,V_i\) in Section 4
continue to hold with cross edges. At zero cross rates the derivative
of \(H_{W_i}/H_U\) in this one rate is therefore
\[
 \frac{H_X/H_U-L_i/Q_i}{z+B_i}.
 \tag{3}
\]
The derivative of any other measured \(W\) ratio is zero.
All measured \(W\) ratios have zero derivative in the \(\eta_j\)
directions at this specialization.

In the \(i\)-th ratio the pole at \(-B_j\) detects the \(W_i\to W_j\)
column alone, for each \(j\ne i\) where this edge is present. Indeed
\(L_j(-B_j)=B_j(C_j-M_j)\ne0\) generically at zero leak, including
when \(e_j\) is absent. Once those columns are eliminated, the pole at
\(-C_j\) detects \(W_i\to V_j\), since its numerator in the \(V_j\)
ratio there is \(C_j(1-e_j/a)\ne0\) generically. This argument uses
distinct roots and generic nonvanishing, and works with any subset
of those edges. The pole test is legitimate on coefficient variations
since each ratio is \(N_{W_i}/N_U\) and \(N_U\ne0\).

It remains to separate the \(\eta_j\) columns. Suppose a combination
of the intermediate and cross columns gives zero output variation.
We have just shown that the coefficients on cross columns out of
measured vertices vanish. With only the \(\eta\) edges added to the
disjoint branches, deleting \(O\) still leaves an acyclic graph.
Thus \(N_U=aQ\) still holds with \(B_1\) replaced by
\(\widehat B_1=B_1+\sum_{j\ge2}\eta_j\). Write \(\widehat Q\) for
the modified product. The only change in the formula for
\(D/\widehat Q\) is to replace \(L_1/Q_1\) by
\[
 \frac{b_1+r_1 H_{V_1}/H_U+
             \sum_{j\ge2}\eta_j H_{V_j}/H_U}{z+\widehat B_1}.
 \tag{4}
\]
This follows from the \(W_1\) column equation. We need (4) only
for the actual cross derivatives, evaluated at the base point.

Vanishing variation of \(N_U\) forces the variations of \(a\) and
every root of \(\widehat Q\) to vanish, including the total variation
of \(\widehat B_1\). The measured ratios then force \(\delta L_j=0\)
for \(j\ge2\). Consider the resulting zero variation of
\(D/\widehat Q\). For each \(j\ge2\), its pole at \(-B_j\) can
come only from \(\delta f_j\) times \(-aL_j/Q_j\), by (2) and (4).
Hence \(\delta f_j=0\). Now the pole at \(-C_j\) can come only from
\[
 -a f_1\frac{P(0)}{P(z)(z+B_1)}
 \frac{C_j+(e_j/a)z}{z+C_j}\,\delta\eta_j .
\]
Indeed the intermediate branch 1 variations and the change of its
exit sum have poles only at branch 1 and chain roots. The displayed
residue multiplier is nonzero generically even for \(e_j=0\).
Thus all \(\delta\eta_j=0\). Section 4 forces the remaining
intermediate variation to vanish.

For precision, at zero cross rates but with \(h\) variable, form the
matrix consisting of the intermediate columns from (2) evaluated at
\(Y_i=h Z_i\), followed by the actual cross derivative columns.
It has a \(p\)-row minor nonzero at \(h=0\) by the preceding argument.
The corresponding original Jacobian at this specialization is that
matrix multiplied on the right by a block diagonal matrix. The first
block is the coordinate derivative from Section 4 with determinant
\(h^k\) times a unit at zero, and the second block is the identity.
This statement only differentiates the restricted formulas in the
non-cross variables. It requires no extension of the intermediate map
to nonzero cross rates. The selected original minor has order exactly
\(k\) at this specialization. Consequently the parent has full generic
rank and \(\nu\le k\), since specializing other variables cannot lower
a polynomial's order in \(h\). Sections 1 and 3 now give
\[
 k\le d\le\nu\le k .
\]
In particular the specialization certifies the result for independent
cross rates. It does not require zero rates in the claimed positive
models.

## 6. Realizing every integer and the square local form

For desired \(d=m\) choose A with \(t=0\). Otherwise choose B with
\(t=m-1-d\). In either case \(t\le s\) by the lower bound. Divide
\(s-t=mq+c\) with \(0\le c<m\). There are enough optional cross edges because
\(m-1\le 2(m-1)^2\), also for \(m=1\). The formulas give precisely the
desired excess and defect. At \(s=0\) one takes \(q=t=c=0\).
For \(m=2\) the formulas then give \(n=6,\ p=15\) with edge ranks
\(14-1=13\) in B and \(14-2=12\) in A after removing the leak.

Finally assume \(s=0\). At a generic point on \(h=0\), take
\(\tau=D(0)\) as one target coordinate and its pullback as a source
coordinate by (1). Select \(p-1-d\) other output coordinates \(x\)
whose restrictions have independent differentials there, and complete
\((x,\tau)\) to analytic source coordinates \((x,\tau,w)\) by linear
functions \(w\). Translate centers as needed. On \(\tau=0\) the other
\(d\) outputs depend locally only on \(x\), since the restricted map
has constant rank \(p-1-d\) there and its derivatives in \(w\) must
vanish. Subtract these analytic functions of \(x\) in the target.
The remaining outputs vanish on \(\tau=0\) and hence are
\(\tau K(x,\tau,w)\) with \(K\) analytic. The determinant in these
coordinates is \(\tau^d\det K_w\) up to sign. Its quotient by
\(\tau^d\) is nonzero at a generic point of the hyperplane because
\(\nu=d\), \(\tau/h\) is a unit and the coordinate changes have
invertible derivatives. Thus \(K\) can replace \(w\) locally.
Subtracting the central value of \(K\) in the source and its product
with \(\tau\) in the target gives the asserted centered form.

## Finite-check method

This section describes the finite-check method used during development.
The verifier script and its run records are not part of this package.
The shipped Lean checks (the `Verify.lean` axiom queries and the
`Sanity.lean` tests) do not reproduce these computations, and no proof
in Sections 1–6 depends on them.

The method constructs the compartmental matrices directly.
It computes the characteristic polynomial and adjugate by the
Faddeev–LeVerrier recurrence. In fact, comparing coefficients in
\((z\,\mathrm{Id}-A)\operatorname{adj}(z\,\mathrm{Id}-A)=D(z)\mathrm{Id}\)
gives successive matrices \(S_0=\mathrm{Id}\),
\(S_j=AS_{j-1}+d_j\mathrm{Id}\), where \(d_j=[z^{n-j}]D\) and
\(S_n=0\). Taking traces and using
\(\operatorname{tr}\operatorname{adj}(z\,\mathrm{Id}-A)=D'(z)\)
gives \(d_j=-\operatorname{tr}(AS_{j-1})/j\). Each rate occurs in
just one column, so unit differences differentiate the coefficients
exactly and the Jacobian is \(J_0+hJ_1\) at fixed edge rates.
The method checks ranks at \(h=1,0\) and after discarding the leak
column at zero. It also checks
\[
 \operatorname{rank}
 \begin{pmatrix}J_0&0\\J_1&J_0\end{pmatrix}=2p-d .
\]
Indeed its kernel consists of pairs \((u,v)\) with \(J_0u=0\)
and \(J_1u=-J_0v\). When \(J_0\) has nullity \(d\), the displayed
rank means \(J_1\) maps the kernel injectively to the cokernel.
In bases reducing \(J_0\) to an identity block and zeros, this gives
a nonsingular \(d\)-row minor on the remaining slope block. Appending
the identity block gives order exactly \(d\), so some original full
minor has that order by multilinearity. These are finite consistency
checks only. Sections 1–6 prove the result for all sizes.
