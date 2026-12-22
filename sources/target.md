# How many degrees of freedom can removing one leak hide?

## Published question

Chan, Johnston, Shiu, Sobieska and Spinner, [arXiv:2102.04417v2, p. 7](https://arxiv.org/pdf/2102.04417v2#page=7), Conjecture 2.15 (Remove leak), attributed there to Gross, Harrington, Meshkat and Shiu, Conjecture 4.5. The text is verbatim with math typeset.

> Let $\widetilde{\mathcal{M}}$ be a strongly connected linear compartmental model that has at least one input and exactly one leak. If $\widetilde{\mathcal{M}}$ is generically locally identifiable, then so is the model $\mathcal{M}$ obtained by removing the leak.

## Model and quantities

Take a finite loopless directed graph without parallel edges, strongly connected
(each vertex reaches every other by a directed path). There are \(n\) vertices,
a set \(I\) of \(m\ge1\) inputs and one output \(O\). Each edge \(j\to i\)
has an independent real rate \(k_{ij}\) and the unique leak at a vertex
\(\ell\) has an independent rate \(h=k_{0\ell}\). Missing rates are zero.
Write \(p=|E|+1\). Set \(A_{ij}=k_{ij}\) off the diagonal and
\(A_{jj}=-\sum_{i\ne j}k_{ij}-h\,1_{j=\ell}\).
The system is \(\dot x=Ax+\sum_{i\in I}e_i u_i,\ y=e_O^T x\), with
coordinate vectors \(e_i\).

The coefficient map \(F\) lists all coefficients nonconstant in the rates
in the following polynomials, one slot per power and polynomial, without
cancelling common factors:
\[
 D(z)=\det(z\,\mathrm{Id}-A),\qquad
 N_i(z)=e_O^T\operatorname{adj}(z\,\mathrm{Id}-A)e_i\quad(i\in I).
\]
They give \(D(\partial)y=\sum_i N_i(\partial)u_i\), with \(\partial=d/dt\).
Generic means outside a proper algebraic subset of rate space. Generic ranks
are taken over the rational function field of the free rates. Assume the
parent is generically locally identifiable, meaning local injectivity off
a measure-zero set, equivalently \(\operatorname{rank}J_F=p\) generically.

Let \(s=\#F-p\) be the excess of coefficient slots over parameters.
Remove the leak by setting \(h=0\) and discarding its parameter, leaving
the graph and measurements unchanged. Let \(G\) be the resulting coefficient
map. Define
\[
 d=|E|-\operatorname{rank}J_G .
\]
Thus \(d\) is the generic local dimension of the set of edge rates giving
the same data. In particular \(d=0\) means generic local identifiability.
Write \(\nu\) for the largest integer such that \(h^\nu\) divides every
\(p\)-row minor of \(J_F\) in the polynomial ring in the rates. For \(s=0\)
this is the leak multiplicity in the singular-locus determinant.

## Theorem. Exact range at fixed input count and coefficient excess

For every integer \(m\ge1\) and every integer \(s\ge0\), among all the
above models with \(O\notin I\), allowing \(n\) to vary, the possible values
of \(d\) are exactly
\[
 \boxed{\ \max(0,m-1-s)\ \le d\le m,\qquad d\in\mathbb Z.\ }
\]
In every model \(\nu\ge d\). Every value in the interval is attainable
with \(\nu=d\) and the leak at an input. The bounds on \(d\) and
\(\nu\ge d\) also hold if \(O\in I\), with the improved upper bound
\(d\le m-1\) in that case. All generic rank and local dimension statements
hold also on the strictly positive orthants of the respective models.

In particular, a square parent with a separate output can lose exactly
\(m-1\) or \(m\) degrees of freedom. Both occur on \(2m+2\) vertices
with the same input, output and leak sets, differing by one edge replacement.
For example, with two inputs the two six-vertex parents have 15 rates,
and the 14 surviving rates have respective generic ranks 13 and 12.

## Explicit realizations

Take \(U,O\) and pairs \(W_i,V_i\) for \(1\le i\le m\).
The inputs are \(U,W_2,\ldots,W_m\), the sole output is \(O\), and
the sole leak is at \(U\). Use the following edges.

* Include \(U\to O\) and \(O\to W_i\) for every \(i\). Subdivide
  \(O\to W_1\) with \(q\ge0\) fresh internal vertices in series.
* For each \(i\) include \(W_i\to U,\ W_i\to V_i,\ V_i\to U\).
* In version A include all \(V_i\to O\). In version B include
  \(O\to U\) and all \(V_i\to O\) except \(V_1\to O\).
* Include \(W_1\to V_j\) for each \(2\le j\le m\).
* Include all edges \(W_i\to W_j,\ W_i\to V_j\) for \(2\le i\le m\),
  \(1\le j\le m,\ j\ne i\).

Omit any \(t\) of the included edges \(V_i\to O\) and any \(c\) of the
last bullet's edges, independently. There are no further edges. Give each
edge its own rate, including every segment of a subdivided edge. For every
such choice the parent is strongly connected and generically locally
identifiable, and
\[
 s=mq+t+c,\qquad \nu=d=
 \begin{cases}m-t&\text{in A},\\ m-1-t&\text{in B}.\end{cases}
\]
For \(s=0\), at a generic point of the leak hyperplane the parent map
in local real analytic source and target coordinates centered at the
point and its image has the form
\[
 (x,\tau,y)\longmapsto(x,\tau,\tau y),
 \qquad x\in\mathbb R^{p-1-d},\quad y\in\mathbb R^d,
\]
where \(\tau=0\) is precisely the leak hyperplane locally.
