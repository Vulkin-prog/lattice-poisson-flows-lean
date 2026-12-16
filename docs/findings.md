# Research log

## Lemma 4.4. Optimal deterministic delay

[Zenodo 22876520](https://doi.org/10.5281/zenodo.22876520) · `lattice_poisson_flows_v2_1_sources/sections/04_visible_maxima.tex`, lines 61–70 (PDF p. 17)

[`visible_delay`](../LatticeFlows.lean#L36) · [`sandwich`](../LatticeFlows.lean#L53) · [`sharper_sandwich`](../LatticeFlows.lean#L46) · [`delay_optimal`](../LatticeFlows.lean#L59) · [`crossing`](../LatticeFlows.lean#L80) · [`first_hit`](../LatticeFlows.lean#L97)

The table $L(i)$ records a run starting at physical position $i+1$ and is zero when there is no such run. The full lengths of starts with $i\le j$ determine $P(j)$. At physical prefix $m$ only $\min(L(i),m-i)$ symbols are visible for $i<m$. These are precisely the two conventions used in the article.

If $1\le B\le j+1$, every run starting at position at most $j+2-B$ is already complete by position $j+1$. Hence

$$
P(j+1-B)\le R^{\rm obs}(j+1)\le P(j).
$$

The earlier index $j-B$ in Lemma 4.4 is also valid. Its extra unit of delay can be removed. For any proposed delay $d<B-1$, take $B$ initial singleton runs followed by a run of length $B$. Set $j=B+d$. Then $P(j-d)\ge B$ while the visible maximum is at most $d+1$. This supplies a counterexample even in the original range $j\ge B$. The proof table ends after the long run and can be continued with further alternating singletons.

For $k>0$ a prefix of length $m$ reaches the level exactly when some $i$ satisfies $L(i)\ge k$ and $i+k\le m$. If the first qualifying start is at $\tau$, the first hit is $\tau+k-1$. This second argument requires no length cap.

## Remaining work

The deterministic comparison applies to arbitrary tables of lengths. Coupling those tables with the marked fields and proving convergence of the paths remain open in this project.

See the [source concordance](concordance.md) for the other statements. The count of named Lean declarations is independent of the number of numbered results in the article.
