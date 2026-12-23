# Hypersaturation in Gaussian evolutionary competition models

Global and arbitrarily local counterexamples to a proposed bound on species
richness, and a corrected local theorem under nondegeneracy. All five
principal mathematical statements are formalized in Lean 4.

## Motivation and model

Honasoge et al. [Hyper Diversity, Species Richness, and Community Structure
in ESS and Non-ESS Communities](https://doi.org/10.1007/s13235-025-00646-2)
(*Dynamic Games and Applications* 15, 1424–1444, 2025) propose a ceiling
of $n(s+1)$ coexisting species, where $n$ is the number of species at an
evolutionarily stable strategy (ESS) coalition and $s$ is the trait dimension.
For scalar traits this is $2n$.

We use their equations (3)–(5), with competition variance, reproductive rate,
and maximum carrying capacity all equal to one. For trait $v$, carrying
capacity is $K(v)=\exp(-v^2/(2k))$, and competition exerted by a resident at
$w$ is $A(v-w)$, where

$$A(t)=1+\exp(-(t+b)^2/2)-\exp(-b^2/2).$$

Here $k>0$ is the carrying-capacity variance and $b$ is the displacement
parameter. In the positive finite communities studied here the ecological
dynamics have the form

$$\dot{x}_i=x_i\left(1-\frac{\sum_j A(u_i-u_j)x_j}{K(u_i)}\right).$$

A coalition consists of distinct real traits and strictly positive abundances
satisfying the equilibrium equations. Its ecological stability is certified by
strict negativity of the real parts of every Jacobian eigenvalue. For smooth
finite-dimensional ecological dynamics this is a sufficient condition for
local asymptotic stability by the classical linearization theorem. The Lean
statements certify the spectral condition itself.

The strict ESS condition requires the invasion fitness of every unused trait
to be strictly negative. The neighborhood-invader (NIS) property used for
multispecies coalitions means the original resident invades after replacing
that resident by any sufficiently close distinct trait and re-equilibrating
the modified community. The window condition means each alternate resident
can invade the monomorphic equilibrium of at least one other resident.

## Main results

The independently readable statements are in [Challenge.lean](Challenge.lean)
and their proved counterparts are in [Solution.lean](Solution.lean).

| Declaration in namespace `GaussianHypersaturation` | Result |
| --- | --- |
| `global_singleton_counterexample` | A strict singleton ESS with NIS and local symmetric mutual invasion, together with a stable, invadable three-species equilibrium in the same model. |
| `global_multispecies_counterexample` | A strict two-species ESS with NIS at both peaks, together with a stable, invadable five-species equilibrium in the same model. |
| `local_gaussian_counterexample` | In one fixed model, every positive-radius neighborhood of the two ESS traits contains a stable, invadable five-species equilibrium, with both peaks represented. Replacement communities in the NIS condition are also ecologically stable. |
| `smooth_local_bound` | For twice continuously differentiable scalar capacity and translation-invariant competition, if reference interactions are positive, the reference interaction matrix is nonsingular, and every reference residual curvature is strictly positive, there is a uniform local bound of two species in each assigned cluster and at most $2n$ in total. |
| `nondegenerate_gaussian_local_bound` | In the original Gaussian model, a strict ESS with strictly positive residual curvature at every peak satisfies both the per-cluster and total local bounds. Spectral stability supplies nonsingularity. |

The three counterexamples all satisfy the monomorphic invasion-window
condition and have an unused invading trait in the alternative community.

The global examples rule out the unrestricted scalar ceiling, including
its multispecies restriction as proposed in Section 4. The local example rules out the universal
existence of a small neighborhood with that ceiling, even with NIS and all
reference peaks represented. The corrected theorem applies to every nearby
positive equilibrium satisfying the cluster condition, including ecologically
unstable ones. For each reference trait $u_i$, the theorem explicitly bounds
the number of nearby species assigned to $i$ by two, and also bounds the
total by $2n$. Its radius can depend on the reference model and ESS and is
uniform over the number of nearby species.

## Proof overview

* **Singleton.** At $k=15/8$, $b=5/4$, the singleton ESS is
  $u=kb\exp(-b^2/2)$ with abundance $K(u)$. Global uninvadability follows
  from the sign of a log-residual derivative. Traits $(-0.55,0.30,1.27)$
  form the alternative community, using the exact solution of its three
  equilibrium equations. Certified characteristic-polynomial inequalities
  establish ecological stability.
  [Proof](GaussianHypersaturation/Singleton.lean)
* **Multispecies global.** At $b=5/4$, an intermediate value argument fixes
  the ESS population fraction and capacity variance with the two ESS traits
  separated by exactly $2.02$. The ESS traits are approximately $0.254$
  and $2.274$. The five alternative traits are $(-2.6,0.1,0.6,1.6,2.45)$.
  The proof uses certified bounds for global uninvadability and spectral
  stability, and verifies the neighborhood-invader and invasion-window
  conditions. [Proof](GaussianHypersaturation/Multispecies.lean)
* **Arbitrarily local Gaussian example.** Solve three exact real equations
  for the ESS population fraction, separation, and displacement parameter
  using a certified contraction. The values are approximately $0.4998642932$,
  $0.5491475644$, and $0.0910704779$, respectively. The lower ESS peak is
  quartically flat in its load-minus-capacity residual. The upper peak is
  nondegenerate. The proof establishes strict global uninvadability using
  weighted Rolle arguments, then constructs equilibria as the cluster
  diameter tends to zero. Finite differences and fourth-order expansions
  give limiting positive abundances. A positive quadratic form for a
  confluent six-trait interaction matrix gives spectral stability and
  controls invasion at the unused upper reference trait.
  [Proof](GaussianHypersaturation/Local.lean)
* **Corrected bound.** Write $R(v)=\sum_i x_i A(v-u_i)-K(v)$.
  Positivity of competition uniformly bounds total nearby population.
  Compressing populations into reference clusters and using the inverse
  reference interaction matrix bounds the difference of cluster masses
  from reference masses. Continuity of second derivatives gives strictly
  positive nearby residual curvature when $R''(u_i)>0$ at every reference
  peak. There can be at most two distinct zeros in each strictly convex
  cluster interval, yielding the bound $2n$.
  [Proof](GaussianHypersaturation/Bound.lean)

All numerical certificates in the proofs use outward-rounded dyadic
intervals and Lean kernel checking. The decimal summaries are approximate
descriptions of exact real parameters and populations.

## Scope and relation to the literature

The source's Section 2 result (3), result (4), and Section 4 conjecture (1)
motivate the scalar ceiling; the local reading is motivated by clustering
around the ESS traits. The formalization addresses ecological coexistence
using the exact Gaussian model. It treats NIS by the explicit replacement
condition above and mutual invasion by the explicit monomorphic window
condition (with symmetric local mutual invasion additionally proved for the
singleton). The window condition is directional and does not require every
pair of residents or every pair straddling an ESS trait to invade reciprocally.
The local counterexample represents both reference peaks and exceeds the
total ceiling in every positive-radius neighborhood. The
formalization does not address trait-evolution convergence, community
reachability through a sequence of mutations, or the vector-valued model.

A related generic local coexistence result is given by Durinx, Metz and
Meszéna, [Adaptive dynamics for physiologically structured population
models](https://doi.org/10.1007/s00285-007-0134-2) (2008), Section 3.6,
especially Proposition 5. The local example here has a degenerate peak
and is compatible with a generic local result. The corrected bound makes
specific sufficient curvature and matrix conditions explicit. The results
were developed for this project. Priority relative to all other literature
has not been established.

## Reproduction and attribution

The project pins Lean 4 and Mathlib. Run `lake exe cache get` (optional
Mathlib cache) and `lake --wfail build Solution`. The separate Challenge
file has deliberate proof placeholders for Comparator. The theorem
selection and permitted standard Lean axioms appear in
[comparator.json](comparator.json).

The research direction and successive requests were chosen by Bo Cowgill.
OpenAI Codex (GPT-6) carried out the counterexample searches, mathematical
analysis, Lean development, verification and write-up interactively under
that direction. The work has been checked by Lean and audited by the
same AI-assisted workflow. Independent human expert review has not been
performed. See [formalization.yaml](formalization.yaml) for detailed
provenance and statement alignment. Released under the Apache-2.0 license.
