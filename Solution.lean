module

public import GaussianHypersaturation.Singleton
public import GaussianHypersaturation.Multispecies
public import GaussianHypersaturation.Local
public import GaussianHypersaturation.Bound

@[expose] public section

/-!
# Hypersaturation in scalar Gaussian competition

The five statements concern the Gaussian carrying capacity and asymmetric
competition in Honasoge et al. (2025), DOI 10.1007/s13235-025-00646-2,
equations (3)–(5), Section 2 result (4) and Section 4 conjectures (1)–(2).
Ecological stability is expressed by the strict spectral criterion at a
positive equilibrium. An ESS is required to be strictly uninvadable globally.
-/

open scoped BigOperators Matrix

namespace GaussianHypersaturation

/-- Gaussian capacity with variance `k` and maximum capacity one. -/
noncomputable def capacity (k v : ℝ) : ℝ := Real.exp (-(v^2)/(2*k))

/-- Asymmetric Gaussian competition as a function of focal minus resident trait.
The competition variance is one and the displacement is `b`. -/
noncomputable def competition (b t : ℝ) : ℝ :=
  1 + Real.exp (-((t+b)^2)/2) - Real.exp (-(b^2)/2)

/-- Competition matrix on the distinct resident traits. -/
def interaction {n : ℕ} (a : ℝ → ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => a (u i-u j)

/-- Equilibrium with distinct traits and strictly positive population sizes. -/
def PositiveEquilibrium {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  Function.Injective u ∧ (∀ i, 0 < x i) ∧
    ∀ i, ∑ j, x j * a (u i-u j) = K (u i)

/-- Competitive load minus carrying capacity; negative residual gives positive invasion fitness. -/
def residual {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ j, x j * a (v-u j) - K v

/-- Ecological Jacobian of the fixed-trait Lotka–Volterra system at equilibrium. -/
noncomputable def jacobian {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((-(x i/K (u i))*a (u i-u j) : ℝ) : ℂ)

/-- Positive equilibrium with every ecological eigenvalue having negative real part. -/
def StableEquilibrium {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  PositiveEquilibrium K a u x ∧
    ∀ z : ℂ, (jacobian K a u x).charpoly.eval z = 0 → z.re < 0

/-- Ecologically stable coalition with strictly negative invasion fitness
at every unused trait. -/
def StrictESS {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  StableEquilibrium K a u x ∧
    ∀ w, (∀ i, w ≠ u i) → K w < ∑ j, x j * a (w-u j)

/-- An unused trait can invade the resident community. -/
def Invadable {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  ∃ w, (∀ j, w ≠ u j) ∧ (∑ j, x j * a (w-u j)) < K w

/-- Each resident can invade another resident's monomorphic equilibrium. -/
def InvasionWindows {n : ℕ} (K a : ℝ → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ i, ∃ j, j ≠ i ∧ a (u i-u j) * K (u j) < K (u i)

/-- A singleton strategy invades every sufficiently close distinct singleton. -/
def SingletonNIS (K a : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ r > 0, ∀ w, |w-u| < r → w ≠ u → K w * a (u-w) < K u

/-- All sufficiently close symmetric pairs about a singleton mutually invade. -/
def SingletonMutualInvasion (K a : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ r > 0, ∀ d, 0 < d → d < r →
    K (u-d) * a ((u+d)-(u-d)) < K (u+d) ∧
    K (u+d) * a ((u-d)-(u+d)) < K (u-d)

/-- Each original resident invades a positive re-equilibrated community
obtained by moving just that resident to a sufficiently close distinct trait. -/
def NIS {n : ℕ} (K a : ℝ → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ i, ∃ r > 0, ∀ w, |w-u i| < r → w ≠ u i →
    ∃ y, PositiveEquilibrium K a (Function.update u i w) y ∧
      (∑ j, y j * a (u i-Function.update u i w j)) < K (u i)

/-- Neighborhood invasion property with ecological stability of the modified community. -/
def StableNIS {n : ℕ} (K a : ℝ → ℝ) (u : Fin n → ℝ) : Prop :=
  ∀ i, ∃ r > 0, ∀ t, t ≠ 0 → |t| < r →
    ∃ y, StableEquilibrium K a (Function.update u i (u i+t)) y ∧
      (∑ j, y j * a (u i-Function.update u i (u i+t) j)) < K (u i)

/-- Global singleton counterexample: three stable non-ESS species in a model
with a strict singleton ESS, neighborhood invasion, and local mutual invasion. -/
theorem global_singleton_counterexample :
    ∃ (k b u : ℝ) (v y : Fin 3 → ℝ), 0 < k ∧ 0 ≤ b ∧
      StrictESS (capacity k) (competition b) (fun _ : Fin 1 => u)
        (fun _ => capacity k u) ∧
      SingletonNIS (capacity k) (competition b) u ∧
      SingletonMutualInvasion (capacity k) (competition b) u ∧
      StableEquilibrium (capacity k) (competition b) v y ∧
      Invadable (capacity k) (competition b) v y ∧
      InvasionWindows (capacity k) (competition b) v := by
  let k := HypersaturationCounterexample.k
  let b := HypersaturationCounterexample.b
  let u := HypersaturationCounterexample.essTrait
  let v := HypersaturationCounterexample.traits
  let y := HypersaturationCounterexample.x
  have hc (w : ℝ) : capacity k w = HypersaturationCounterexample.capacity w := rfl
  have ha (w t : ℝ) :
      competition b (w-t) = HypersaturationCounterexample.competition w t := by
    unfold competition HypersaturationCounterexample.competition
      HypersaturationCounterexample.E b HypersaturationCounterexample.b
    norm_num
  refine ⟨k,b,u,v,y,by norm_num [k,HypersaturationCounterexample.k],
    by norm_num [b,HypersaturationCounterexample.b],?_,?_,?_,?_,?_,?_⟩
  · exact HypersaturationCounterexample.one_species_ess
  · exact HypersaturationCounterexample.one_species_nis
  · exact HypersaturationCounterexample.one_species_mutually_invadable
  · exact HypersaturationCounterexample.three_species_stable
  · refine ⟨1,HypersaturationCounterexample.non_ess.1,?_⟩
    simpa only [hc,ha] using HypersaturationCounterexample.non_ess.2
  · intro i
    fin_cases i
    · refine ⟨2,by decide,?_⟩
      simp only [hc,ha]
      exact HypersaturationCounterexample.invasion_cycle.1
    · refine ⟨0,by decide,?_⟩
      simp only [hc,ha]
      exact HypersaturationCounterexample.invasion_cycle.2.1
    · refine ⟨1,by decide,?_⟩
      simp only [hc,ha]
      exact HypersaturationCounterexample.invasion_cycle.2.2

/-- Global multispecies counterexample: a strict two-species ESS with the
neighborhood invasion property coexists in parameter space with a stable,
invadable five-species equilibrium satisfying the invasion-window condition. -/
theorem global_multispecies_counterexample :
    ∃ (k b : ℝ) (u x : Fin 2 → ℝ) (v y : Fin 5 → ℝ), 0 < k ∧ 0 ≤ b ∧
      StrictESS (capacity k) (competition b) u x ∧
      NIS (capacity k) (competition b) u ∧
      StableEquilibrium (capacity k) (competition b) v y ∧
      Invadable (capacity k) (competition b) v y ∧
      InvasionWindows (capacity k) (competition b) v := by
  obtain ⟨k,b,u,x,v,y,hk,hb,he,hn,hs,hi,hw⟩ :=
    MultispeciesHypersaturation.counterexample_with_NIS
  refine ⟨k,b,u,x,v,y,hk,hb,he,hn,hs,hi,?_⟩
  intro i
  obtain ⟨j,hj,hwin⟩ := hw i
  exact ⟨j,hj.symm,by simpa only [capacity,competition,
    MultispeciesHypersaturation.Model.capacity,
    MultispeciesHypersaturation.Model.competition,mul_comm] using hwin⟩

/-- Local multispecies counterexample in one fixed Gaussian model. Every
positive radius contains an invadable, stable five-species community clustered
around both traits of a strictly uninvadable two-species ESS. -/
theorem local_gaussian_counterexample :
    ∃ (k b : ℝ) (u x : Fin 2 → ℝ), 0 < k ∧ 0 < b ∧
      StrictESS (capacity k) (competition b) u x ∧
      StableNIS (capacity k) (competition b) u ∧
      ∀ r > 0, ∃ (v y : Fin 5 → ℝ) (f : Fin 5 → Fin 2),
        Function.Surjective f ∧ (∀ j, |v j-u (f j)| < r) ∧
        StableEquilibrium (capacity k) (competition b) v y ∧
        InvasionWindows (capacity k) (competition b) v ∧
        Invadable (capacity k) (competition b) v y := by
  exact GaussianFamily.local_gaussian_counterexample

/-- General smooth scalar local bound: positive equilibrium, positive
reference interactions, nonsingularity, and strictly positive residual
curvature at each reference peak suffice for at most two nearby species in each
assigned cluster and at most twice the reference count in total. The radius is
independent of the nearby community size. -/
theorem smooth_local_bound {n : ℕ} (hn : 0 < n) {K a : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (ha : ContDiff ℝ 2 a)
    {u x : Fin n → ℝ} (he : PositiveEquilibrium K a u x)
    (hpos : ∀ i j, 0 < a (u i-u j)) (hinv : (interaction a u).det ≠ 0)
    (hcurv : ∀ i, 0 < ∑ j, x j * deriv (deriv a) (u i-u j) - deriv (deriv K) (u i)) :
    ∃ r > 0, ∀ (m : ℕ) (v y : Fin m → ℝ) (f : Fin m → Fin n),
      Function.Surjective f → (∀ j, |v j-u (f j)| < r) →
      PositiveEquilibrium K a v y →
      m ≤ 2*n ∧ ∀ i, (Finset.univ.filter (fun j => f j = i)).card ≤ 2 := by
  exact LocalHypersaturation.local_bound hn hK ha he hpos hinv hcurv

/-- In the Gaussian model the local upper bound holds at every strict ESS
whose residual has strictly positive second derivative at each reference trait.
Nearby communities need only be positive equilibria. Each assigned cluster has
at most two species, and the total is at most twice the reference count. -/
theorem nondegenerate_gaussian_local_bound {n : ℕ} (hn : 0 < n) {k b : ℝ} (hk : 0 < k)
    {u x : Fin n → ℝ} (he : StrictESS (capacity k) (competition b) u x)
    (hcurv : ∀ i, 0 < deriv (deriv (residual (capacity k) (competition b) u x)) (u i)) :
    ∃ r > 0, ∀ (m : ℕ) (v y : Fin m → ℝ) (f : Fin m → Fin n),
      Function.Surjective f → (∀ j, |v j-u (f j)| < r) →
      PositiveEquilibrium (capacity k) (competition b) v y →
      m ≤ 2*n ∧ ∀ i, (Finset.univ.filter (fun j => f j = i)).card ≤ 2 := by
  have he' : LocalHypersaturation.StrictESS (LocalHypersaturation.capacity k)
      (LocalHypersaturation.competition b) u x :=
    ⟨he.1,fun w hw => sub_pos.mpr (he.2 w hw)⟩
  exact LocalHypersaturation.gaussian_local_bound hn hk he' hcurv

end GaussianHypersaturation
