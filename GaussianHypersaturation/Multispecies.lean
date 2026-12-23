module

public import Mathlib
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational

@[expose] public section

/-!
# A two-species ESS and a stable five-species community

Counterexample to the unrestricted scalar hypersaturation bound for ESS coalitions with
at least two species, from Honasoge et al., *Hyper Diversity, Species Richness, and
Community Structure in ESS and Non-ESS Communities* (2025), Section 4, conjecture (1).
The carrying capacity and competition are the functions in equations (3)–(5).

<https://doi.org/10.1007/s13235-025-00646-2>

We set the competition variance, maximum carrying capacity and reproductive rate to one,
and the bully term to 1.25. The ESS traits are separated by exactly 2.02. An intermediate
value argument gives its species fraction p and determines the inverse carrying capacity
variance q. The alternative community has rational traits (-2.6, 0.1, 0.6, 1.6, 2.45).

The proof certifies global strict noninvadability, positive equilibrium abundances,
and negative real parts of all ecological characteristic roots. The latter property
implies local asymptotic stability for the smooth ecological ODE by linearization.
Both ESS residents satisfy the neighborhood invader condition after re-equilibrating the
modified community. Every alternative species is in another species' monomorphic invasion window.
All numerical inequalities are checked with Mathlib's dyadic interval tactic.

The result addresses the global maximum with n ≥ 2, while the model-dependent local
coexistence question near an ESS is a different statement.
-/

namespace MultispeciesHypersaturation
set_option maxHeartbeats 15000000
set_option maxRecDepth 4000
open scoped BigOperators Matrix Topology

/-! ## Exact root certificate for the ESS parameters -/

noncomputable def beta : ℝ := 1.25
noncomputable def d : ℝ := 2.02
noncomputable def E : ℝ := Real.exp (-0.78125)
noncomputable def a (t : ℝ) : ℝ := 1-E+Real.exp (-0.5*(t+beta)^2)
noncomputable def ap (t : ℝ) : ℝ := -(t+beta)*Real.exp (-0.5*(t+beta)^2)
noncomputable def app (t : ℝ) : ℝ := ((t+beta)^2-1)*Real.exp (-0.5*(t+beta)^2)
noncomputable def B1 (p : ℝ) : ℝ := p+(1-p)*a (-d)
noncomputable def B2 (p : ℝ) : ℝ := p*a d+(1-p)
noncomputable def R1 (p : ℝ) : ℝ := p*ap 0+(1-p)*ap (-d)
noncomputable def R2 (p : ℝ) : ℝ := p*ap d+(1-p)*ap 0
noncomputable def r1 (p : ℝ) : ℝ := R1 p/B1 p
noncomputable def r2 (p : ℝ) : ℝ := R2 p/B2 p
noncomputable def q (p : ℝ) : ℝ := (r1 p-r2 p)*((50/101 : ℚ) : ℝ)
noncomputable def rootFn (p : ℝ) : ℝ := B2 p-B1 p*Real.exp (1.01*(r1 p+r2 p))
def InBox (p : ℝ) : Prop := 0.53977416509 ≤ p ∧ p ≤ 0.53977416511

private theorem B1_pos {p : ℝ} (hp : InBox p) : 0 < B1 p := by
  rcases hp with ⟨h₁,h₂⟩
  unfold B1 a E d beta
  dyadic_interval [prec := 40]
private theorem B2_pos {p : ℝ} (hp : InBox p) : 0 < B2 p := by
  rcases hp with ⟨h₁,h₂⟩
  unfold B2 a E d beta
  dyadic_interval [prec := 40]

private theorem r1_bounds {p : ℝ} (hp : InBox p) :
    -0.04016795760 ≤ r1 p ∧ r1 p ≤ -0.04016795747 := by
  have hpos := B1_pos hp
  rcases hp with ⟨h₁,h₂⟩
  unfold r1
  constructor
  · apply (le_div_iff₀ hpos).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 45]
  · apply (div_le_iff₀ hpos).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 45]

private theorem r2_bounds {p : ℝ} (hp : InBox p) :
    -0.35977980858 ≤ r2 p ∧ r2 p ≤ -0.35977980847 := by
  have hpos := B2_pos hp
  rcases hp with ⟨h₁,h₂⟩
  unfold r2
  constructor
  · apply (le_div_iff₀ hpos).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 45]
  · apply (div_le_iff₀ hpos).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 45]

private theorem q_bounds {p : ℝ} (hp : InBox p) :
    0.15822368853 ≤ q p ∧ q p ≤ 0.15822368869 := by
  obtain ⟨h₁,h₂⟩ := r1_bounds hp
  obtain ⟨h₃,h₄⟩ := r2_bounds hp
  unfold q
  constructor <;> dyadic_interval [prec := 45]

private theorem root_left : rootFn 0.53977416509 < 0 := by
  have hpa : InBox 0.53977416509 := by norm_num [InBox]
  have h1 : -0.04016795752379635 ≤ r1 0.53977416509 := by
    unfold r1
    apply (le_div_iff₀ (B1_pos hpa)).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 78]
  have h2 : -0.35977980853325250 ≤ r2 0.53977416509 := by
    unfold r2
    apply (le_div_iff₀ (B2_pos hpa)).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 78]
  have h1' : r1 0.53977416509 ≤ -0.04016795752379632 := by
    unfold r1
    apply (div_le_iff₀ (B1_pos hpa)).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 78]
  have h2' : r2 0.53977416509 ≤ -0.35977980853325246 := by
    unfold r2
    apply (div_le_iff₀ (B2_pos hpa)).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 78]
  unfold rootFn B1 B2 a d beta E
  dyadic_interval [prec := 65]

private theorem root_right : 0 < rootFn 0.53977416511 := by
  have hpa : InBox 0.53977416511 := by norm_num [InBox]
  have h1 : -0.04016795754423427 ≤ r1 0.53977416511 := by
    unfold r1
    apply (le_div_iff₀ (B1_pos hpa)).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 78]
  have h2 : -0.35977980852282937 ≤ r2 0.53977416511 := by
    unfold r2
    apply (le_div_iff₀ (B2_pos hpa)).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 78]
  have h1' : r1 0.53977416511 ≤ -0.04016795754423423 := by
    unfold r1
    apply (div_le_iff₀ (B1_pos hpa)).mpr
    unfold B1 R1 ap a E d beta
    dyadic_interval [prec := 78]
  have h2' : r2 0.53977416511 ≤ -0.35977980852282933 := by
    unfold r2
    apply (div_le_iff₀ (B2_pos hpa)).mpr
    unfold B2 R2 ap a E d beta
    dyadic_interval [prec := 78]
  unfold rootFn B1 B2 a d beta E
  dyadic_interval [prec := 65]

theorem exists_root : ∃ p : ℝ, InBox p ∧ rootFn p = 0 := by
  have hc1 : Continuous B1 := by unfold B1; fun_prop
  have hc2 : Continuous B2 := by unfold B2; fun_prop
  have hR1 : Continuous R1 := by unfold R1; fun_prop
  have hR2 : Continuous R2 := by unfold R2; fun_prop
  have hr1 : ContinuousOn r1 (Set.Icc 0.53977416509 0.53977416511) :=
    hR1.continuousOn.div hc1.continuousOn (fun p hp => (B1_pos hp).ne')
  have hr2 : ContinuousOn r2 (Set.Icc 0.53977416509 0.53977416511) :=
    hR2.continuousOn.div hc2.continuousOn (fun p hp => (B2_pos hp).ne')
  have hc : ContinuousOn rootFn (Set.Icc 0.53977416509 0.53977416511) := by
    unfold rootFn
    exact hc2.continuousOn.sub (hc1.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hr1.add hr2))))
  have hmem := intermediate_value_Icc (by norm_num : (0.53977416509 : ℝ) ≤ 0.53977416511) hc
    (show 0 ∈ Set.Icc (rootFn 0.53977416509) (rootFn 0.53977416511) from ⟨root_left.le, root_right.le⟩)
  exact hmem


/-! ## Strict global noninvadability -/

noncomputable def gap (p t : ℝ) : ℝ :=
  p*a t+(1-p)*a (t-d)-B1 p*Real.exp (r1 p*t-0.5*q p*t^2)
noncomputable def slope (p t : ℝ) : ℝ :=
  p*ap t+(1-p)*ap (t-d)-B1 p*Real.exp (r1 p*t-0.5*q p*t^2)*(r1 p-q p*t)
noncomputable def curvature (p t : ℝ) : ℝ :=
  p*app t+(1-p)*app (t-d)-
    B1 p*Real.exp (r1 p*t-0.5*q p*t^2)*((r1 p-q p*t)^2-q p)

private theorem cert_left {p t : ℝ} (hp : InBox p) (htl : -6 ≤ t) (htr : t ≤ -0.4) :
    0 < gap p t := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rcases hp with ⟨hpl,hpu⟩
  unfold gap B1 a d beta E
  by_cases hm : t ≤ -3.2
  ·
    by_cases hm : t ≤ -4.6
    ·
      dyadic_interval [prec := 35]
    ·
      have hm' : -4.6 ≤ t := le_of_not_ge hm
      by_cases hm : t ≤ -3.9
      ·
        dyadic_interval [prec := 35]
      ·
        have hm' : -3.9 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ -3.55
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : -3.55 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
  ·
    have hm' : -3.2 ≤ t := le_of_not_ge hm
    by_cases hm : t ≤ -1.8
    ·
      by_cases hm : t ≤ -2.5
      ·
        by_cases hm : t ≤ -2.85
        ·
          by_cases hm : t ≤ -3.025
          ·
            by_cases hm : t ≤ -3.1125
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : -3.1125 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
          ·
            have hm' : -3.025 ≤ t := le_of_not_ge hm
            by_cases hm : t ≤ -2.9375
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : -2.9375 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
        ·
          have hm' : -2.85 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ -2.675
          ·
            by_cases hm : t ≤ -2.7625
            ·
              by_cases hm : t ≤ -2.80625
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -2.80625 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]
            ·
              have hm' : -2.7625 ≤ t := le_of_not_ge hm
              by_cases hm : t ≤ -2.71875
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -2.71875 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]
          ·
            have hm' : -2.675 ≤ t := le_of_not_ge hm
            by_cases hm : t ≤ -2.5875
            ·
              by_cases hm : t ≤ -2.63125
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -2.63125 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]
            ·
              have hm' : -2.5875 ≤ t := le_of_not_ge hm
              by_cases hm : t ≤ -2.54375
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -2.54375 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]
      ·
        have hm' : -2.5 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ -2.15
        ·
          by_cases hm : t ≤ -2.325
          ·
            by_cases hm : t ≤ -2.4125
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : -2.4125 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
          ·
            have hm' : -2.325 ≤ t := le_of_not_ge hm
            by_cases hm : t ≤ -2.2375
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : -2.2375 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
        ·
          have hm' : -2.15 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ -1.975
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : -1.975 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
    ·
      have hm' : -1.8 ≤ t := le_of_not_ge hm
      by_cases hm : t ≤ -1.1
      ·
        by_cases hm : t ≤ -1.45
        ·
          by_cases hm : t ≤ -1.625
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : -1.625 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
        ·
          have hm' : -1.45 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
      ·
        have hm' : -1.1 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ -0.75
        ·
          by_cases hm : t ≤ -0.925
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : -0.925 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
        ·
          have hm' : -0.75 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ -0.575
          ·
            by_cases hm : t ≤ -0.6625
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : -0.6625 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
          ·
            have hm' : -0.575 ≤ t := le_of_not_ge hm
            by_cases hm : t ≤ -0.4875
            ·
              by_cases hm : t ≤ -0.53125
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -0.53125 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]
            ·
              have hm' : -0.4875 ≤ t := le_of_not_ge hm
              by_cases hm : t ≤ -0.44375
              ·
                dyadic_interval [prec := 35]
              ·
                have hm' : -0.44375 ≤ t := le_of_not_ge hm
                dyadic_interval [prec := 35]

private theorem cert_mid {p t : ℝ} (hp : InBox p) (htl : 0.4 ≤ t) (htr : t ≤ 1.62) :
    0 < gap p t := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rcases hp with ⟨hpl,hpu⟩
  unfold gap B1 a d beta E
  by_cases hm : t ≤ 1.01
  ·
    by_cases hm : t ≤ 0.705
    ·
      by_cases hm : t ≤ 0.5525
      ·
        by_cases hm : t ≤ 0.47625
        ·
          by_cases hm : t ≤ 0.438125
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : 0.438125 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
        ·
          have hm' : 0.47625 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ 0.514375
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : 0.514375 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
      ·
        have hm' : 0.5525 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ 0.62875
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 0.62875 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
    ·
      have hm' : 0.705 ≤ t := le_of_not_ge hm
      by_cases hm : t ≤ 0.8575
      ·
        dyadic_interval [prec := 35]
      ·
        have hm' : 0.8575 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ 0.93375
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 0.93375 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
  ·
    have hm' : 1.01 ≤ t := le_of_not_ge hm
    by_cases hm : t ≤ 1.315
    ·
      by_cases hm : t ≤ 1.1625
      ·
        by_cases hm : t ≤ 1.08625
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 1.08625 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
      ·
        have hm' : 1.1625 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ 1.23875
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 1.23875 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
    ·
      have hm' : 1.315 ≤ t := le_of_not_ge hm
      by_cases hm : t ≤ 1.4675
      ·
        by_cases hm : t ≤ 1.39125
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 1.39125 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ 1.429375
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : 1.429375 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
      ·
        have hm' : 1.4675 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ 1.54375
        ·
          by_cases hm : t ≤ 1.505625
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : 1.505625 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
        ·
          have hm' : 1.54375 ≤ t := le_of_not_ge hm
          by_cases hm : t ≤ 1.581875
          ·
            dyadic_interval [prec := 35]
          ·
            have hm' : 1.581875 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]

private theorem cert_right {p t : ℝ} (hp : InBox p) (htl : 2.42 ≤ t) (htr : t ≤ 6) :
    0 < gap p t := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rcases hp with ⟨hpl,hpu⟩
  unfold gap B1 a d beta E
  by_cases hm : t ≤ 4.21
  ·
    by_cases hm : t ≤ 3.315
    ·
      by_cases hm : t ≤ 2.8675
      ·
        by_cases hm : t ≤ 2.64375
        ·
          by_cases hm : t ≤ 2.531875
          ·
            by_cases hm : t ≤ 2.4759375
            ·
              dyadic_interval [prec := 35]
            ·
              have hm' : 2.4759375 ≤ t := le_of_not_ge hm
              dyadic_interval [prec := 35]
          ·
            have hm' : 2.531875 ≤ t := le_of_not_ge hm
            dyadic_interval [prec := 35]
        ·
          have hm' : 2.64375 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]
      ·
        have hm' : 2.8675 ≤ t := le_of_not_ge hm
        dyadic_interval [prec := 35]
    ·
      have hm' : 3.315 ≤ t := le_of_not_ge hm
      dyadic_interval [prec := 35]
  ·
    have hm' : 4.21 ≤ t := le_of_not_ge hm
    dyadic_interval [prec := 35]

private theorem cert_curv0 {p t : ℝ} (hp : InBox p) (htl : -0.4 ≤ t) (htr : t ≤ 0.4) :
    0 < curvature p t := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rcases hp with ⟨hpl,hpu⟩
  unfold curvature B1 a app d beta E
  by_cases hm : t ≤ 0
  ·
    by_cases hm : t ≤ -0.2
    ·
      dyadic_interval [prec := 35]
    ·
      have hm' : -0.2 ≤ t := le_of_not_ge hm
      dyadic_interval [prec := 35]
  ·
    have hm' : 0 ≤ t := le_of_not_ge hm
    by_cases hm : t ≤ 0.2
    ·
      dyadic_interval [prec := 35]
    ·
      have hm' : 0.2 ≤ t := le_of_not_ge hm
      by_cases hm : t ≤ 0.3
      ·
        dyadic_interval [prec := 35]
      ·
        have hm' : 0.3 ≤ t := le_of_not_ge hm
        by_cases hm : t ≤ 0.35
        ·
          dyadic_interval [prec := 35]
        ·
          have hm' : 0.35 ≤ t := le_of_not_ge hm
          dyadic_interval [prec := 35]

private theorem cert_curvd {p t : ℝ} (hp : InBox p) (htl : 1.62 ≤ t) (htr : t ≤ 2.42) :
    0 < curvature p t := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rcases hp with ⟨hpl,hpu⟩
  unfold curvature B1 a app d beta E
  by_cases hm : t ≤ 2.02
  ·
    by_cases hm : t ≤ 1.82
    ·
      by_cases hm : t ≤ 1.72
      ·
        dyadic_interval [prec := 35]
      ·
        have hm' : 1.72 ≤ t := le_of_not_ge hm
        dyadic_interval [prec := 35]
    ·
      have hm' : 1.82 ≤ t := le_of_not_ge hm
      dyadic_interval [prec := 35]
  ·
    have hm' : 2.02 ≤ t := le_of_not_ge hm
    dyadic_interval [prec := 35]



private theorem a_zero : a 0 = 1 := by norm_num [a, E, beta]

private theorem a_deriv (t : ℝ) : HasDerivAt a (ap t) t := by
  have h := (((((hasDerivAt_id t).add_const beta).pow 2).const_mul (-0.5)).exp).const_add (1-E)
  convert h using 1
  · rfl
  · simp [ap, id]
    ring

private theorem ap_deriv (t : ℝ) : HasDerivAt ap (app t) t := by
  have h₁ := ((hasDerivAt_id t).add_const beta).neg
  have h₂ := (((hasDerivAt_id t).add_const beta).pow 2).const_mul (-0.5)
  convert h₁.mul h₂.exp using 1
  · rfl
  · simp [app, id]
    ring

private theorem exp_slope (p t : ℝ) :
    HasDerivAt (fun t => Real.exp (r1 p*t-0.5*q p*t^2))
      (Real.exp (r1 p*t-0.5*q p*t^2)*(r1 p-q p*t)) t := by
  have h₁ := (hasDerivAt_id t).const_mul (r1 p)
  have h₂ := ((hasDerivAt_id t).pow 2).const_mul (0.5*q p)
  convert (h₁.sub h₂).exp using 1
  · rfl
  · simp [id]
    ring

private theorem gap_deriv (p t : ℝ) : HasDerivAt (gap p) (slope p t) t := by
  have h₁ := (a_deriv t).const_mul p
  have h₂ := (a_deriv (t-d)).comp t ((hasDerivAt_id t).sub_const d)
  have h₃ := (exp_slope p t).const_mul (B1 p)
  convert (h₁.add (h₂.const_mul (1-p))).sub h₃ using 1
  · rfl
  · simp [slope, mul_assoc]

private theorem slope_deriv (p t : ℝ) : HasDerivAt (slope p) (curvature p t) t := by
  have h₁ := (ap_deriv t).const_mul p
  have h₂ := (ap_deriv (t-d)).comp t ((hasDerivAt_id t).sub_const d)
  have h₃ := ((exp_slope p t).const_mul (B1 p)).mul
    (((hasDerivAt_id t).const_mul (q p)).const_sub (r1 p))
  convert (h₁.add (h₂.const_mul (1-p))).sub h₃ using 1
  · rfl
  · simp only [curvature, id_eq, mul_one]
    ring

private theorem q_identity (p : ℝ) : d*q p = r1 p-r2 p := by
  unfold d q
  push_cast
  ring

private theorem exp_at_d (p : ℝ) :
    r1 p*d-0.5*q p*d^2 = 1.01*(r1 p+r2 p) := by
  have h := q_identity p
  unfold d at h ⊢
  linarith

private theorem r1_identity {p : ℝ} (hp : InBox p) : B1 p*r1 p = R1 p := by
  unfold r1
  field_simp [(B1_pos hp).ne']
private theorem r2_identity {p : ℝ} (hp : InBox p) : B2 p*r2 p = R2 p := by
  unfold r2
  field_simp [(B2_pos hp).ne']

private theorem gap_zero (p : ℝ) : gap p 0 = 0 := by
  simp [gap, B1, a_zero]
private theorem slope_zero {p : ℝ} (hp : InBox p) : slope p 0 = 0 := by
  simp [slope, r1_identity hp, R1]

private theorem root_identity {p : ℝ} (hr : rootFn p = 0) :
    B1 p*Real.exp (r1 p*d-0.5*q p*d^2) = B2 p := by
  rw [exp_at_d]
  unfold rootFn at hr
  linarith

private theorem gap_d {p : ℝ} (hr : rootFn p = 0) : gap p d = 0 := by
  unfold gap
  rw [root_identity hr, sub_self, a_zero]
  unfold B2
  ring
private theorem slope_d {p : ℝ} (hp : InBox p) (hr : rootFn p = 0) :
    slope p d = 0 := by
  unfold slope
  rw [root_identity hr, sub_self]
  have heq : r1 p-q p*d = r2 p := by linarith [q_identity p, mul_comm d (q p)]
  rw [heq, r2_identity hp]
  unfold R2
  ring

private theorem stationary_strict_minimum {f g : ℝ → ℝ} {l r u : ℝ}
    (hl : l ≤ r) (hu : r ≤ u) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : StrictMonoOn g (Set.Icc l u)) (hzero : g r = 0) {t : ℝ}
    (ht : t ∈ Set.Icc l u) (hne : t ≠ r) : f r < f t := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha : StrictAntiOn f (Set.Icc l r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn
      intro v hv
      rw [interior_Icc] at hv
      rw [(hf v).deriv, ← hzero]
      exact hg ⟨hv.1.le, hv.2.le.trans hu⟩ ⟨hl,hu⟩ hv.2
    exact ha ⟨ht.1,hlt.le⟩ ⟨hl,le_rfl⟩ hlt
  · have hm : StrictMonoOn f (Set.Icc r u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
      intro v hv
      rw [interior_Icc] at hv
      rw [(hf v).deriv, ← hzero]
      exact hg ⟨hl,hu⟩ ⟨hl.trans hv.1.le,hv.2.le⟩ hv.1
    exact hm ⟨le_rfl,hu⟩ ⟨hgt.le,ht.2⟩ hgt

private theorem minimum_zero {p t : ℝ} (hp : InBox p) (ht : t ∈ Set.Icc (-0.4) 0.4)
    (ht0 : t ≠ 0) : 0 < gap p t := by
  have hs : StrictMonoOn (slope p) (Set.Icc (-0.4) 0.4) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (slope_deriv p t).continuousAt)).continuousOn
    · intro t ht
      rw [(slope_deriv p t).deriv, interior_Icc] at *
      exact cert_curv0 hp ht.1.le ht.2.le
  rw [← gap_zero p]
  exact stationary_strict_minimum (by norm_num) (by norm_num) (gap_deriv p) hs
    (slope_zero hp) ht ht0

private theorem minimum_d {p t : ℝ} (hp : InBox p) (hr : rootFn p = 0)
    (ht : t ∈ Set.Icc 1.62 2.42) (htd : t ≠ d) : 0 < gap p t := by
  have hs : StrictMonoOn (slope p) (Set.Icc 1.62 2.42) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (slope_deriv p t).continuousAt)).continuousOn
    · intro t ht
      rw [(slope_deriv p t).deriv]
      rw [interior_Icc] at ht
      exact cert_curvd hp ht.1.le ht.2.le
  rw [← gap_d hr]
  exact stationary_strict_minimum (by norm_num [d]) (by norm_num [d])
    (gap_deriv p) hs (slope_d hp hr) ht htd

private theorem exponent_tail {p t : ℝ} (hp : InBox p) (ht : 6 ≤ |t|) :
    r1 p*t-0.5*q p*t^2 ≤ -2 := by
  obtain ⟨hrl,hru⟩ := r1_bounds hp
  obtain ⟨hql,hqu⟩ := q_bounds hp
  have habs : |r1 p| ≤ 0.041 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmul : r1 p*t ≤ 0.041 * |t| := calc
    _ ≤ |r1 p*t| := le_abs_self _
    _ = |r1 p| * |t| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hq : 0.158 ≤ q p := by linarith
  have hmul2 := mul_le_mul_of_nonneg_right hq (sq_nonneg t)
  have habssq : |t|^2 = t^2 := sq_abs _
  have h := mul_nonneg (show 0 ≤ |t|-6 by linarith) (show 0 ≤ 0.079*|t|+0.433 by linarith)
  nlinarith [hmul, hmul2, habssq, h]

private theorem gap_tail {p t : ℝ} (hp : InBox p) (ht : 6 ≤ |t|) : 0 < gap p t := by
  have hb1 : B1 p ≤ 1.132 := by
    rcases hp with ⟨hpl,hpu⟩
    unfold B1 a E d beta
    dyadic_interval [prec := 35]
  have hE : E < 0.46 := by unfold E; dyadic_interval [prec := 25]
  have hcap : Real.exp (r1 p*t-0.5*q p*t^2) ≤ 0.14 :=
    (Real.exp_le_exp.mpr (exponent_tail hp ht)).trans (by dyadic_interval [prec := 25])
  have hprod := mul_le_mul hb1 hcap (Real.exp_nonneg _) (by norm_num : 0 ≤ (1.132 : ℝ))
  have ha (v : ℝ) : 1-E ≤ a v := by
    unfold a
    linarith [Real.exp_pos (-0.5*(v+beta)^2)]
  have hp0 : 0 ≤ p := by rcases hp with ⟨h₁,h₂⟩; linarith
  have hp1 : 0 ≤ 1-p := by rcases hp with ⟨h₁,h₂⟩; linarith
  have h1 := mul_le_mul_of_nonneg_left (ha t) hp0
  have h2 := mul_le_mul_of_nonneg_left (ha (t-d)) hp1
  unfold gap
  linarith

theorem gap_positive {p t : ℝ} (hp : InBox p) (hr : rootFn p = 0)
    (ht0 : t ≠ 0) (htd : t ≠ d) : 0 < gap p t := by
  by_cases ht : 6 ≤ |t|
  · exact gap_tail hp ht
  have h := abs_lt.mp (lt_of_not_ge ht)
  by_cases h1 : t ≤ -0.4
  · exact cert_left hp h.1.le h1
  by_cases h2 : t ≤ 0.4
  · exact minimum_zero hp ⟨le_of_not_ge h1,h2⟩ ht0
  by_cases h3 : t ≤ 1.62
  · exact cert_mid hp (le_of_not_ge h2) h3
  by_cases h4 : t ≤ 2.42
  · exact minimum_d hp hr ⟨le_of_not_ge h3,h4⟩ htd
  · exact cert_right hp (le_of_not_ge h4) h.2.le



/-! ## Positive five-species equilibrium -/

/-- A uniform residual certificate for a five-by-five matrix close to the identity. -/
private theorem residual_bound {U : Matrix (Fin 5) (Fin 5) ℝ} {y : Fin 5 → ℝ}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hsmall : 5*ε < 1)
    (hU : ∀ i j, |U i j-(1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ ε)
    (hy : ∀ i, |(U *ᵥ y) i| ≤ δ) (i : Fin 5) :
    |y i| ≤ δ/(1-5*ε) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => |y j|)
  have hmax (j : Fin 5) : |y j| ≤ |y k| :=
    hk ▸ Finset.le_sup' (fun j => |y j|) (Finset.mem_univ j)
  have heq : y k = (U *ᵥ y) k - ((U-1) *ᵥ y) k := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp
  have hres : |((U-1) *ᵥ y) k| ≤ 5*ε*|y k| := by
    rw [Matrix.mulVec, dotProduct]
    calc
      |∑ j, (U-1) k j * y j| ≤ ∑ j, |(U-1) k j * y j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 5, ε*|y k| := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, Matrix.sub_apply]
        exact mul_le_mul (hU k j) (hmax j) (abs_nonneg _) hε
      _ = 5*ε*|y k| := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hineq : |y k| ≤ δ+5*ε*|y k| := calc
    _ = |(U *ᵥ y) k - ((U-1) *ᵥ y) k| := congrArg abs heq
    _ ≤ |(U *ᵥ y) k| + |((U-1) *ᵥ y) k| := abs_sub _ _
    _ ≤ _ := add_le_add (hy k) hres
  apply (hmax i).trans
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

private theorem near_identity_det_ne_zero {U : Matrix (Fin 5) (Fin 5) ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : 5*ε < 1)
    (hU : ∀ i j, |U i j-(1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ ε) :
    U.det ≠ 0 := by
  intro hd
  obtain ⟨y, hny, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := residual_bound hε hsmall hU (δ := 0) (y := y)
    (fun i => by rw [hy]; simp)
  apply hny
  ext i
  have hi : |y i| ≤ 0 := by simpa using h i
  exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))

noncomputable def traits : Fin 5 → ℝ := ![-2.6, 0.1, 0.6, 1.6, 2.45]
noncomputable def A : Matrix (Fin 5) (Fin 5) ℝ := fun i j => a (traits i-traits j)
noncomputable def K (p : ℝ) : Fin 5 → ℝ := fun i => Real.exp (-0.5*q p*(traits i)^2)
noncomputable def W : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-1.2021648783, -6.5020270997, 9.9145488491, -14.1451623663, 14.7984271304;
    6.3804825620, 11.2856715232, -19.0949511500, 31.2123771636, -35.1783610408;
    -5.9244523880, -5.3351527634, 10.6598605923, -24.2147053666, 29.8204192469;
    1.8385843759, -0.2398289749, 1.0302598785, 4.3526986586, -8.5342260546;
    -0.7562675393, 0.4818558651, -1.5322745510, 1.1857687602, 1.2593257703]

noncomputable def x0 : Fin 5 → ℝ := ![0.0873319832, 0.0658575753, 0.3311397281, 0.0854072248, 0.3008456869]

noncomputable def Vre : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-0.186438278, 0.374901842, 0.374901842, -0.530637567, -0.530637567;
    -0.140594230, -0.206307036, -0.206307036, 0.781401625, 0.781401625;
    -0.706924523, -0.653765417, -0.653765417, -0.245021596, -0.245021596;
    -0.182329260, 0.022475818, 0.022475818, -0.105627672, -0.105627672;
    -0.642252124, 0.326216293, 0.326216293, 0.067546074, 0.067546074]

noncomputable def Vim : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0.000000000, -0.413521523, 0.413521523, 0.076327757, -0.076327757;
    0.000000000, -0.203581398, 0.203581398, 0.000000000, -0.000000000;
    0.000000000, 0.000000000, -0.000000000, -0.139321592, 0.139321592;
    0.000000000, 0.207188257, -0.207188257, 0.080723906, -0.080723906;
    0.000000000, 0.164870113, -0.164870113, -0.018089572, 0.018089572]

noncomputable def Zre : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-0.369169381, -0.410688190, -0.450511659, -0.584897119, -0.698029155;
    0.058695887, -0.209786849, -0.380106197, -0.574733601, 0.610428195;
    0.058695887, -0.209786849, -0.380106197, -0.574733601, 0.610428195;
    -0.187041424, 0.436646117, -0.166364469, -0.073796440, 0.162777398;
    -0.187041424, 0.436646117, -0.166364469, -0.073796440, 0.162777398]

noncomputable def Zim : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-0.000000000, 0.000000000, -0.000000000, 0.000000000, -0.000000000;
    0.649923354, 0.425644570, 0.097794858, -0.501143563, -0.247214768;
    -0.649923354, -0.425644570, -0.097794858, 0.501143563, 0.247214768;
    -0.990107059, -1.258429740, 0.369633704, -4.310614911, 1.379785103;
    0.990107059, 1.258429740, -0.369633704, 4.310614911, -1.379785103]


private theorem sum_fin5 {R : Type*} [AddCommMonoid R] (f : Fin 5 → R) :
    ∑ i, f i = f 0+f 1+f 2+f 3+f 4 := by
  simp [Fin.sum_univ_succ]
  abel

-- Reduce finite matrices and vectors to their scalar entries.
macro "expand_entries" : tactic =>
  `(tactic| simp only [sum_fin5, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ,
    Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.isValue,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
    Matrix.one_apply, Pi.sub_apply, Pi.zero_apply, Matrix.sub_apply,
    ite_true, ite_false, W, A, K, x0, traits, a, beta, E])

private theorem W_A_close (i j : Fin 5) :
    |(W*A) i j-(1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ 0.0000002 := by
  rw [abs_le]
  fin_cases i <;> fin_cases j <;> expand_entries <;>
    constructor <;> dyadic_interval [prec := 55]

private theorem W_residual_close {p : ℝ} (hp : InBox p) (i : Fin 5) :
    |(W *ᵥ (K p-A *ᵥ x0)) i| ≤ 0.0000002 := by
  obtain ⟨hql,hqu⟩ := q_bounds hp
  rw [abs_le]
  fin_cases i <;> expand_entries <;>
    constructor <;> dyadic_interval [prec := 55]

private theorem A_det_ne_zero : A.det ≠ 0 := by
  have h := near_identity_det_ne_zero (by norm_num : 0 ≤ (0.0000002 : ℝ))
    (by norm_num) W_A_close
  rw [Matrix.det_mul] at h
  exact (mul_ne_zero_iff.mp h).2

noncomputable def pop (p : ℝ) : Fin 5 → ℝ := A⁻¹ *ᵥ K p

theorem pop_equilibrium (p : ℝ) : A *ᵥ pop p = K p := by
  rw [pop, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr A_det_ne_zero),
    Matrix.one_mulVec]

private theorem pop_close {p : ℝ} (hp : InBox p) (i : Fin 5) :
    |pop p i-x0 i| ≤ 0.0000004 := by
  have hm : (W*A) *ᵥ (pop p-x0) = W *ᵥ (K p-A *ᵥ x0) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, pop_equilibrium]
  have h := residual_bound (by norm_num : 0 ≤ (0.0000002 : ℝ))
    (by norm_num) W_A_close (y := pop p-x0) (δ := 0.0000002)
    (fun j => by rw [hm]; exact W_residual_close hp j) i
  exact h.trans (by norm_num)

private theorem pop_pos {p : ℝ} (hp : InBox p) (i : Fin 5) : 0 < pop p i := by
  have h := (abs_le.mp (pop_close hp i)).1
  have hx : (0.0000004 : ℝ) < x0 i := by fin_cases i <;> norm_num [x0]
  linarith only [h, hx]

private theorem K_pos (p : ℝ) (i : Fin 5) : 0 < K p i := Real.exp_pos _

noncomputable def ratio (p : ℝ) (i : Fin 5) : ℝ := pop p i/K p i



/-! ## Five-species spectral stability -/

noncomputable def ratio0 : Fin 5 → ℝ :=
  ![0.149084435,0.065909697,0.340706257,0.104580490,0.483700692]

theorem ratio_bounds {p : ℝ} (hp : InBox p) (i : Fin 5) :
    ratio0 i-0.000001 ≤ ratio p i ∧ ratio p i ≤ ratio0 i+0.000001 := by
  obtain ⟨hql,hqu⟩ := q_bounds hp
  have h := abs_le.mp (pop_close hp i)
  have hl : x0 i-0.0000004 ≤ pop p i := by linarith only [h.1]
  have hu : pop p i ≤ x0 i+0.0000004 := by linarith only [h.2]
  unfold ratio
  constructor
  · apply (le_div_iff₀ (K_pos p i)).mpr
    apply le_trans _ hl
    fin_cases i <;> simp only [ratio0] <;> expand_entries <;> dyadic_interval [prec := 55]
  · apply (div_le_iff₀ (K_pos p i)).mpr
    apply hu.trans
    fin_cases i <;> simp only [ratio0] <;> expand_entries <;> dyadic_interval [prec := 55]

noncomputable def Jreal (p : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => -ratio p i*A i j
noncomputable def J (p : ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => (Jreal p i j : ℂ)
noncomputable def V : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => ⟨Vre i j,Vim i j⟩
noncomputable def Z : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => ⟨Zre i j,Zim i j⟩
noncomputable def Mre (p : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Zre*Jreal p*Vre-Zim*Jreal p*Vim
noncomputable def Mim (p : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Zre*Jreal p*Vim+Zim*Jreal p*Vre

private theorem Mre_eq (p : ℝ) (i j : Fin 5) :
    ((Z*J p*V) i j).re = Mre p i j := by
  simp only [Mre, Matrix.sub_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, J, V, Z,
    mul_zero, sub_zero, zero_add]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul]

private theorem Mim_eq (p : ℝ) (i j : Fin 5) :
    ((Z*J p*V) i j).im = Mim p i j := by
  simp only [Mim, Matrix.add_apply, Matrix.mul_apply, Complex.im_sum, Complex.re_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, J, V, Z,
    mul_zero, sub_zero, zero_add]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]

-- Give the interval tactic separate tight bounds for the five abundance ratios.
macro "ratio_hypotheses" p:ident hp:ident : tactic =>
  `(tactic| (
    obtain ⟨h0l,h0u⟩ := ratio_bounds $hp (0 : Fin 5)
    have hb0l : 0.149083435 ≤ ratio $p 0 := by convert h0l using 1; norm_num [ratio0]
    have hb0u : ratio $p 0 ≤ 0.149085435 := by convert h0u using 1; norm_num [ratio0]
    obtain ⟨h1l,h1u⟩ := ratio_bounds $hp (1 : Fin 5)
    have hb1l : 0.065908697 ≤ ratio $p 1 := by convert h1l using 1; norm_num [ratio0]
    have hb1u : ratio $p 1 ≤ 0.065910697 := by convert h1u using 1; norm_num [ratio0]
    obtain ⟨h2l,h2u⟩ := ratio_bounds $hp (2 : Fin 5)
    have hb2l : 0.340705257 ≤ ratio $p 2 := by convert h2l using 1; norm_num [ratio0]
    have hb2u : ratio $p 2 ≤ 0.340707257 := by convert h2u using 1; norm_num [ratio0]
    obtain ⟨h3l,h3u⟩ := ratio_bounds $hp (3 : Fin 5)
    have hb3l : 0.104579490 ≤ ratio $p 3 := by convert h3l using 1; norm_num [ratio0]
    have hb3u : ratio $p 3 ≤ 0.104581490 := by convert h3u using 1; norm_num [ratio0]
    obtain ⟨h4l,h4u⟩ := ratio_bounds $hp (4 : Fin 5)
    have hb4l : 0.483699692 ≤ ratio $p 4 := by convert h4l using 1; norm_num [ratio0]
    have hb4u : ratio $p 4 ≤ 0.483701692 := by convert h4u using 1; norm_num [ratio0]
  ))

private theorem J_bound {p : ℝ} (hp : InBox p) (i j : Fin 5) : ‖J p i j‖ ≤ 0.8 := by
  have hR0 : 0 ≤ ratio p i := (div_pos (pop_pos hp i) (K_pos p i)).le
  have hR1 : ratio p i ≤ 0.485 := (ratio_bounds hp i).2.trans (by
    fin_cases i <;> norm_num [ratio0])
  have he1 : E < 1 := by unfold E; dyadic_interval [prec := 20]
  have he2 : 0.45 < E := by unfold E; dyadic_interval [prec := 20]
  have ha0 : 0 ≤ A i j := by
    unfold A a
    linarith [Real.exp_pos (-0.5*(traits i-traits j+beta)^2)]
  have ha1 : A i j ≤ 1.55 := by
    unfold A a
    have h := Real.exp_le_one_iff.mpr
      (show -0.5*(traits i-traits j+beta)^2 ≤ 0 by nlinarith [sq_nonneg (traits i-traits j+beta)])
    linarith
  rw [J, Complex.norm_real, Real.norm_eq_abs, Jreal, abs_mul, abs_neg,
    abs_of_nonneg hR0, abs_of_nonneg ha0]
  exact (mul_le_mul hR1 ha1 ha0 (by norm_num)).trans (by norm_num)

private theorem Mdiag {p : ℝ} (hp : InBox p) (i : Fin 5) :
    ((Z*J p*V) i i).re ≤ -0.007 := by
  ratio_hypotheses p hp
  rw [Mre_eq]
  fin_cases i <;> simp only [Mre, Matrix.sub_apply, Vre, Vim, Zre, Zim] <;>
    expand_entries <;> simp only [Jreal] <;> expand_entries <;> dyadic_interval [prec := 45]

private theorem Moff_re {p : ℝ} (hp : InBox p) (i j : Fin 5) (hij : i ≠ j) :
    |((Z*J p*V) i j).re| ≤ 0.0001 := by
  ratio_hypotheses p hp
  rw [Mre_eq, abs_le]
  fin_cases i <;> fin_cases j <;> try (exfalso; exact hij rfl)
  all_goals
    simp only [Mre, Matrix.sub_apply, Vre, Vim, Zre, Zim]
    expand_entries
    simp only [Jreal]
    expand_entries
    constructor <;> dyadic_interval [prec := 45]

private theorem Moff_im {p : ℝ} (hp : InBox p) (i j : Fin 5) (hij : i ≠ j) :
    |((Z*J p*V) i j).im| ≤ 0.0001 := by
  ratio_hypotheses p hp
  rw [Mim_eq, abs_le]
  fin_cases i <;> fin_cases j <;> try (exfalso; exact hij rfl)
  all_goals
    simp only [Mim, Matrix.add_apply, Vre, Vim, Zre, Zim]
    expand_entries
    simp only [Jreal]
    expand_entries
    constructor <;> dyadic_interval [prec := 45]

private theorem Moff {p : ℝ} (hp : InBox p) (i j : Fin 5) (hij : i ≠ j) :
    ‖(Z*J p*V) i j‖ ≤ 0.0002 := by
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith only [Moff_re hp i j hij, Moff_im hp i j hij])

private theorem T_close (i j : Fin 5) :
    ‖(Z*V-1) i j‖ ≤ 0.0000002 := by
  have hre : |((Z*V-1) i j).re| ≤ 0.0000001 := by
    rw [abs_le]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Complex.sub_re, Complex.re_sum,
        Complex.mul_re, Z, V, Zre, Zim, Vre, Vim] <;>
      expand_entries <;> simp only [Complex.one_re, Complex.zero_re] <;>
      constructor <;> dyadic_interval [prec := 50]
  have him : |((Z*V-1) i j).im| ≤ 0.0000001 := by
    rw [abs_le]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Complex.sub_im, Complex.im_sum,
        Complex.mul_im, Z, V, Zre, Zim, Vre, Vim] <;>
      expand_entries <;> simp only [Complex.one_im, Complex.zero_im] <;>
      constructor <;> dyadic_interval [prec := 50]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith only [hre,him])



private theorem erased_sum_bound {f : Fin 5 → ℝ} {i : Fin 5} {c : ℝ}
    (h : ∀ j, j ≠ i → f j ≤ c) :
    ∑ j ∈ Finset.univ.erase i, f j ≤ 4*c := by
  calc
    _ ≤ ∑ _ ∈ Finset.univ.erase i, c :=
      Finset.sum_le_sum (fun j hj => h j (Finset.ne_of_mem_erase hj))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
      norm_num

/-- An eigenvalue of a five-by-five matrix with entries of norm at most 0.8 has norm at most 4. -/
private theorem root_norm_bound {J : Matrix (Fin 5) (Fin 5) ℂ}
    (hJ : ∀ i j, ‖J i j‖ ≤ 0.8) {z : ℂ} (hz : J.charpoly.eval z = 0) : ‖z‖ ≤ 4 := by
  by_contra! hlarge
  rw [Matrix.eval_charpoly] at hz
  apply det_ne_zero_of_sum_row_lt_diag (A := Matrix.scalar (Fin 5) z-J) _ hz
  intro i
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖(Matrix.scalar (Fin 5) z-J) i j‖ ≤ 4*0.8 :=
    erased_sum_bound (fun j hj => by
      simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Ne.symm hj] using hJ i j)
  have hdiag : ‖z‖ - ‖J i i‖ ≤ ‖z-J i i‖ := norm_sub_norm_le _ _
  have heq : (Matrix.scalar (Fin 5) z-J) i i = z-J i i := by
    simp [Matrix.scalar_apply]
  rw [heq]
  linarith [hJ i i]

/-- Approximate complex diagonalization, checked by row diagonal dominance. -/
private theorem stability_certificate {J Z V : Matrix (Fin 5) (Fin 5) ℂ}
    (hJ : ∀ i j, ‖J i j‖ ≤ 0.8)
    (hT : ∀ i j, ‖(Z*V-1) i j‖ ≤ 0.0000002)
    (hdiag : ∀ i, ((Z*J*V) i i).re ≤ -0.007)
    (hoff : ∀ i j, i ≠ j → ‖(Z*J*V) i j‖ ≤ 0.0002)
    {z : ℂ} (hz : J.charpoly.eval z = 0) : z.re < 0 := by
  have hn := root_norm_bound hJ hz
  by_contra! hzr
  let C : Matrix (Fin 5) (Fin 5) ℂ := Z*(Matrix.scalar (Fin 5) z-J)*V
  have hC : C.det = 0 := by
    rw [Matrix.eval_charpoly] at hz
    simp only [C, Matrix.det_mul, hz, mul_zero, zero_mul]
  have heq (i j : Fin 5) :
      C i j = z*(1 : Matrix (Fin 5) (Fin 5) ℂ) i j-(Z*J*V) i j +
        z*(Z*V-1) i j := by
    have he : Z*Matrix.scalar (Fin 5) z*V = z • (Z*V) := by
      rw [mul_assoc, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.mul_smul]
    unfold C
    rw [Matrix.mul_sub, Matrix.sub_mul, he]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have herror (i j : Fin 5) : ‖z*(Z*V-1) i j‖ ≤ 4*0.0000002 := by
    rw [norm_mul]
    exact mul_le_mul hn (hT i j) (norm_nonneg _) (by norm_num)
  have hdiagC (i : Fin 5) : 0.007-4*0.0000002 ≤ ‖C i i‖ := by
    have h := Complex.re_le_norm (z-(Z*J*V) i i)
    simp only [Complex.sub_re] at h
    have hc := norm_sub_norm_le (z-(Z*J*V) i i) (-z*(Z*V-1) i i)
    rw [show z-(Z*J*V) i i-(-z*(Z*V-1) i i) = C i i by
      rw [heq, Matrix.one_apply_eq, mul_one]; ring] at hc
    rw [neg_mul, norm_neg] at hc
    linarith [hdiag i, herror i i]
  have hoffC (i j : Fin 5) (hij : j ≠ i) : ‖C i j‖ ≤ 0.0002+4*0.0000002 := by
    rw [heq, Matrix.one_apply_ne (Ne.symm hij), mul_zero, zero_sub]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add (hoff i j hij.symm) (herror i j))
  apply det_ne_zero_of_sum_row_lt_diag (A := C) _ hC
  intro i
  have hsum := erased_sum_bound (i := i) (fun j hj => hoffC i j hj)
  linarith [hdiagC i]

theorem five_species_stable {p : ℝ} (hp : InBox p) {z : ℂ}
    (hz : (J p).charpoly.eval z = 0) : z.re < 0 := by
  exact stability_certificate (J_bound hp) T_close (Mdiag hp) (Moff hp) hz



/-! ## Formulation in the paper’s model -/

namespace Model
noncomputable def capacity (k v : ℝ) : ℝ := Real.exp (-(v ^ 2) / (2 * k))
noncomputable def competition (b v u : ℝ) : ℝ :=
  1 + Real.exp (-((v - u + b) ^ 2) / 2) - Real.exp (-(b ^ 2) / 2)
def IsPositiveEquilibrium {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  Function.Injective u ∧ (∀ i, 0 < x i) ∧
    ∀ i, ∑ j, x j * competition b (u i) (u j) = capacity k (u i)
noncomputable def ecologicalJacobian {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ((-(x i / capacity k (u i)) * competition b (u i) (u j) : ℝ) : ℂ)
def IsStableEquilibrium {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  IsPositiveEquilibrium k b u x ∧
    ∀ z : ℂ, (ecologicalJacobian k b u x).charpoly.eval z = 0 → z.re < 0
def IsStrictESS {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  IsStableEquilibrium k b u x ∧
    ∀ v : ℝ, (∀ i, v ≠ u i) → capacity k v < ∑ j, x j * competition b v (u j)

/-- The scalar upper bound restricted to ESS coalitions with at least two species. -/
def MultispeciesBound : Prop :=
  ∀ (k b : ℝ), 0 < k → 0 ≤ b →
    ∀ (n m : ℕ) (u x : Fin n → ℝ) (v y : Fin m → ℝ), 2 ≤ n →
      IsStrictESS k b u x → IsStableEquilibrium k b v y → m ≤ 2 * n

end Model

noncomputable def k (p : ℝ) : ℝ := (q p)⁻¹
noncomputable def u (p : ℝ) : ℝ := -r1 p/q p
noncomputable def residents (p : ℝ) : Fin 2 → ℝ := ![u p,u p+d]
noncomputable def cap (p v : ℝ) : ℝ := Real.exp (-0.5*q p*v^2)
noncomputable def total (p : ℝ) : ℝ := cap p (u p)/B1 p
noncomputable def essPop (p : ℝ) : Fin 2 → ℝ :=
  ![total p*p,total p*(1-p)]

private theorem q_pos {p : ℝ} (hp : InBox p) : 0 < q p :=
  lt_of_lt_of_le (by norm_num) (q_bounds hp).1
private theorem k_pos {p : ℝ} (hp : InBox p) : 0 < k p := inv_pos.mpr (q_pos hp)
private theorem cap_pos (p v : ℝ) : 0 < cap p v := Real.exp_pos _
private theorem total_pos {p : ℝ} (hp : InBox p) : 0 < total p :=
  div_pos (cap_pos p _) (B1_pos hp)
private theorem capacity_model {p : ℝ} (hp : InBox p) (v : ℝ) :
    Model.capacity (k p) v = cap p v := by
  unfold Model.capacity k cap
  congr 1
  field_simp [(q_pos hp).ne']
  ring
private theorem competition_model (v w : ℝ) :
    Model.competition beta v w = a (v-w) := by
  unfold Model.competition a E beta
  have he : Real.exp (-(1.25 : ℝ)^2/2) = Real.exp (-0.78125) := by norm_num
  rw [he]
  have heq : -((v-w+1.25)^2)/2 = -0.5*(v-w+1.25)^2 := by ring
  rw [heq]
  ring

private theorem cap_translate {p : ℝ} (hp : InBox p) (t : ℝ) :
    cap p (u p+t) = cap p (u p)*Real.exp (r1 p*t-0.5*q p*t^2) := by
  unfold cap
  rw [← Real.exp_add]
  congr 1
  have hu : q p*u p = -r1 p := by unfold u; field_simp [(q_pos hp).ne']
  linear_combination -t*hu

private theorem total_B1 {p : ℝ} (hp : InBox p) : total p*B1 p = cap p (u p) := by
  unfold total
  field_simp [(B1_pos hp).ne']

private theorem total_B2 {p : ℝ} (hp : InBox p) (hr : rootFn p = 0) :
    total p*B2 p = cap p (u p+d) := by
  rw [cap_translate hp, ← root_identity hr, ← mul_assoc, total_B1 hp]

private theorem ess_injective (p : ℝ) : Function.Injective (residents p) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [residents, d] at hij

private theorem ess_pop_pos {p : ℝ} (hp : InBox p) (i : Fin 2) : 0 < essPop p i := by
  have hp0 : 0 < p := by obtain ⟨h,_⟩ := hp; linarith
  have hp1 : 0 < 1-p := by obtain ⟨_,h⟩ := hp; linarith
  fin_cases i
  · exact mul_pos (total_pos hp) hp0
  · exact mul_pos (total_pos hp) hp1

private theorem ess_eq {p : ℝ} (hp : InBox p) (hr : rootFn p = 0) (i : Fin 2) :
    ∑ j, essPop p j*a (residents p i-residents p j) = cap p (residents p i) := by
  fin_cases i
  · simp [Fin.sum_univ_two, essPop, residents, a_zero]
    rw [← total_B1 hp]
    unfold B1
    ring
  · simp [Fin.sum_univ_two, essPop, residents, a_zero]
    rw [← total_B2 hp hr]
    unfold B2
    ring

private theorem ess_uninvadable {p : ℝ} (hp : InBox p) (hr : rootFn p = 0)
    {v : ℝ} (hv : ∀ i, v ≠ residents p i) :
    cap p v < ∑ j, essPop p j*a (v-residents p j) := by
  let t := v-u p
  have ht0 : t ≠ 0 := by
    have h := hv 0
    exact sub_ne_zero.mpr h
  have htd : t ≠ d := by
    intro h
    apply hv 1
    change v = u p+d
    dsimp [t] at h
    linarith
  have hg := gap_positive hp hr ht0 htd
  have hmul := mul_pos (total_pos hp) hg
  unfold gap at hmul
  have hv' : v = u p+t := by dsimp [t]; ring
  rw [hv', cap_translate hp]
  simp only [Fin.sum_univ_two, essPop, residents, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show u p+t-u p=t by ring, show u p+t-(u p+d)=t-d by ring]
  have hprod : total p * B1 p = cap p (u p) := total_B1 hp
  linear_combination hmul - Real.exp (r1 p*t-0.5*q p*t^2)*hprod

private theorem quadratic_stable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z^2+(a:ℂ)*z+(b:ℂ)=0) : z.re < 0 := by
  by_contra! h
  have hi := congrArg Complex.im hz
  simp [pow_two, Complex.mul_im, Complex.add_im] at hi
  have him : (2*z.re+a)*z.im=0 := by linarith
  have hz0 := (mul_eq_zero.mp him).resolve_left (show 2*z.re+a ≠ 0 by positivity)
  have he := congrArg Complex.re hz
  simp [pow_two, Complex.mul_re, Complex.add_re, hz0] at he
  nlinarith [sq_nonneg z.re, mul_nonneg ha.le h]

private theorem det_pair_pos : 0 < 1-a (-d)*a d := by
  unfold a d beta E
  dyadic_interval [prec := 30]

private theorem pair_spectral {p : ℝ} (hp : InBox p) (z : ℂ)
    (hz : (Model.ecologicalJacobian (k p) beta (residents p) (essPop p)).charpoly.eval z=0) :
    z.re < 0 := by
  let s0 := essPop p 0/cap p (residents p 0)
  let s1 := essPop p 1/cap p (residents p 1)
  have hs0 : 0 < s0 := div_pos (ess_pop_pos hp _) (cap_pos p _)
  have hs1 : 0 < s1 := div_pos (ess_pop_pos hp _) (cap_pos p _)
  have hJ : Model.ecologicalJacobian (k p) beta (residents p) (essPop p) =
      !![((-s0:ℝ):ℂ), ((-s0*a (-d):ℝ):ℂ); ((-s1*a d:ℝ):ℂ), ((-s1:ℝ):ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Model.ecologicalJacobian, capacity_model hp, competition_model, s0, s1, residents, a_zero]
  rw [hJ, Matrix.eval_charpoly] at hz
  simp [Matrix.det_fin_two, Matrix.scalar_apply] at hz
  have heq : z^2+((s0+s1:ℝ):ℂ)*z+((s0*s1*(1-a (-d)*a d):ℝ):ℂ)=0 := by
    push_cast
    linear_combination hz
  exact quadratic_stable (add_pos hs0 hs1) (mul_pos (mul_pos hs0 hs1) det_pair_pos) heq

theorem two_species_ESS {p : ℝ} (hp : InBox p) (hr : rootFn p = 0) :
    Model.IsStrictESS (k p) beta (residents p) (essPop p) := by
  refine ⟨⟨⟨ess_injective p, ess_pop_pos hp, ?_⟩, pair_spectral hp⟩, ?_⟩
  · intro i
    simpa only [competition_model, capacity_model hp] using ess_eq hp hr i
  · intro v hv
    simpa only [competition_model, capacity_model hp] using ess_uninvadable hp hr hv

private theorem traits_injective : Function.Injective traits := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [traits] at hij

theorem five_species_equilibrium {p : ℝ} (hp : InBox p) :
    Model.IsStableEquilibrium (k p) beta traits (pop p) := by
  refine ⟨⟨traits_injective,pop_pos hp,?_⟩, ?_⟩
  · intro i
    have h := congrFun (pop_equilibrium p) i
    simpa [Matrix.mulVec, dotProduct, A, K, capacity_model hp, cap, competition_model,
      mul_comm] using h
  · intro z hz
    have hJ : Model.ecologicalJacobian (k p) beta traits (pop p) = J p := by
      ext i j
      simp [Model.ecologicalJacobian, capacity_model hp, competition_model, J, Jreal,
        ratio, A, K, cap]
    exact five_species_stable hp (hJ ▸ hz)

theorem not_multispeciesBound : ¬ Model.MultispeciesBound := by
  intro h
  obtain ⟨p,hp,hr⟩ := exists_root
  have he := h (k p) beta (k_pos hp) (by norm_num [beta]) 2 5
    (residents p) (essPop p) traits (pop p) (by decide)
    (two_species_ESS hp hr) (five_species_equilibrium hp)
  omega



private theorem pop_ratio_mul (p : ℝ) (i : Fin 5) : pop p i = ratio p i*K p i := by
  unfold ratio
  rw [div_mul_cancel₀ _ (K_pos p i).ne']

/-- An unused trait has positive fitness at the five-species equilibrium. -/
theorem five_species_nonESS {p : ℝ} (hp : InBox p) :
    (∀ i, (-1.9 : ℝ) ≠ traits i) ∧
      ∑ j, pop p j * Model.competition beta (-1.9) (traits j) <
        Model.capacity (k p) (-1.9) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [traits]
  · obtain ⟨hql,hqu⟩ := q_bounds hp
    ratio_hypotheses p hp
    simp only [pop_ratio_mul, competition_model, capacity_model hp, cap]
    expand_entries
    dyadic_interval [prec := 45]

/-- Each species lies in the invasion window of another species at monomorphic equilibrium. -/
theorem five_species_invasion_windows {p : ℝ} (hp : InBox p) (i : Fin 5) :
    ∃ j : Fin 5, i ≠ j ∧
      Model.capacity (k p) (traits j) * Model.competition beta (traits i) (traits j) <
        Model.capacity (k p) (traits i) := by
  obtain ⟨hql,hqu⟩ := q_bounds hp
  simp only [capacity_model hp, competition_model, cap]
  fin_cases i
  · refine ⟨4, by decide, ?_⟩
    expand_entries
    dyadic_interval [prec := 45]
  · refine ⟨0, by decide, ?_⟩
    expand_entries
    dyadic_interval [prec := 45]
  · refine ⟨0, by decide, ?_⟩
    expand_entries
    dyadic_interval [prec := 45]
  · refine ⟨2, by decide, ?_⟩
    expand_entries
    dyadic_interval [prec := 45]
  · refine ⟨3, by decide, ?_⟩
    expand_entries
    dyadic_interval [prec := 45]

/-- Explicit existence of a two-species ESS and a five-species invadable equilibrium in one model. -/
theorem counterexample :
    ∃ (k b : ℝ) (u x : Fin 2 → ℝ) (v y : Fin 5 → ℝ),
      0 < k ∧ 0 ≤ b ∧
      Model.IsStrictESS k b u x ∧ Model.IsStableEquilibrium k b v y ∧
      (∃ w : ℝ, (∀ i, w ≠ v i) ∧
        ∑ j, y j * Model.competition b w (v j) < Model.capacity k w) ∧
      (∀ i, ∃ j, i ≠ j ∧ Model.capacity k (v j) * Model.competition b (v i) (v j) <
        Model.capacity k (v i)) := by
  obtain ⟨p,hp,hr⟩ := exists_root
  exact ⟨k p,beta,residents p,essPop p,traits,pop p,k_pos hp,by norm_num [beta],
    two_species_ESS hp hr,five_species_equilibrium hp,
    ⟨-1.9,(five_species_nonESS hp).1,(five_species_nonESS hp).2⟩,
    five_species_invasion_windows hp⟩



/-! ## Neighborhood invader conditions for both ESS residents -/

noncomputable def den (D t : ℝ) : ℝ := 1-a (t-D)*a (D-t)
noncomputable def adjLeft (D t : ℝ) : ℝ := a t-a (t-D)*a D
noncomputable def adjRight (D t : ℝ) : ℝ := a (-t)-a (-D)*a (D-t)
noncomputable def schur (D t : ℝ) : ℝ :=
  den D 0*den D t-adjLeft D t*adjRight D t
noncomputable def den' (D t : ℝ) : ℝ :=
  -ap (t-D)*a (D-t)+a (t-D)*ap (D-t)
noncomputable def den'' (D t : ℝ) : ℝ :=
  -app (t-D)*a (D-t)+2*ap (t-D)*ap (D-t)-a (t-D)*app (D-t)
noncomputable def adjLeft' (D t : ℝ) : ℝ := ap t-ap (t-D)*a D
noncomputable def adjLeft'' (D t : ℝ) : ℝ := app t-app (t-D)*a D
noncomputable def adjRight' (D t : ℝ) : ℝ := -ap (-t)+a (-D)*ap (D-t)
noncomputable def adjRight'' (D t : ℝ) : ℝ := app (-t)-a (-D)*app (D-t)
noncomputable def schur' (D t : ℝ) : ℝ :=
  den D 0*den' D t-adjLeft' D t*adjRight D t-adjLeft D t*adjRight' D t
noncomputable def schur'' (D t : ℝ) : ℝ :=
  den D 0*den'' D t-adjLeft'' D t*adjRight D t-
    2*adjLeft' D t*adjRight' D t-adjLeft D t*adjRight'' D t

private theorem den_deriv (D t : ℝ) : HasDerivAt (den D) (den' D t) t := by
  have hl := (a_deriv (t-D)).comp t ((hasDerivAt_id t).sub_const D)
  have hr := (a_deriv (D-t)).comp t ((hasDerivAt_id t).const_sub D)
  convert (hl.mul hr).const_sub 1 using 1
  · rfl
  · simp [den', id]
    ring

private theorem den'_deriv (D t : ℝ) : HasDerivAt (den' D) (den'' D t) t := by
  have hl := (a_deriv (t-D)).comp t ((hasDerivAt_id t).sub_const D)
  have hr := (a_deriv (D-t)).comp t ((hasDerivAt_id t).const_sub D)
  have hl' := (ap_deriv (t-D)).comp t ((hasDerivAt_id t).sub_const D)
  have hr' := (ap_deriv (D-t)).comp t ((hasDerivAt_id t).const_sub D)
  convert (hl'.neg.mul hr).add (hl.mul hr') using 1
  · rfl
  · simp [den'', id]
    ring

private theorem adjLeft_deriv (D t : ℝ) : HasDerivAt (adjLeft D) (adjLeft' D t) t := by
  have hl := (a_deriv (t-D)).comp t ((hasDerivAt_id t).sub_const D)
  convert (a_deriv t).sub (hl.mul_const (a D)) using 1
  · rfl
  · simp [adjLeft']

private theorem adjLeft'_deriv (D t : ℝ) : HasDerivAt (adjLeft' D) (adjLeft'' D t) t := by
  have hl := (ap_deriv (t-D)).comp t ((hasDerivAt_id t).sub_const D)
  convert (ap_deriv t).sub (hl.mul_const (a D)) using 1
  · rfl
  · simp [adjLeft'']

private theorem adjRight_deriv (D t : ℝ) : HasDerivAt (adjRight D) (adjRight' D t) t := by
  have hl := (a_deriv (-t)).comp t ((hasDerivAt_id t).neg)
  have hr := (a_deriv (D-t)).comp t ((hasDerivAt_id t).const_sub D)
  convert hl.sub (hr.const_mul (a (-D))) using 1
  · rfl
  · simp [adjRight']

private theorem adjRight'_deriv (D t : ℝ) : HasDerivAt (adjRight' D) (adjRight'' D t) t := by
  have hl := (ap_deriv (-t)).comp t ((hasDerivAt_id t).neg)
  have hr := (ap_deriv (D-t)).comp t ((hasDerivAt_id t).const_sub D)
  convert hl.neg.add (hr.const_mul (a (-D))) using 1
  · rfl
  · simp [adjRight'', sub_eq_add_neg]

private theorem schur_deriv (D t : ℝ) : HasDerivAt (schur D) (schur' D t) t := by
  convert ((den_deriv D t).const_mul (den D 0)).sub
      ((adjLeft_deriv D t).mul (adjRight_deriv D t)) using 1
  · rfl
  · unfold schur'
    ring

private theorem schur'_deriv (D t : ℝ) : HasDerivAt (schur' D) (schur'' D t) t := by
  convert ((den'_deriv D t).const_mul (den D 0)).sub
      ((adjLeft'_deriv D t).mul (adjRight_deriv D t)) |>.sub
      ((adjLeft_deriv D t).mul (adjRight'_deriv D t)) using 1
  · rfl
  · unfold schur''
    ring

private theorem schur_zero (D : ℝ) : schur D 0 = 0 := by
  simp [schur, den, adjLeft, adjRight, a_zero]

private theorem schur'_zero (D : ℝ) : schur' D 0 = 0 := by
  simp [schur', den, den', adjLeft, adjLeft', adjRight, adjRight', a_zero]
  ring

private theorem schur''_pos {D t : ℝ} (hD : D=d ∨ D= -d)
    (hl : -0.01 ≤ t) (hu : t ≤ 0.01) : 0 < schur'' D t := by
  rcases hD with rfl | rfl <;>
    unfold schur'' den den'' adjLeft adjLeft' adjLeft'' adjRight adjRight' adjRight''
      a ap app E d beta <;>
    dyadic_interval [prec := 35]

private theorem local_den_pos {D t : ℝ} (hD : D=d ∨ D= -d)
    (hl : -0.01 ≤ t) (hu : t ≤ 0.01) : 0 < den D t := by
  rcases hD with rfl | rfl <;> unfold den a E d beta <;> dyadic_interval [prec := 35]

private theorem local_adjRight_pos {D t : ℝ} (hD : D=d ∨ D= -d)
    (hl : -0.01 ≤ t) (hu : t ≤ 0.01) : 0 < adjRight D t := by
  rcases hD with rfl | rfl <;> unfold adjRight a E d beta <;> dyadic_interval [prec := 35]

private theorem local_schur_pos {D t : ℝ} (hD : D=d ∨ D= -d)
    (hl : -0.01 ≤ t) (hu : t ≤ 0.01) (ht : t ≠ 0) : 0 < schur D t := by
  have hs : StrictMonoOn (schur' D) (Set.Icc (-0.01) 0.01) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr (fun t => (schur'_deriv D t).continuousAt)).continuousOn
    · intro t ht
      rw [(schur'_deriv D t).deriv]
      rw [interior_Icc] at ht
      exact schur''_pos hD ht.1.le ht.2.le
  rw [← schur_zero D]
  exact stationary_strict_minimum (by norm_num) (by norm_num) (schur_deriv D) hs
    (schur'_zero D) ⟨hl,hu⟩ ht

/-- If the modified pair has reached an ecological equilibrium, the replaced ESS
trait has positive invasion fitness. -/
private theorem nis_algebra {D t x y X Y Ku Kv Kw : ℝ} (hD : D=d ∨ D= -d)
    (htl : -0.01 ≤ t) (htu : t ≤ 0.01) (ht : t ≠ 0) (hx : 0 < x)
    (he0 : x+a (-D)*y=Ku) (he1 : a D*x+y=Kv)
    (he2 : X+a (t-D)*Y=Kw) (he3 : a (D-t)*X+Y=Kv)
    (hess : Kw<a t*x+a (t-D)*y) : a (-t)*X+a (-D)*Y < Ku := by
  have hden := local_den_pos hD htl htu
  have hR := local_adjRight_pos hD htl htu
  have hschur := local_schur_pos hD htl htu ht
  have hxy : y-Y = a (D-t)*X-a D*x := by linarith only [he1,he3]
  have hI : den D t*X < adjLeft D t*x := by
    unfold den adjLeft
    have hm := congrArg (fun z => a (t-D)*z) hxy
    nlinarith only [hess, he2, hm]
  have hmul := mul_lt_mul_of_pos_left hI hR
  have hmul2 := mul_pos hx hschur
  have hgoal : adjRight D t*X < den D 0*x := by
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    unfold schur at hmul2
    nlinarith [hmul, hmul2]
  unfold adjRight den at hgoal
  rw [zero_sub, sub_zero] at hgoal
  have hm := congrArg (fun z => a (-D)*z) hxy
  nlinarith only [hgoal, he0, hm]


private theorem ordered_nis {p base D x y : ℝ}
    (hD : D=d ∨ D= -d) (hx : 0 < x) (hy : 0 < y)
    (he0 : x+a (-D)*y=cap p base) (he1 : a D*x+y=cap p (base+D))
    (hess : ∀ t : ℝ, t ≠ 0 → t ≠ D →
      cap p (base+t) < a t*x+a (t-D)*y) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 0.01 ∧ ∀ t : ℝ, |t| < ε → t ≠ 0 →
      ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧
        X+a (t-D)*Y=cap p (base+t) ∧ a (D-t)*X+Y=cap p (base+D) ∧
        a (-t)*X+a (-D)*Y < cap p base := by
  let X : ℝ → ℝ := fun t =>
    (cap p (base+t)-a (t-D)*cap p (base+D))/den D t
  let Y : ℝ → ℝ := fun t => cap p (base+D)-a (D-t)*X t
  have hden0 := local_den_pos hD (t := 0) (by norm_num) (by norm_num)
  have hX0 : X 0 = x := by
    dsimp [X]
    apply (div_eq_iff hden0.ne').mpr
    rw [add_zero, zero_sub]
    unfold den
    rw [zero_sub, sub_zero]
    have h := congrArg (fun z => a (-D)*z) he1
    nlinarith only [he0,h]
  have hY0 : Y 0 = y := by
    dsimp [Y]
    rw [sub_zero,hX0]
    linarith only [he1]
  have ha : Continuous a := by unfold a; fun_prop
  have hc : Continuous (cap p) := by unfold cap; fun_prop
  have hdcont : Continuous (den D) := by unfold den; fun_prop
  have hX : ContinuousAt X 0 := by
    dsimp only [X]
    apply ContinuousAt.div
    · have hbase : Continuous (fun t : ℝ => base+t) := continuous_const.add continuous_id
      have hshift : Continuous (fun t : ℝ => t-D) := continuous_id.sub continuous_const
      exact ((hc.comp hbase).sub ((ha.comp hshift).mul continuous_const)).continuousAt
    · exact hdcont.continuousAt
    · exact hden0.ne'
  have hY : ContinuousAt Y 0 := by
    dsimp only [Y]
    have hshift : Continuous (fun t : ℝ => D-t) := continuous_const.sub continuous_id
    exact continuousAt_const.sub ((ha.comp hshift).continuousAt.mul hX)
  have hevX : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < X t :=
    continuousAt_const.eventually_lt hX (by simpa only [hX0] using hx)
  have hevY : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Y t :=
    continuousAt_const.eventually_lt hY (by simpa only [hY0] using hy)
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp (hevX.and hevY)
  refine ⟨min ε 0.01,lt_min hε (by norm_num),min_le_right _ _,?_⟩
  intro t ht hne
  have hdist : dist t 0 < ε := by rw [Real.dist_eq,sub_zero]; exact ht.trans_le (min_le_left _ _)
  have hpos := hnear hdist
  have ht' := abs_lt.mp (ht.trans_le (min_le_right _ _))
  have hDabs : |D|=2.02 := by rcases hD with rfl | rfl <;> norm_num [d]
  have hneD : t ≠ D := by intro h; rw [h,hDabs] at ht; linarith [min_le_right ε (0.01 : ℝ)]
  have hden := local_den_pos hD ht'.1.le ht'.2.le
  have heX : X t+a (t-D)*Y t=cap p (base+t) := by
    dsimp [Y,X]
    field_simp [hden.ne']
    unfold den
    ring
  have heY : a (D-t)*X t+Y t=cap p (base+D) := by dsimp [Y]; ring
  exact ⟨X t,Y t,hpos.1,hpos.2,heX,heY,
    nis_algebra hD ht'.1.le ht'.2.le hne hx he0 he1 heX heY (hess t hne hneD)⟩

/-- For a small replacement of resident i, the two-species community
has a positive ecological equilibrium that the original trait can invade. -/
def Model.IsNISAt (k b : ℝ) (u : Fin 2 → ℝ) (i : Fin 2) : Prop :=
  ∃ ε > 0, ∀ w : ℝ, |w-u i| < ε → w ≠ u i →
    ∃ x : Fin 2 → ℝ, Model.IsPositiveEquilibrium k b (Function.update u i w) x ∧
      ∑ j, x j * Model.competition b (u i) (Function.update u i w j) <
        Model.capacity k (u i)

theorem two_species_NIS {p : ℝ} (hp : InBox p) (hr : rootFn p = 0) (i : Fin 2) :
    Model.IsNISAt (k p) beta (residents p) i := by
  have he0 : essPop p 0+a (-d)*essPop p 1=cap p (u p) := by
    have h := ess_eq hp hr 0
    simpa [Fin.sum_univ_two, residents, a_zero, mul_comm] using h
  have he1 : a d*essPop p 0+essPop p 1=cap p (u p+d) := by
    have h := ess_eq hp hr 1
    simpa [Fin.sum_univ_two, residents, a_zero, mul_comm] using h
  fin_cases i
  · have hg (t : ℝ) (ht : t ≠ 0) (hD : t ≠ d) :
        cap p (u p+t) < a t*essPop p 0+a (t-d)*essPop p 1 := by
      have h := ess_uninvadable hp hr (v := u p+t) (by
        intro i; fin_cases i
        · simp [residents, ht]
        · simpa [residents] using hD)
      rw [Fin.sum_univ_two] at h
      simp only [residents,Matrix.cons_val_zero,Matrix.cons_val_one] at h
      rw [show u p+t-u p=t by ring,show u p+t-(u p+d)=t-d by ring] at h
      simpa only [mul_comm] using h
    obtain ⟨ε,hε,hε',h⟩ := ordered_nis (Or.inl rfl) (ess_pop_pos hp 0) (ess_pop_pos hp 1)
      he0 he1 hg
    refine ⟨ε,hε,?_⟩
    intro w hw hne
    let t := w-u p
    have ht : |t| < ε := hw
    have hnt : t ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨X,Y,hX,hY,hXe,hYe,hI⟩ := h t ht hnt
    have ht' := abs_lt.mp (ht.trans_le hε')
    have hwd : w ≠ u p+d := by intro hh; dsimp [t] at ht'; rw [hh] at ht'; unfold d at ht'; linarith [ht'.2]
    refine ⟨![X,Y],⟨?_,?_,?_⟩,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [residents] at hij; exfalso; exact hwd (by first | exact hij | exact hij.symm))
    · intro j
      fin_cases j <;> assumption
    · intro j
      fin_cases j
      · simp [Function.update, residents, Fin.sum_univ_two, competition_model,capacity_model hp,a_zero]
        have htw : u p+t=w := by dsimp [t]; ring
        rw [htw] at hXe
        have h : t-d=w-(u p+d) := by dsimp [t]; ring
        rw [h] at hXe
        linarith only [hXe]
      · simp [Function.update, residents, Fin.sum_univ_two, competition_model,capacity_model hp,a_zero]
        have h : d-t=u p+d-w := by dsimp [t]; ring
        rw [h] at hYe
        linarith only [hYe]
    · simp [Function.update, residents, Fin.sum_univ_two, competition_model,capacity_model hp]
      have h : -t=u p-w := by dsimp [t]; ring
      rw [h] at hI
      simpa only [mul_comm] using hI
  · have hg (t : ℝ) (ht : t ≠ 0) (hD : t ≠ -d) :
        cap p (u p+d+t) < a t*essPop p 1+a (t- -d)*essPop p 0 := by
      have h := ess_uninvadable hp hr (v := u p+d+t) (by
        intro i; fin_cases i
        · intro hh
          apply hD
          change u p+d+t=u p at hh
          linarith
        · simpa [residents] using ht)
      rw [Fin.sum_univ_two] at h
      simp only [residents,Matrix.cons_val_zero,Matrix.cons_val_one] at h
      rw [show u p+d+t-u p=t- -d by ring,show u p+d+t-(u p+d)=t by ring] at h
      linarith only [h, mul_comm (essPop p 0) (a (t- -d)),
        mul_comm (essPop p 1) (a t)]
    have h0 : essPop p 1+a (- -d)*essPop p 0=cap p (u p+d) := by
      rw [neg_neg]
      linarith only [he1]
    have h1 : a (-d)*essPop p 1+essPop p 0=cap p (u p+d+ -d) := by
      rw [show u p+d+ -d=u p by ring]
      linarith only [he0]
    obtain ⟨ε,hε,hε',h⟩ := ordered_nis (Or.inr rfl) (ess_pop_pos hp 1) (ess_pop_pos hp 0)
      h0 h1 hg
    refine ⟨ε,hε,?_⟩
    intro w hw hne
    let t := w-(u p+d)
    have ht : |t| < ε := hw
    have hnt : t ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨X,Y,hX,hY,hXe,hYe,hI⟩ := h t ht hnt
    have ht' := abs_lt.mp (ht.trans_le hε')
    have hwd : w ≠ u p := by intro hh; dsimp [t] at ht'; rw [hh] at ht'; unfold d at ht'; linarith [ht'.1]
    refine ⟨![Y,X],⟨?_,?_,?_⟩,?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [residents] at hij; exfalso; exact hwd (by first | exact hij | exact hij.symm))
    · intro j
      fin_cases j <;> assumption
    · intro j
      fin_cases j
      · simp [Function.update, residents, Fin.sum_univ_two, competition_model,capacity_model hp,a_zero]
        have h : -d-t=u p-w := by dsimp [t]; ring
        rw [h,show u p+d+ -d=u p by ring] at hYe
        linarith only [hYe]
      · simp [Function.update, residents, Fin.sum_univ_two, competition_model,capacity_model hp,a_zero]
        have htw : u p+d+t=w := by dsimp [t]; ring
        rw [htw,show t- -d=w-u p by dsimp [t]; ring] at hXe
        linarith only [hXe]
    · simp [Function.update, residents,Fin.sum_univ_two,competition_model,capacity_model hp]
      rw [show -t=u p+d-w by dsimp [t]; ring,neg_neg] at hI
      linarith only [hI, mul_comm Y (a d), mul_comm X (a (u p+d-w))]


/-- The counterexample also has the neighborhood invader property at both ESS peaks. -/
theorem counterexample_with_NIS :
    ∃ (k b : ℝ) (u x : Fin 2 → ℝ) (v y : Fin 5 → ℝ),
      0 < k ∧ 0 ≤ b ∧
      Model.IsStrictESS k b u x ∧ (∀ i, Model.IsNISAt k b u i) ∧
      Model.IsStableEquilibrium k b v y ∧
      (∃ w : ℝ, (∀ i, w ≠ v i) ∧
        ∑ j, y j * Model.competition b w (v j) < Model.capacity k w) ∧
      (∀ i, ∃ j, i ≠ j ∧ Model.capacity k (v j) * Model.competition b (v i) (v j) <
        Model.capacity k (v i)) := by
  obtain ⟨p,hp,hr⟩ := exists_root
  exact ⟨k p,beta,residents p,essPop p,traits,pop p,k_pos hp,by norm_num [beta],
    two_species_ESS hp hr,two_species_NIS hp hr,five_species_equilibrium hp,
    ⟨-1.9,(five_species_nonESS hp).1,(five_species_nonESS hp).2⟩,
    five_species_invasion_windows hp⟩


end MultispeciesHypersaturation
