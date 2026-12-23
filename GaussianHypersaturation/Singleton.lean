module

public import Mathlib
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public meta import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational

@[expose] public section

/-!
# Counterexample to the unrestricted scalar hypersaturation bound

The model is the scalar Lotka–Volterra competition model of Honasoge et al.,
*Hyper Diversity, Species Richness, and Community Structure in ESS and Non-ESS
Communities* (2025), equations (3)–(5).

<https://doi.org/10.1007/s13235-025-00646-2>

We use `σ_K² = 15/8`, `σ_α² = 1`, `β = 5/4`, `K_max = r = 1`.
There is a globally strictly uninvadable singleton equilibrium at
`essTrait = k*b*E`, and a positive, strictly linearly stable non-ESS equilibrium
at traits `(-0.55, 0.30, 1.27)`. The singleton is a neighborhood invader
strategy and its symmetric nearby traits mutually invade.

The two final theorems negate the global scalar bound and its singleton
specialization with additional invasion hypotheses. The spectral criterion for
stability is the usual sufficient condition from the linearization theorem for
smooth ODEs. The model-dependent local coexistence bound near a singularity
is a separate statement.

All real exponential inequalities are checked by Mathlib's dyadic interval
tactic. The global ESS and NIS properties use derivative inequalities over real
intervals.
-/

open scoped Matrix BigOperators

namespace HypersaturationCounterexample

set_option maxHeartbeats 1500000

/-! ## Parameters and strict global uninvadability -/

noncomputable def k : ℝ := 15 / 8
noncomputable def b : ℝ := 5 / 4
noncomputable def E : ℝ := Real.exp (-0.78125)
noncomputable def capacity (v : ℝ) : ℝ := Real.exp (-(v ^ 2) / (2 * k))
noncomputable def competition (v u : ℝ) : ℝ :=
  1 + Real.exp (-((v - u + b) ^ 2) / 2) - E

noncomputable def bell (t : ℝ) : ℝ := Real.exp (-(t ^ 2) / 2)
noncomputable def c : ℝ := 1 - E
noncomputable def p (t : ℝ) : ℝ := bell t / (c + bell t)
noncomputable def q : ℝ := 8 / 15
noncomputable def F (t : ℝ) : ℝ := t * (q - p t)
noncomputable def gap (t : ℝ) : ℝ :=
  Real.log (c + bell t) + (t-b)^2 / (2*k) + b*E*(t-b)
noncomputable def essTrait : ℝ := k*b*E

private theorem k_pos : 0 < k := by norm_num [k]
private theorem E_pos : 0 < E := Real.exp_pos _
private theorem E_lt : E < 0.459 := by
  unfold E
  dyadic_interval [prec := 20]

private theorem bell_pos (t : ℝ) : 0 < bell t := Real.exp_pos _
private theorem c_pos : 0 < c := by unfold c; linarith [E_lt]
private theorem c_bell_pos (t : ℝ) : 0 < c + bell t :=
  add_pos c_pos (bell_pos t)
private theorem bell_b : bell b = E := by norm_num [bell, b, E]
private theorem p_b : p b = E := by
  rw [p, bell_b]
  simp [c]
private theorem p_neg (t : ℝ) : p (-t) = p t := by
  simp [p, bell]
private theorem p_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    p y ≤ p x := by
  have hbell : bell y ≤ bell x := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ y+x by linarith)]
  apply (div_le_div_iff₀ (c_bell_pos y) (c_bell_pos x)).mpr
  nlinarith [mul_nonneg c_pos.le (sub_nonneg.mpr hbell)]

private theorem p_bound {t R P : ℝ} (hBell : bell t ≤ R)
    (hP : P * (0.541 + R) ≥ R) : p t ≤ P := by
  have hR : 0 < R := (bell_pos t).trans_le hBell
  have hden : 0 < 0.541 + R := by linarith
  have hc : 0.541 ≤ c := by unfold c; linarith [E_lt]
  calc
    p t ≤ R / (c + R) := by
      apply (div_le_div_iff₀ (c_bell_pos t) (by linarith [c_pos])).mpr
      nlinarith [mul_nonneg c_pos.le (sub_nonneg.mpr hBell)]
    _ ≤ R / (0.541 + R) := by
      apply div_le_div_of_nonneg_left hR.le hden
      linarith
    _ ≤ P := (div_le_iff₀ hden).mpr (by linarith)

private theorem p_0_bound : p 0 ≤ 1000/1541 := by
  apply p_bound (R := 1)
  · simp [bell]
  · norm_num
private theorem p_34_bound : p 0.75 ≤ 756/1297 := by
  apply p_bound (R := 0.756)
  · have h : Real.exp (-0.28125) < 0.756 := by dyadic_interval [prec := 20]
    exact le_of_lt (by convert h using 1; norm_num [bell])
  · norm_num
private theorem p_1_bound : p 1 ≤ 607/1148 := by
  apply p_bound (R := 0.607)
  · have h : Real.exp (-0.5) < 0.607 := by dyadic_interval [prec := 20]
    exact le_of_lt (by convert h using 1; norm_num [bell])
  · norm_num

private theorem Fb_lower : b*(q-0.459) < F b := by
  rw [F, p_b]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left E_lt q) (by norm_num [b])

private theorem Fb_pos : 0 < F b :=
  lt_trans (by norm_num [q, b]) Fb_lower

private theorem F_lt {t : ℝ} (ht : t < b) : F t < F b := by
  by_cases ht0 : 0 ≤ t
  · rw [F, F, p_b]
    have hp := p_antitone ht0 ht.le
    rw [p_b] at hp
    have hqe : 0 < q-E := by unfold q; linarith [E_lt]
    calc
      t * (q-p t) ≤ t * (q-E) := mul_le_mul_of_nonneg_left (by linarith) ht0
      _ < b * (q-E) := mul_lt_mul_of_pos_right ht hqe
  · let z := -t
    have hz : 0 < z := by dsimp [z]; linarith
    have hF : F t = z * (p z - q) := by simp [F, z, p_neg]; ring
    rw [hF]
    by_cases hsmall : z ≤ 0.75
    · have hp := (p_antitone (by norm_num : (0 : ℝ) ≤ 0) hz.le).trans p_0_bound
      apply lt_trans _ Fb_lower
      calc
        z * (p z-q) ≤ z * ((1000/1541 : ℝ)-q) :=
          mul_le_mul_of_nonneg_left (by linarith) hz.le
        _ ≤ 0.75 * ((1000/1541 : ℝ)-q) :=
          mul_le_mul_of_nonneg_right hsmall (by norm_num [q])
        _ < b*(q-0.459) := by norm_num [q,b]
    · by_cases hmid : z ≤ 1
      · have hp := (p_antitone (by norm_num : (0 : ℝ) ≤ 0.75)
          (le_of_not_ge hsmall)).trans p_34_bound
        apply lt_trans _ Fb_lower
        calc
          z*(p z-q) ≤ z*((756/1297 : ℝ)-q) :=
            mul_le_mul_of_nonneg_left (by linarith) hz.le
          _ ≤ 1*((756/1297 : ℝ)-q) :=
            mul_le_mul_of_nonneg_right hmid (by norm_num [q])
          _ < b*(q-0.459) := by norm_num [q,b]
      · have hp := (p_antitone (by norm_num : (0 : ℝ) ≤ 1)
          (le_of_not_ge hmid)).trans p_1_bound
        have hq : p z - q < 0 := by unfold q; linarith
        exact (mul_neg_of_pos_of_neg hz hq).trans Fb_pos

private theorem F_gt {t : ℝ} (ht : b < t) : F b < F t := by
  have hb : 0 < b := by norm_num [b]
  have hp := p_antitone hb.le ht.le
  rw [p_b] at hp
  have hqe : 0 < q-E := by unfold q; linarith [E_lt]
  rw [F, F, p_b]
  calc
    b*(q-E) < t*(q-E) := mul_lt_mul_of_pos_right ht hqe
    _ ≤ t*(q-p t) := mul_le_mul_of_nonneg_left (by linarith) (hb.trans ht).le

private theorem bell_deriv (t : ℝ) : HasDerivAt bell (-t * bell t) t := by
  have h := ((((hasDerivAt_id t).pow 2).neg).div_const 2).exp
  convert h using 1
  · rfl
  · simp [bell, id]
    ring

private theorem gap_deriv (t : ℝ) : HasDerivAt gap (F t - F b) t := by
  have hlog := ((bell_deriv t).const_add c).log (ne_of_gt (c_bell_pos t))
  have hquad := (((hasDerivAt_id t).sub_const b).pow 2).div_const (2*k)
  have hlin := ((hasDerivAt_id t).sub_const b).const_mul (b*E)
  have hh := (hlog.add hquad).add hlin
  convert hh using 1
  · rfl
  · simp only [id_eq]
    rw [F, F, p_b, p]
    have h := ne_of_gt (c_bell_pos t)
    unfold q k
    field_simp
    ring

private theorem gap_b : gap b = 0 := by simp [gap, bell_b, c]
private theorem gap_positive {t : ℝ} (ht : t ≠ b) : 0 < gap t := by
  have hcont : Continuous gap := continuous_iff_continuousAt.mpr fun t =>
    (gap_deriv t).continuousAt
  rcases lt_or_gt_of_ne ht with h | h
  · have ha : StrictAntiOn gap (Set.Iic b) := by
      apply strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn
      intro t ht
      rw [(gap_deriv t).deriv]
      rw [interior_Iic] at ht
      exact sub_neg.mpr (F_lt ht)
    simpa [gap_b] using ha (show t ∈ Set.Iic b from h.le)
      (show b ∈ Set.Iic b from Set.mem_Iic.mpr le_rfl) h
  · have hm : StrictMonoOn gap (Set.Ici b) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
      intro t ht
      rw [(gap_deriv t).deriv]
      rw [interior_Ici] at ht
      exact sub_pos.mpr (F_gt ht)
    simpa [gap_b] using hm (show b ∈ Set.Ici b from Set.mem_Ici.mpr le_rfl)
      (show t ∈ Set.Ici b from h.le) h

theorem capacity_pos (v : ℝ) : 0 < capacity v := Real.exp_pos _
theorem competition_self (v : ℝ) : competition v v = 1 := by
  unfold competition
  rw [sub_self, zero_add, show Real.exp (-(b^2)/2) = E from bell_b]
  ring

theorem strict_uninvadable {v : ℝ} (hv : v ≠ essTrait) :
    capacity v < capacity essTrait * competition v essTrait := by
  let t := v-essTrait+b
  have ht : t ≠ b := by dsimp [t]; intro h; apply hv; linarith
  have hcomp : competition v essTrait = c+bell t := by
    unfold competition c bell t
    ring
  have hpos : 0 < competition v essTrait := hcomp ▸ c_bell_pos t
  apply (Real.log_lt_log_iff (capacity_pos v)
    (mul_pos (capacity_pos _) hpos)).mp
  rw [Real.log_mul (ne_of_gt (capacity_pos _)) (ne_of_gt hpos)]
  unfold capacity
  rw [Real.log_exp, Real.log_exp, hcomp]
  have h := gap_positive ht
  unfold gap at h
  have htb : t-b = v-essTrait := by dsimp [t]; ring
  rw [htb] at h
  have hh : -(essTrait ^ 2) / (2*k) + Real.log (c + bell t) - (-(v ^ 2) / (2*k)) =
      Real.log (c + bell t) + (v-essTrait)^2 / (2*k) + b*E*(v-essTrait) := by
    unfold essTrait k
    ring
  apply sub_pos.mp
  rw [hh]
  exact h

/-! ## Positive three-species equilibrium and spectral stability -/

noncomputable def traits : Fin 3 → ℝ := ![-0.55, 0.30, 1.27]
noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => competition (traits i) (traits j)
noncomputable def K : Fin 3 → ℝ := fun i => capacity (traits i)

private theorem A_explicit : A =
    !![1, 1 + Real.exp (-0.08) - E, 1 + Real.exp (-0.16245) - E;
      1 + Real.exp (-2.205) - E, 1, 1 + Real.exp (-0.0392) - E;
      1 + Real.exp (-4.71245) - E, 1 + Real.exp (-2.4642) - E, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, traits, competition, b, E]

private theorem K_explicit : K =
    ![Real.exp ((-121/1500 : ℚ) : ℝ), Real.exp (-0.024),
      Real.exp ((-16129/37500 : ℚ) : ℝ)] := by
  ext i
  fin_cases i <;> norm_num [K, traits, capacity, k]

noncomputable def D : ℝ := A.det
noncomputable def N (i : Fin 3) : ℝ := A.cramer K i
noncomputable def x (i : Fin 3) : ℝ := N i / D

-- Expand the Cramer determinants for certified interval arithmetic.
macro "expand_certificate" : tactic =>
  `(tactic| (simp only [D, N, Matrix.cramer_apply, Matrix.det_fin_three,
    A_explicit, K_explicit, Matrix.updateCol_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.empty_val',
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.reduceEq, ite_true, ite_false, E]))

theorem D_pos : 0 < D := by
  expand_certificate
  dyadic_interval [prec := 25]

theorem N_pos (i : Fin 3) : 0 < N i := by
  fin_cases i <;> expand_certificate <;> dyadic_interval [prec := 25]

theorem trace_margin :
    0 < N 0 * K 1 * K 2 + N 1 * K 0 * K 2 + N 2 * K 0 * K 1 -
      D * K 0 * K 1 * K 2 := by
  expand_certificate
  dyadic_interval [prec := 25]


theorem traits_injective : Function.Injective traits := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [traits] at hij

theorem K_pos (i : Fin 3) : 0 < K i := Real.exp_pos _
theorem x_pos (i : Fin 3) : 0 < x i := div_pos (N_pos i) D_pos

theorem equilibrium (i : Fin 3) :
    ∑ j, x j * A i j = K i := by
  have h := congrFun (Matrix.mulVec_cramer A K) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  unfold x N D
  simp_rw [div_mul_eq_mul_div, mul_comm (A.cramer K _)]
  rw [← Finset.sum_div, h, mul_comm A.det, mul_div_cancel_right₀ _ (show A.det ≠ 0 from ne_of_gt D_pos)]

noncomputable def J : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => ((-(x i / K i) * A i j : ℝ) : ℂ)

private theorem J_apply (i j : Fin 3) :
    J i j = -(x i / K i : ℝ) * (A i j : ℂ) := by
  simp [J]

private theorem J_root : (Matrix.scalar (Fin 3) (-1 : ℂ) - J).det = 0 := by
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := fun i => (x i : ℂ)) (i := 0)
  · ext i
    rw [Matrix.sub_mulVec]
    rw [Matrix.scalar_apply, Matrix.diagonal_const_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.zero_apply, Pi.sub_apply, J_apply]
    have h : ∑ j, (A i j : ℂ) * (x j : ℂ) = (K i : ℂ) := by
      exact_mod_cast (by simpa only [mul_comm (A i _)] using equilibrium i :
        ∑ j, A i j * x j = K i)
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, h]
    push_cast
    field_simp [ne_of_gt (K_pos i)]
    ring
  · exact mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (ne_of_gt (x_pos 0)))

private theorem charpoly_factor (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h : (Matrix.scalar (Fin 3) (-1 : ℂ) - M).det = 0) (z : ℂ) :
    M.charpoly.eval z = (z+1)*(z^2+(-M.trace-1)*z-M.det) := by
  rw [Matrix.eval_charpoly]
  simp [Matrix.det_fin_three, Matrix.trace, Fin.sum_univ_three, Matrix.scalar_apply] at h ⊢
  linear_combination -z*h

private theorem quadratic_stable {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {z : ℂ} (h : z^2 + (a : ℂ)*z + (d : ℂ) = 0) : z.re < 0 := by
  by_contra! hr
  have hi := congrArg Complex.im h
  simp [pow_two, Complex.mul_im, Complex.add_im] at hi
  have him : (2*z.re+a)*z.im = 0 := by linarith
  have hz : z.im = 0 := (mul_eq_zero.mp him).resolve_left (by positivity)
  have he := congrArg Complex.re h
  simp [pow_two, Complex.mul_re, Complex.add_re, hz] at he
  nlinarith [sq_nonneg z.re, mul_nonneg ha.le hr]

private theorem trace_positive : 0 < (∑ i, x i / K i) - 1 := by
  have hD := ne_of_gt D_pos
  have h0 := ne_of_gt (K_pos 0)
  have h1 := ne_of_gt (K_pos 1)
  have h2 := ne_of_gt (K_pos 2)
  have hp : 0 < D * K 0 * K 1 * K 2 := by
    exact mul_pos (mul_pos (mul_pos D_pos (K_pos 0)) (K_pos 1)) (K_pos 2)
  apply (mul_pos_iff_of_pos_right hp).mp
  rw [Fin.sum_univ_three]
  unfold x
  convert trace_margin using 1
  field_simp

private theorem J_trace : -J.trace - 1 = ((∑ i, x i / K i) - 1 : ℝ) := by
  have hdiag : ∀ i, A i i = 1 := fun i => competition_self (traits i)
  simp [Matrix.trace, J, hdiag, Fin.sum_univ_three]

private theorem J_det :
    -J.det = ((x 0 / K 0) * (x 1 / K 1) * (x 2 / K 2) * D : ℝ) := by
  rw [Matrix.det_fin_three]
  simp only [J, Complex.ofReal_mul, Complex.ofReal_neg]
  unfold D
  rw [Matrix.det_fin_three]
  push_cast
  ring

theorem stable : ∀ z : ℂ, J.charpoly.eval z = 0 → z.re < 0 := by
  intro z hz
  rw [charpoly_factor J J_root, J_trace] at hz
  rw [sub_eq_add_neg, J_det] at hz
  rcases mul_eq_zero.mp hz with h | h
  · have : z = -1 := eq_neg_of_add_eq_zero_left h
    simp [this]
  · apply quadratic_stable trace_positive
    · exact mul_pos
        (mul_pos (mul_pos (div_pos (x_pos 0) (K_pos 0)) (div_pos (x_pos 1) (K_pos 1)))
          (div_pos (x_pos 2) (K_pos 2))) D_pos
    · exact h


/-! ## Non-ESS invasion windows and an outer-pair equilibrium -/

private theorem capacity_one : capacity 1 = Real.exp ((-4/15 : ℚ) : ℝ) := by
  norm_num [capacity, k]

private theorem competition_one : (fun i => competition 1 (traits i)) =
    ![1 + Real.exp (-3.92) - E, 1 + Real.exp (-1.90125) - E,
      1 + Real.exp (-0.4802) - E] := by
  ext i
  fin_cases i <;> norm_num [competition, traits, b]

private theorem invasion_margin :
    0 < D * capacity 1 - ∑ j, N j * competition 1 (traits j) := by
  rw [capacity_one, show ∑ j, N j * competition 1 (traits j) =
      ∑ j, N j * (fun i => competition 1 (traits i)) j from rfl, competition_one]
  rw [Fin.sum_univ_three]
  expand_certificate
  dyadic_interval [prec := 25]

/-- The alternative community has positive invasion fitness at the unused trait 1. -/
theorem non_ess : (∀ i, (1 : ℝ) ≠ traits i) ∧
    ∑ j, x j * competition 1 (traits j) < capacity 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [traits]
  · apply (mul_lt_mul_iff_of_pos_right D_pos).mp
    unfold x
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, div_mul_cancel₀ _ (ne_of_gt D_pos)]
    linarith [invasion_margin]

/-- Every member invades at least one other member at its monomorphic equilibrium. -/
theorem invasion_cycle :
    K 0 > A 0 2 * K 2 ∧ K 1 > A 1 0 * K 0 ∧ K 2 > A 2 1 * K 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> expand_certificate <;> dyadic_interval [prec := 25]

/-- The two outer species mutually invade and straddle the ESS. -/
theorem mutual_invasion :
    traits 0 < essTrait ∧ essTrait < traits 2 ∧
      K 0 > A 0 2 * K 2 ∧ K 2 > A 2 0 * K 0 := by
  refine ⟨?_, ?_, invasion_cycle.1, ?_⟩
  · have h : 0 < essTrait := mul_pos (mul_pos k_pos (by norm_num [b])) E_pos
    norm_num [traits]
    linarith
  · norm_num [traits, essTrait, k, b]
    linarith [E_lt]
  · expand_certificate
    dyadic_interval [prec := 25]

/-- Numerators of the positive equilibrium of the outer pair. -/
noncomputable def pairDen : ℝ := 1 - A 0 2 * A 2 0
noncomputable def pairX0 : ℝ := (K 0 - A 0 2 * K 2) / pairDen
noncomputable def pairX2 : ℝ := (K 2 - A 2 0 * K 0) / pairDen

theorem pairDen_pos : 0 < pairDen := by
  unfold pairDen
  expand_certificate
  dyadic_interval [prec := 25]

/-- A positive outer-pair equilibrium is invaded by the middle species. -/
theorem pair_invasion :
    0 < pairX0 ∧ 0 < pairX2 ∧
    pairX0 + A 0 2 * pairX2 = K 0 ∧
    A 2 0 * pairX0 + pairX2 = K 2 ∧
    A 1 0 * pairX0 + A 1 2 * pairX2 < K 1 := by
  refine ⟨div_pos (sub_pos.mpr mutual_invasion.2.2.1) pairDen_pos,
    div_pos (sub_pos.mpr mutual_invasion.2.2.2) pairDen_pos, ?_, ?_, ?_⟩
  · unfold pairX0 pairX2
    field_simp [ne_of_gt pairDen_pos]
    unfold pairDen
    ring
  · unfold pairX0 pairX2
    field_simp [ne_of_gt pairDen_pos]
    unfold pairDen
    ring
  · have h : 0 < K 1 * pairDen -
        (A 1 0 * (K 0 - A 0 2 * K 2) + A 1 2 * (K 2 - A 2 0 * K 0)) := by
      unfold pairDen
      expand_certificate
      dyadic_interval [prec := 25]
    calc
      A 1 0 * pairX0 + A 1 2 * pairX2 =
          (A 1 0 * (K 0 - A 0 2 * K 2) + A 1 2 * (K 2 - A 2 0 * K 0)) / pairDen := by
        unfold pairX0 pairX2
        ring
      _ < K 1 := (div_lt_iff₀ pairDen_pos).mpr (sub_pos.mp h)



/-- The outer pair is also linearly ecologically stable. -/
theorem pair_stable :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(-pairX0 / K 0 : ℝ), (-pairX0 / K 0 * A 0 2 : ℝ);
        (-pairX2 / K 2 * A 2 0 : ℝ), (-pairX2 / K 2 : ℝ)]
    ∀ z : ℂ, M.charpoly.eval z = 0 → z.re < 0 := by
  dsimp only
  intro z hz
  rw [Matrix.eval_charpoly] at hz
  simp [Matrix.det_fin_two, Matrix.scalar_apply] at hz
  have hm : z^2 + ((pairX0/K 0 + pairX2/K 2 : ℝ) : ℂ)*z +
      ((pairX0/K 0 * (pairX2/K 2)*pairDen : ℝ) : ℂ) = 0 := by
    unfold pairDen
    push_cast
    linear_combination hz
  exact quadratic_stable
    (add_pos (div_pos pair_invasion.1 (K_pos 0)) (div_pos pair_invasion.2.1 (K_pos 2)))
    (mul_pos (mul_pos (div_pos pair_invasion.1 (K_pos 0)) (div_pos pair_invasion.2.1 (K_pos 2))) pairDen_pos) hm
/-! ## Neighborhood invader property -/

noncomputable def nisGap (d : ℝ) : ℝ :=
  Real.log (c + bell (b-d)) - d^2/(2*k) - b*E*d
noncomputable def nisSlope (d : ℝ) : ℝ :=
  (b-d)*p (b-d) - q*d - b*E

private theorem p_deriv (t : ℝ) : HasDerivAt p (-t*p t*(1-p t)) t := by
  have h := (bell_deriv t).div ((bell_deriv t).const_add c) (ne_of_gt (c_bell_pos t))
  convert h using 1
  · rfl
  · unfold p
    field_simp [ne_of_gt (c_bell_pos t)]
    ring

private theorem nisGap_deriv (d : ℝ) : HasDerivAt nisGap (nisSlope d) d := by
  have hbell := (bell_deriv (b-d)).comp d ((hasDerivAt_id d).const_sub b)
  have hlog := (hbell.const_add c).log (ne_of_gt (c_bell_pos (b-d)))
  have hquad := ((hasDerivAt_id d).pow 2).div_const (2*k)
  have hlin := (hasDerivAt_id d).const_mul (b*E)
  convert (hlog.sub hquad).sub hlin using 1
  · rfl
  · unfold nisSlope p q k
    simp only [Function.comp_apply, id_eq]
    ring

private theorem nisSlope_deriv (d : ℝ) :
    HasDerivAt nisSlope
      (-p (b-d) + (b-d)^2 * p (b-d) * (1-p (b-d)) - q) d := by
  have h := (hasDerivAt_id d).const_sub b
  have hp := (p_deriv (b-d)).comp d h
  convert ((h.mul hp).sub ((hasDerivAt_id d).const_mul q)).sub_const (b*E) using 1
  · rfl
  · simp only [Function.comp_apply, id_eq]
    ring

private theorem nisGap_zero : nisGap 0 = 0 := by simp [nisGap, bell_b, c]
private theorem nisSlope_zero : nisSlope 0 = 0 := by simp [nisSlope, p_b]

private theorem nisSlope_decreasing : StrictAntiOn nisSlope (Set.Icc (-0.1) 0.1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun d => (nisSlope_deriv d).continuousAt).continuousOn
  · intro d hd
    rw [(nisSlope_deriv d).deriv]
    rw [interior_Icc] at hd
    have hpd : 0 < p (b-d) := div_pos (bell_pos _) (c_bell_pos _)
    have hbound : (b-d)^2 ≤ (1.35 : ℝ)^2 := by
      have hl : 0 ≤ b-d := by unfold b; linarith [hd.2]
      have hh : b-d ≤ 1.35 := by unfold b; linarith [hd.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1.35+(b-d) by linarith)]
    have hpq : p (b-d)*(1-p (b-d)) ≤ 1/4 := by
      nlinarith [sq_nonneg (p (b-d) - 1/2)]
    have hmul : (b-d)^2 * (p (b-d)*(1-p (b-d))) ≤ (1.35 : ℝ)^2 * (1/4) :=
      (mul_le_mul_of_nonneg_left hpq (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hbound (by norm_num))
    unfold q
    nlinarith

private theorem nisGap_negative {d : ℝ} (hd : |d| < 0.1) (hne : d ≠ 0) :
    nisGap d < 0 := by
  have hd' := abs_lt.mp hd
  have hc : Continuous nisGap := continuous_iff_continuousAt.mpr fun t =>
    (nisGap_deriv t).continuousAt
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hm : StrictMonoOn nisGap (Set.Icc (-0.1) 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(nisGap_deriv t).deriv, ← nisSlope_zero]
      apply nisSlope_decreasing
      · exact ⟨ht.1.le, by linarith [ht.2]⟩
      · norm_num
      · exact ht.2
    simpa [nisGap_zero] using hm ⟨hd'.1.le, hl.le⟩ (by norm_num) hl
  · have ha : StrictAntiOn nisGap (Set.Icc 0 0.1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [(nisGap_deriv t).deriv, ← nisSlope_zero]
      apply nisSlope_decreasing
      · norm_num
      · exact ⟨by linarith [ht.1], ht.2.le⟩
      · exact ht.1
    simpa [nisGap_zero] using ha (by norm_num) ⟨hr.le, hd'.2.le⟩ hr

/-- The ESS can invade every distinct monomorphic resident sufficiently close to it. -/
theorem neighborhood_invader {w : ℝ} (hw : |w-essTrait| < 0.1) (hne : w ≠ essTrait) :
    capacity w * competition essTrait w < capacity essTrait := by
  let d := w-essTrait
  have hd := nisGap_negative hw (sub_ne_zero.mpr hne)
  have hcomp : competition essTrait w = c + bell (b-d) := by
    unfold competition c bell
    rw [show essTrait - w + b = b - d by dsimp [d]; ring]
    ring
  have hpos : 0 < competition essTrait w := hcomp ▸ c_bell_pos _
  apply (Real.log_lt_log_iff (mul_pos (capacity_pos _) hpos) (capacity_pos _)).mp
  rw [Real.log_mul (ne_of_gt (capacity_pos _)) (ne_of_gt hpos), hcomp]
  unfold capacity
  rw [Real.log_exp, Real.log_exp]
  have heq : -(w^2)/(2*k) + Real.log (c+bell (b-d)) - (-(essTrait^2)/(2*k)) = nisGap d := by
    unfold nisGap d essTrait k
    ring
  apply sub_neg.mp
  rw [heq]
  exact hd


/-! ## Mutual invasion of nearby strategies -/

noncomputable def symmetricGap (t : ℝ) : ℝ :=
  Real.log (c + bell t) + b*E*(t-b)

private theorem symmetricGap_deriv (t : ℝ) :
    HasDerivAt symmetricGap (b*E - t*p t) t := by
  have hlog := ((bell_deriv t).const_add c).log (ne_of_gt (c_bell_pos t))
  have hlin := ((hasDerivAt_id t).sub_const b).const_mul (b*E)
  convert hlog.add hlin using 1
  · rfl
  · unfold p
    ring

private theorem p_lower_13 : (0.42 : ℝ) < p 1.3 := by
  have hE : (0.45 : ℝ) < E := by
    unfold E
    dyadic_interval [prec := 20]
  have hb : (0.42 : ℝ) < bell 1.3 := by
    have h : (0.42 : ℝ) < Real.exp (-0.845) := by dyadic_interval [prec := 20]
    convert h using 1
    norm_num [bell]
  apply (lt_div_iff₀ (c_bell_pos _)).mpr
  unfold c
  linarith

private theorem t_mul_p_increasing : StrictMonoOn (fun t => t*p t) (Set.Icc 1.2 1.3) := by
  have hder (t : ℝ) :
      HasDerivAt (fun t => t*p t) (p t*(1-t^2*(1-p t))) t := by
    convert (hasDerivAt_id t).mul (p_deriv t) using 1
    · rfl
    · simp only [id_eq]
      ring
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun t => (hder t).continuousAt).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hder t).deriv]
    have hp : 0 < p t := div_pos (bell_pos _) (c_bell_pos _)
    have hpl : (0.42 : ℝ) < p t :=
      p_lower_13.trans_le (p_antitone (by linarith [ht.1]) ht.2.le)
    have hp1 : p t ≤ 1 := (div_le_iff₀ (c_bell_pos t)).mpr (by linarith [c_pos])
    have ht2 : t^2 ≤ (1.3 : ℝ)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1.3-t by linarith [ht.2])
        (show 0 ≤ 1.3+t by linarith [ht.1])]
    have hbound : t^2*(1-p t) ≤ (1.3 : ℝ)^2 * 0.58 :=
      (mul_le_mul_of_nonneg_right ht2 (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    exact mul_pos hp (by linarith)

private theorem symmetricGap_b : symmetricGap b = 0 := by
  simp [symmetricGap, bell_b, c]

private theorem symmetricGap_negative {t : ℝ} (ht : t ∈ Set.Icc 1.2 1.3)
    (hne : t ≠ b) : symmetricGap t < 0 := by
  have hb : b ∈ Set.Icc (1.2 : ℝ) 1.3 := by norm_num [b]
  have hc : Continuous symmetricGap :=
    continuous_iff_continuousAt.mpr fun x => (symmetricGap_deriv x).continuousAt
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hm : StrictMonoOn symmetricGap (Set.Icc 1.2 b) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(symmetricGap_deriv x).deriv]
      apply sub_pos.mpr
      rw [← p_b]
      exact t_mul_p_increasing ⟨hx.1.le, hx.2.le.trans hb.2⟩ hb hx.2
    simpa [symmetricGap_b] using hm ⟨ht.1, hl.le⟩ ⟨hb.1, le_rfl⟩ hl
  · have ha : StrictAntiOn symmetricGap (Set.Icc b 1.3) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn
      intro x hx
      rw [interior_Icc] at hx
      rw [(symmetricGap_deriv x).deriv]
      apply sub_neg.mpr
      rw [← p_b]
      exact t_mul_p_increasing hb ⟨hb.1.trans hx.1.le, hx.2.le⟩ hx.1
    simpa [symmetricGap_b] using ha ⟨le_rfl, hb.2⟩ ⟨hr.le, ht.2⟩ hr

private theorem symmetric_invasion {d : ℝ} (hd : |d| < 0.025) (hne : d ≠ 0) :
    capacity (essTrait-d)*competition (essTrait+d) (essTrait-d) <
      capacity (essTrait+d) := by
  have hcomp : competition (essTrait+d) (essTrait-d) = c+bell (b+2*d) := by
    unfold competition c bell
    rw [show essTrait+d-(essTrait-d)+b = b+2*d by ring]
    ring
  have hpos : 0 < competition (essTrait+d) (essTrait-d) := hcomp ▸ c_bell_pos _
  have hneg : symmetricGap (b+2*d) < 0 := by
    apply symmetricGap_negative
    · have h := abs_lt.mp hd
      unfold b
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro he
      apply hne
      linarith
  apply (Real.log_lt_log_iff (mul_pos (capacity_pos _) hpos) (capacity_pos _)).mp
  rw [Real.log_mul (ne_of_gt (capacity_pos _)) (ne_of_gt hpos), hcomp]
  unfold capacity
  rw [Real.log_exp, Real.log_exp]
  have heq : -((essTrait-d)^2)/(2*k) + Real.log (c+bell (b+2*d)) -
      (-((essTrait+d)^2)/(2*k)) = symmetricGap (b+2*d) := by
    unfold symmetricGap essTrait k
    ring
  apply sub_neg.mp
  rwa [heq]

/-- Symmetric nearby traits on opposite sides of the ESS mutually invade. -/
theorem local_mutual_invasion {d : ℝ} (hd : 0 < d) (hu : d < 0.025) :
    capacity (essTrait-d)*competition (essTrait+d) (essTrait-d) < capacity (essTrait+d) ∧
    capacity (essTrait+d)*competition (essTrait-d) (essTrait+d) < capacity (essTrait-d) := by
  have habs : |d| < 0.025 := by simpa [abs_of_pos hd] using hu
  refine ⟨symmetric_invasion habs hd.ne', ?_⟩
  have h := symmetric_invasion (d := -d) (by simpa using habs) (neg_ne_zero.mpr hd.ne')
  simpa [sub_eq_add_neg] using h


/-! ## Selection gradient -/

/-- Invasion fitness against a monomorphic resident at its carrying capacity. -/
noncomputable def singletonFitness (u v : ℝ) : ℝ :=
  1 - capacity u * competition v u / capacity v

private theorem capacity_deriv (t : ℝ) :
    HasDerivAt capacity (-(t/k)*capacity t) t := by
  have h := ((((hasDerivAt_id t).pow 2).neg).div_const (2*k)).exp
  convert h using 1
  · rfl
  · simp [capacity, id]
    ring

private theorem competition_deriv (u : ℝ) :
    HasDerivAt (fun v => competition v u) (-b*E) u := by
  have h := (bell_deriv (id u-u+b)).comp u (((hasDerivAt_id u).sub_const u).add_const b)
  have h' : HasDerivAt (fun v => bell (v-u+b)) (-b*E) u := by
    simpa [Function.comp_def, bell_b] using h
  convert (h'.const_add 1).sub_const E using 1
  rfl

/-- The selection gradient vanishes uniquely at the singleton ESS and has slope -1/k. -/
theorem singleton_selection_gradient (u : ℝ) :
    HasDerivAt (singletonFitness u) (b*E - u/k) u := by
  have h := ((competition_deriv u).const_mul (capacity u)).div
    (capacity_deriv u) (ne_of_gt (capacity_pos u))
  convert h.const_sub 1 using 1
  · rfl
  · rw [competition_self]
    have hk := ne_of_gt k_pos
    have hu := ne_of_gt (capacity_pos u)
    field_simp
    ring

theorem singleton_gradient_sign (u : ℝ) :
    (0 < deriv (singletonFitness u) u ↔ u < essTrait) ∧
    (deriv (singletonFitness u) u < 0 ↔ essTrait < u) ∧
    (deriv (singletonFitness u) u = 0 ↔ u = essTrait) := by
  rw [(singleton_selection_gradient u).deriv]
  unfold essTrait
  have h := k_pos
  constructor
  · rw [sub_pos, div_lt_iff₀ h]
    rw [mul_comm (b*E) k, ← mul_assoc]
  constructor
  · rw [sub_neg, lt_div_iff₀ h]
    rw [mul_comm (b*E) k, ← mul_assoc]
  · rw [sub_eq_zero, eq_div_iff (ne_of_gt k_pos)]
    rw [mul_comm (b*E) k, ← mul_assoc]
    exact eq_comm

/-! ## Statements of the bounds and counterexamples -/

namespace Model

/-- Carrying capacity, with competition width and maximum carrying capacity normalized to 1. -/
noncomputable def capacity (k v : ℝ) : ℝ :=
  Real.exp (-(v ^ 2) / (2 * k))

/-- Competition of resident trait u against a focal trait v. -/
noncomputable def competition (b v u : ℝ) : ℝ :=
  1 + Real.exp (-((v - u + b) ^ 2) / 2) - Real.exp (-(b ^ 2) / 2)

/-- Positive ecological equilibrium of distinct fixed-trait species. -/
def IsPositiveEquilibrium {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  Function.Injective u ∧ (∀ i, 0 < x i) ∧
    ∀ i, ∑ j, x j * competition b (u i) (u j) = capacity k (u i)

/-- Jacobian of the fixed-trait Lotka–Volterra dynamics at a positive equilibrium. -/
noncomputable def ecologicalJacobian {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun i j => ((-(x i / capacity k (u i)) * competition b (u i) (u j) : ℝ) : ℂ)

/-- A positive equilibrium with every ecological eigenvalue in the open left half-plane. -/
def IsStableEquilibrium {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  IsPositiveEquilibrium k b u x ∧
    ∀ z : ℂ, (ecologicalJacobian k b u x).charpoly.eval z = 0 → z.re < 0

/-- A stable equilibrium with strictly negative invasion fitness at every unused trait. -/
def IsStrictESS {m : ℕ} (k b : ℝ) (u x : Fin m → ℝ) : Prop :=
  IsStableEquilibrium k b u x ∧
    ∀ v : ℝ, (∀ i, v ≠ u i) → capacity k v < ∑ j, x j * competition b v (u j)

/-- A singleton ESS trait that invades every sufficiently close distinct singleton resident. -/
def IsNIS (k b u : ℝ) : Prop :=
  ∃ ε > 0, ∀ w : ℝ, |w-u| < ε → w ≠ u →
    capacity k w * competition b u w < capacity k u

/-- Arbitrarily close symmetric neighbors of the singleton ESS mutually invade. -/
def IsLocallyMutuallyInvadable (k b u : ℝ) : Prop :=
  ∃ ε > 0, ∀ d : ℝ, 0 < d → d < ε →
    capacity k (u-d) * competition b (u+d) (u-d) < capacity k (u+d) ∧
    capacity k (u+d) * competition b (u-d) (u+d) < capacity k (u-d)

/-- The unrestricted scalar bound on the number of ecologically stable species. -/
def ScalarHypersaturationBound : Prop :=
  ∀ (k b : ℝ), 0 < k → 0 ≤ b →
    ∀ (n m : ℕ) (u x : Fin n → ℝ) (v y : Fin m → ℝ), 0 < n →
      IsStrictESS k b u x → IsStableEquilibrium k b v y → m ≤ 2 * n

/-- The singleton bound including NIS, local mutual invasion, and invasion-window conditions. -/
def SingletonHypersaturationBound : Prop :=
  ∀ (k b : ℝ), 0 < k → 0 ≤ b →
    ∀ (u : ℝ) (m : ℕ) (v y : Fin m → ℝ),
      IsStrictESS k b (fun _ : Fin 1 => u) (fun _ => capacity k u) →
      IsNIS k b u →
      IsLocallyMutuallyInvadable k b u →
      IsStableEquilibrium k b v y →
      (∃ w : ℝ, (∀ i, w ≠ v i) ∧ ∑ j, y j * competition b w (v j) < capacity k w) →
      (∀ i, ∃ j, j ≠ i ∧ capacity k (v j) * competition b (v i) (v j) < capacity k (v i)) →
      m ≤ 2

end Model

private theorem competition_model (v u : ℝ) :
    Model.competition b v u = competition v u := by
  unfold Model.competition competition
  rw [show Real.exp (-(b^2)/2) = E from bell_b]

theorem one_species_ess :
    Model.IsStrictESS k b (fun _ : Fin 1 => essTrait) (fun _ => capacity essTrait) := by
  constructor
  · constructor
    · constructor
      · intro i j _
        exact Subsingleton.elim i j
      · refine ⟨fun _ => capacity_pos _, fun i => ?_⟩
        simp [competition_model, competition_self, Model.capacity, capacity]
    · intro z hz
      have hJ : Model.ecologicalJacobian k b
          (fun _ : Fin 1 => essTrait) (fun _ => capacity essTrait) =
          Matrix.scalar (Fin 1) (-1 : ℂ) := by
        ext i j
        have hij : i = j := Subsingleton.elim i j
        change ((-(capacity essTrait / capacity essTrait) * Model.competition b essTrait essTrait : ℝ) : ℂ) = _
        simp [competition_model, competition_self, ne_of_gt (capacity_pos essTrait), Matrix.scalar_apply, hij]
      rw [hJ, Matrix.eval_charpoly, Matrix.det_unique] at hz
      simp [Matrix.scalar_apply] at hz
      have he : z = -1 := by linear_combination hz
      simp [he]
  · intro v hv
    simpa [Fin.sum_univ_one, competition_model, Model.capacity, capacity] using
      strict_uninvadable (hv 0)

theorem one_species_nis : Model.IsNIS k b essTrait := by
  refine ⟨0.1, by norm_num, fun w hw hne => ?_⟩
  simpa [competition_model, Model.capacity, capacity] using neighborhood_invader hw hne

theorem one_species_mutually_invadable : Model.IsLocallyMutuallyInvadable k b essTrait := by
  refine ⟨0.025, by norm_num, fun d hd hu => ?_⟩
  simpa [competition_model, Model.capacity, capacity] using local_mutual_invasion hd hu

theorem three_species_stable : Model.IsStableEquilibrium k b traits x := by
  constructor
  · exact ⟨traits_injective, x_pos, fun i => by
      simpa [A, K, competition_model, capacity, Model.capacity] using equilibrium i⟩
  · intro z hz
    have hJ : Model.ecologicalJacobian k b traits x = J := by
      ext i j
      simp [Model.ecologicalJacobian, competition_model, J, A, K, capacity, Model.capacity]
    exact stable z (hJ ▸ hz)

/-- The global scalar bound is false, even for a globally strict singleton ESS. -/
theorem not_scalarHypersaturationBound : ¬ Model.ScalarHypersaturationBound := by
  intro h
  have hle := h k b k_pos (by norm_num [b])
    1 3 (fun _ => essTrait) (fun _ => capacity essTrait) traits x
    (by decide) one_species_ess three_species_stable
  omega

/-- The singleton bound is false even with the NIS and invasion-window hypotheses. -/
theorem not_singletonHypersaturationBound : ¬ Model.SingletonHypersaturationBound := by
  intro h
  have hle := h k b k_pos (by norm_num [b]) essTrait 3 traits x
    one_species_ess one_species_nis one_species_mutually_invadable three_species_stable
    (⟨1, non_ess.1, by simpa [competition_model, capacity, Model.capacity] using non_ess.2⟩)
    (fun i => by
      fin_cases i
      · refine ⟨2, by decide, ?_⟩
        simpa [K, A, competition_model, capacity, Model.capacity, mul_comm] using invasion_cycle.1
      · refine ⟨0, by decide, ?_⟩
        simpa [K, A, competition_model, capacity, Model.capacity, mul_comm] using invasion_cycle.2.1
      · refine ⟨1, by decide, ?_⟩
        simpa [K, A, competition_model, capacity, Model.capacity, mul_comm] using invasion_cycle.2.2)
  omega



end HypersaturationCounterexample
