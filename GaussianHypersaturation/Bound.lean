module

public import Mathlib

@[expose] public section

/-!
# Local scalar hypersaturation bound at nondegenerate resident peaks

For a smooth scalar Lotka–Volterra competition model with translation-invariant
competition, a reference equilibrium has a local coexistence bound of two per
peak if its competition matrix is nonsingular and its competitive-load-minus-
capacity residual has strictly positive second derivative at every resident trait.

The neighborhood radius is independent of the number of species in the perturbed
community. Surjectivity of the cluster assignment means that all reference peaks
are represented. The nearby equilibrium itself need not be linearly stable.

The Gaussian specialization uses the model in equations (3)–(5) of Honasoge et al.,
*Hyper Diversity, Species Richness, and Community Structure in ESS and Non-ESS
Communities* (2025), <https://doi.org/10.1007/s13235-025-00646-2>.
-/

open scoped BigOperators Matrix

namespace LocalHypersaturation

/-- The competition matrix of a finite scalar-trait community. -/
def interaction {n : ℕ} (a : ℝ → ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => a (u i-u j)

/-- An ecological equilibrium with positive populations and distinct traits. -/
def PositiveEquilibrium {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  Function.Injective u ∧ (∀ i, 0 < x i) ∧
    ∀ i, ∑ j, x j * a (u i-u j) = K (u i)

/-- Carrying capacity minus competitive load has the opposite sign of this residual. -/
def residual {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ j, x j*a (v-u j) - K v

/-- A cluster assignment records the total population near each resident strategy. -/
noncomputable def clusterMass {n m : ℕ} (f : Fin m → Fin n) (y : Fin m → ℝ) :
    Fin n → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j => f j=i), y j

private theorem cluster_sum {n m : ℕ} (f : Fin m → Fin n) (y : Fin m → ℝ) (g : Fin n → ℝ) :
    ∑ i, clusterMass f y i*g i = ∑ j, y j*g (f j) := by
  unfold clusterMass
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => f j=i), y j*g (f j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (f j)) (fun j => y j*g (f j))

/-- A finite weighted sum preserves a uniform error bound. -/
private theorem weighted_error {ι : Type*} [Fintype ι] {y a b : ι → ℝ}
    (hy : ∀ i, 0 ≤ y i) {e : ℝ} (he : ∀ i, |a i-b i| ≤ e) :
    |(∑ i, y i*a i)-(∑ i, y i*b i)| ≤ e*∑ i, y i := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ i, y i*(a i-b i)| ≤ ∑ i, |y i*(a i-b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, y i*e := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hy i)]
      exact mul_le_mul_of_nonneg_left (he i) (hy i)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private theorem linear_error {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    {x : Fin n → ℝ} {e : ℝ} (he : ∀ i, |(A *ᵥ x) i| ≤ e) (i : Fin n) :
    |x i| ≤ e*∑ j, |A⁻¹ i j| := by
  have h : A⁻¹ *ᵥ (A *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  rw [← h]
  -- Avoid rewriting the occurrence of x inside A *ᵥ x.
  rw [Matrix.mulVec, dotProduct]
  calc
    |∑ j, A⁻¹ i j*(A *ᵥ x) j| ≤ ∑ j, |A⁻¹ i j*(A *ᵥ x) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A⁻¹ i j| * e := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (he j) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

private theorem finite_pos_lower {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ)
    (hv : ∀ i, 0 < v i) : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ v i := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  refine ⟨v i, hv i, ?_⟩
  intro j
  rw [← hi]
  exact Finset.inf'_le _ (Finset.mem_univ j)

private theorem finite_continuity {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ℝ → ℝ} (hf : Continuous f) (z : ι → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ i t, |t-z i| < r → |f t-f (z i)| < e := by
  classical
  have h (i : ι) := Metric.continuousAt_iff.mp (hf.continuousAt (x := z i)) e he
  choose r hr hclose using h
  obtain ⟨s, hs, hsle⟩ := finite_pos_lower r hr
  refine ⟨s, hs, ?_⟩
  intro i t ht
  have hdist : dist t (z i) < r i := by rw [Real.dist_eq]; exact ht.trans_le (hsle i)
  simpa only [Real.dist_eq] using hclose i hdist

private theorem sum_abs_row_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |A i j| ≤ ∑ k, ∑ j, |A k j| :=
  Finset.single_le_sum (f := fun k : Fin n => ∑ j, |A k j|)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)

/-- Differentiating the ecological residual twice. -/
private theorem residual_deriv2 {n : ℕ} {K a : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (ha : ContDiff ℝ 2 a) (u x : Fin n → ℝ) (v : ℝ) :
    deriv (deriv (residual K a u x)) v =
      ∑ j, x j*deriv (deriv a) (v-u j) - deriv (deriv K) v := by
  have hK1 : Differentiable ℝ K := hK.differentiable (by norm_num)
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hK2 : Differentiable ℝ (deriv K) := hK.differentiable_deriv_two
  have ha2 : Differentiable ℝ (deriv a) := ha.differentiable_deriv_two
  have hder : deriv (residual K a u x) =
      fun t => ∑ j, x j*deriv a (t-u j) - deriv K t := by
    funext t
    have hsum : HasDerivAt (fun t => ∑ j, x j*a (t-u j))
        (∑ j, x j*deriv a (t-u j)) t := by
      apply HasDerivAt.fun_sum
      intro j _
      simpa only [Function.comp_apply, id_eq, mul_one] using (((ha1 (t-u j)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const (u j))).const_mul (x j))
    exact (hsum.sub (hK1 t).hasDerivAt).deriv
  rw [hder]
  have hsum : HasDerivAt (fun t => ∑ j, x j*deriv a (t-u j))
      (∑ j, x j*deriv (deriv a) (v-u j)) v := by
    apply HasDerivAt.fun_sum
    intro j _
    simpa only [Function.comp_apply, id_eq, mul_one] using (((ha2 (v-u j)).hasDerivAt.comp v
      ((hasDerivAt_id v).sub_const (u j))).const_mul (x j))
  exact (hsum.sub (hK2 v).hasDerivAt).deriv


/-- Three distinct zeros in an interval contradict strict convexity. -/
private theorem no_three_zeros {g : ℝ → ℝ} {s : Set ℝ} (hg : StrictConvexOn ℝ s g)
    {a b c : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (h₁ : g a = 0) (h₂ : g b = 0) (h₃ : g c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have H {x y z : ℝ} (hx : x ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z)
      (h1 : g x = 0) (h2 : g y = 0) (h3 : g z = 0) : False := by
    have hseg : y ∈ openSegment ℝ x z := by
      rw [openSegment_eq_Ioo (hxy.trans hyz)]
      exact ⟨hxy,hyz⟩
    have h := hg.lt_on_openSegment hx hz (hxy.trans hyz).ne hseg
    rw [h1,h2,h3,max_self] at h
    exact (lt_irrefl 0) h
  rcases lt_or_gt_of_ne hab with hab | hab
  · rcases lt_or_gt_of_ne hbc with hbc | hbc
    · exact H ha hc hab hbc h₁ h₂ h₃
    · rcases lt_or_gt_of_ne hac with hac | hac
      · exact H ha hb hac hbc h₁ h₃ h₂
      · exact H hc hb hac hab h₃ h₁ h₂
  · rcases lt_or_gt_of_ne hac with hac | hac
    · exact H hb hc hab hac h₂ h₁ h₃
    · rcases lt_or_gt_of_ne hbc with hbc | hbc
      · exact H hb ha hbc hac h₂ h₃ h₁
      · exact H hc ha hbc hab h₃ h₂ h₁

private theorem count_clusters {n m : ℕ} (f : Fin m → Fin n)
    (v : Fin m → ℝ) (hv : Function.Injective v) (g : ℝ → ℝ)
    (hg : ∀ j, g (v j)=0)
    (s : Fin n → Set ℝ) (hmem : ∀ j, v j ∈ s (f j))
    (hconv : ∀ i, StrictConvexOn ℝ (s i) g) :
    m ≤ 2*n ∧ ∀ i, (Finset.univ.filter (fun j => f j = i)).card ≤ 2 := by
  classical
  have hcard (i : Fin n) : (Finset.univ.filter (fun j => f j=i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp h
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    exact no_three_zeros (hconv i)
      (ha' ▸ hmem a) (hb' ▸ hmem b) (hc' ▸ hmem c)
      (hg a) (hg b) (hg c)
      (fun h => hab (hv h)) (fun h => hac (hv h)) (fun h => hbc (hv h))
  refine ⟨?_, hcard⟩
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n)))
    (f := f) (fun j _ => Finset.mem_coe.mpr (Finset.mem_univ (f j)))
  rw [Finset.card_univ,Fintype.card_fin] at h
  calc
    m = ∑ i : Fin n, (Finset.univ.filter (fun j => f j=i)).card := h
    _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun i _ => hcard i
    _ = 2*n := by simp [mul_comm]

private theorem close_difference {r t w u v : ℝ}
    (ht : |t-u| < r) (hw : |w-v| < r) :
    |(t-w)-(u-v)| < 2*r := by
  rw [show (t-w)-(u-v) = (t-u)-(w-v) by ring]
  exact (abs_sub _ _).trans_lt (by linarith)

/-- Local scalar coexistence bound at a reference equilibrium with nondegenerate
fitness peaks and nonsingular competition matrix. Every reference peak is represented
by at least one species in the nearby community. Ecological stability is not needed
for the nearby community. Each assigned cluster has at most two species, and
the total is at most twice the number of reference species. The radius is
independent of the number of nearby species. -/
theorem local_bound {n : ℕ} (hn : 0 < n) {K a : ℝ → ℝ}
    (hK : ContDiff ℝ 2 K) (ha : ContDiff ℝ 2 a)
    {u x : Fin n → ℝ} (h_eq : PositiveEquilibrium K a u x)
    (h_pos : ∀ i j, 0 < a (u i-u j))
    (h_inv : (interaction a u).det ≠ 0)
    (h_curv : ∀ i, 0 <
      ∑ j, x j*deriv (deriv a) (u i-u j) - deriv (deriv K) (u i)) :
    ∃ r > 0, ∀ (m : ℕ) (v y : Fin m → ℝ) (f : Fin m → Fin n),
      Function.Surjective f → (∀ j, |v j-u (f j)| < r) →
      PositiveEquilibrium K a v y →
      m ≤ 2*n ∧ ∀ i, (Finset.univ.filter (fun j => f j = i)).card ≤ 2 := by
  classical
  let i0 : Fin n := ⟨0,hn⟩
  have : Nonempty (Fin n) := ⟨i0⟩
  let C := interaction a u
  let a2 := deriv (deriv a)
  let K2 := deriv (deriv K)
  have hca2 : Continuous a2 := by
    exact ha.deriv'.continuous_deriv_one
  have hcK2 : Continuous K2 := by
    exact hK.deriv'.continuous_deriv_one
  obtain ⟨c0,hc0,hca⟩ := finite_pos_lower (fun ij : Fin n × Fin n => a (u ij.1-u ij.2))
    (fun ij => h_pos ij.1 ij.2)
  let c := c0/2
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨γ,hγ,hcmin⟩ := finite_pos_lower
    (fun i => ∑ j, x j*a2 (u i-u j)-K2 (u i)) h_curv
  let M := (|K (u i0)|+1)/c
  have hM : 0 < M := by dsimp [M]; positivity
  let B := 1 + ∑ i, ∑ j, |C⁻¹ i j|
  let D := 1 + ∑ i : Fin n, ∑ j, |a2 (u i-u j)|
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let e := min (min 1 c) (γ/(2*(M+1)*(1+B*D)))
  have he : 0 < e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hec : e ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have heγ : e * (2*(M+1)*(1+B*D)) ≤ γ :=
    (le_div_iff₀ (by positivity : 0 < 2*(M+1)*(1+B*D))).mp (min_le_right _ _)
  obtain ⟨rK,hrK,hclK⟩ := finite_continuity hK.continuous u he
  obtain ⟨rA,hrA,hclA⟩ := finite_continuity ha.continuous
    (fun ij : Fin n × Fin n => u ij.1-u ij.2) he
  obtain ⟨rK2,hrK2,hclK2⟩ := finite_continuity hcK2 u he
  obtain ⟨rA2,hrA2,hclA2⟩ := finite_continuity hca2
    (fun ij : Fin n × Fin n => u ij.1-u ij.2) he
  let r := min (min rK rK2) (min rA rA2)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrK' : r ≤ rK := by
    have h := min_le_left (min rK rK2) (min rA rA2)
    have h' := min_le_left rK rK2
    dsimp [r]
    linarith
  have hrK2' : r ≤ rK2 := by
    have h := min_le_left (min rK rK2) (min rA rA2)
    have h' := min_le_right rK rK2
    dsimp [r]
    linarith
  have hrA' : 2*r ≤ rA := by
    have h := min_le_right (min rK rK2) (min rA rA2)
    have h' := min_le_left rA rA2
    dsimp [r]
    linarith
  have hrA2' : 2*r ≤ rA2 := by
    have h := min_le_right (min rK rK2) (min rA rA2)
    have h' := min_le_right rA rA2
    dsimp [r]
    linarith
  refine ⟨r,hr,?_⟩
  intro m v y f hf hnear hnew
  have hy : ∀ j, 0 ≤ y j := fun j => (hnew.2.1 j).le
  let T := ∑ j, y j
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hy j
  have hA (i j : Fin n) {t w : ℝ} (ht : |t-u i|<r) (hw : |w-u j|<r) :
      |a (t-w)-a (u i-u j)| < e :=
    hclA (i,j) (t-w) ((close_difference ht hw).trans_le hrA')
  have hA2 (i j : Fin n) {t w : ℝ} (ht : |t-u i|<r) (hw : |w-u j|<r) :
      |a2 (t-w)-a2 (u i-u j)| < e :=
    hclA2 (i,j) (t-w) ((close_difference ht hw).trans_le hrA2')
  -- The total population is uniformly bounded using one represented peak.
  have hTM : T ≤ M := by
    obtain ⟨j0,hj0⟩ := hf i0
    have hnear0 : |v j0-u i0|<r := by simpa only [hj0] using hnear j0
    have hl (j : Fin m) : c ≤ a (v j0-v j) := by
      have h := abs_lt.mp (hA i0 (f j) hnear0 (hnear j))
      have h' := hca (i0,f j)
      dsimp [c] at hec ⊢
      dsimp at h'
      linarith
    have hle : c*T ≤ K (v j0) := calc
      _ = ∑ j, y j*c := by simp [T, Finset.sum_mul, mul_comm]
      _ ≤ ∑ j, y j*a (v j0-v j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hy j)
      _ = _ := hnew.2.2 j0
    have hk := (abs_lt.mp (hclK i0 (v j0) (hnear0.trans_le hrK'))).2
    apply (le_div_iff₀ hc).mpr
    linarith [le_abs_self (K (u i0))]
  -- Approximate equilibrium equations for the compressed cluster masses.
  let X := clusterMass f y
  have hCx : C *ᵥ x = fun i => K (u i) := by
    ext i
    simpa [C,interaction,Matrix.mulVec,dotProduct,mul_comm] using h_eq.2.2 i
  have hCX (i : Fin n) :
      (C *ᵥ (X-x)) i = (∑ j, y j*a (u i-u (f j)))-K (u i) := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hCx]
    simp only [C, interaction, Matrix.mulVec, dotProduct]
    congr 1
    calc
      _ = ∑ k, X k*a (u i-u k) := by simp only [mul_comm]
      _ = _ := cluster_sum f y (fun k => a (u i-u k))
  have hmatrix (i : Fin n) : |(C *ᵥ (X-x)) i| ≤ e*(M+1) := by
    obtain ⟨j,hj⟩ := hf i
    have hvj : |v j-u i|<r := by simpa only [hj] using hnear j
    have hsum := weighted_error hy (fun l => (hA i (f l) hvj (hnear l)).le)
    have hk := (hclK i (v j) (hvj.trans_le hrK')).le
    have hres := hnew.2.2 j
    rw [hCX]
    calc
      _ = |(∑ l, y l*a (u i-u (f l)))-(∑ l, y l*a (v j-v l)) +
          (K (v j)-K (u i))| := by rw [hres]; ring_nf
      _ ≤ |(∑ l, y l*a (u i-u (f l)))-(∑ l, y l*a (v j-v l))| +
          |K (v j)-K (u i)| := abs_add_le _ _
      _ ≤ e*T+e := by
        rw [abs_sub_comm (∑ l, y l*a (u i-u (f l))) _]
        exact add_le_add hsum hk
      _ ≤ e*(M+1) := by nlinarith [mul_le_mul_of_nonneg_left hTM he.le]
  have hmass (i : Fin n) : |X i-x i| ≤ e*(M+1)*B := by
    have h := linear_error h_inv hmatrix i
    have hB' : ∑ j, |C⁻¹ i j| ≤ B := by
      have h := sum_abs_row_bound C⁻¹ i
      dsimp [B]
      linarith
    have hp : 0 ≤ e*(M+1) := by positivity
    exact h.trans (mul_le_mul_of_nonneg_left hB' hp)
  -- The nearby fitness residual is strictly convex at every represented peak.
  have hcurv (i : Fin n) (t : ℝ) (ht : |t-u i|<r) :
      0 < ∑ j, y j*a2 (t-v j)-K2 t := by
    have hsum := weighted_error hy (fun j => (hA2 i (f j) ht (hnear j)).le)
    have hsum' : |(∑ j, y j*a2 (t-v j))-(∑ j, X j*a2 (u i-u j))| ≤ e*T := by
      rw [cluster_sum f y (fun j => a2 (u i-u j))]
      exact hsum
    have hmassSum :
        |(∑ j, X j*a2 (u i-u j))-(∑ j, x j*a2 (u i-u j))| ≤ e*(M+1)*B*D := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      calc
        |∑ j, (X j-x j)*a2 (u i-u j)| ≤ ∑ j, |(X j-x j)*a2 (u i-u j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, e*(M+1)*B*|a2 (u i-u j)| :=
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hmass j) (abs_nonneg _)
        _ = e*(M+1)*B*(∑ j, |a2 (u i-u j)|) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          have hD' : ∑ j, |a2 (u i-u j)| ≤ D := by
            have h := Finset.single_le_sum
              (f := fun k : Fin n => ∑ j, |a2 (u k-u j)|)
              (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
            dsimp [D]
            linarith
          exact mul_le_mul_of_nonneg_left hD' (by positivity)
    have hk := (hclK2 i t (ht.trans_le hrK2')).le
    have htotal : e*T+e+e*(M+1)*B*D ≤ γ/2 := by
      have h := mul_le_mul_of_nonneg_left hTM he.le
      nlinarith [h, heγ]
    have hcenter := hcmin i
    linarith [(abs_le.mp hsum').1,(abs_le.mp hmassSum).1,(abs_le.mp hk).2]
  let s (i : Fin n) := Set.Ioo (u i-r) (u i+r)
  have hresZero (j : Fin m) : residual K a v y (v j)=0 := by
    unfold residual
    rw [hnew.2.2 j,sub_self]
  have hcont : Continuous (residual K a v y) := by
    unfold residual
    have hk := hK.continuous
    have haa := ha.continuous
    fun_prop
  have hconv (i : Fin n) : StrictConvexOn ℝ (s i) (residual K a v y) := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _) hcont.continuousOn
    intro t ht
    change 0 < deriv (deriv (residual K a v y)) t
    rw [residual_deriv2 hK ha]
    apply hcurv i t
    rw [abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply count_clusters f v hnew.1 (residual K a v y) hresZero s _ hconv
  intro j
  obtain ⟨h1,h2⟩ := abs_lt.mp (hnear j)
  exact ⟨by linarith,by linarith⟩




/-- Gaussian carrying capacity, with carrying-capacity variance k. -/
noncomputable def capacity (k v : ℝ) : ℝ := Real.exp (-(v^2)/(2*k))

/-- The paper's scalar competition function in the trait difference. -/
noncomputable def competition (b t : ℝ) : ℝ :=
  1+Real.exp (-((t+b)^2)/2)-Real.exp (-(b^2)/2)

/-- Ecological Jacobian at a positive equilibrium. -/
noncomputable def jacobian {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((-(x i/K (u i))*a (u i-u j) : ℝ) : ℂ)

def StableEquilibrium {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  PositiveEquilibrium K a u x ∧
    ∀ z : ℂ, (jacobian K a u x).charpoly.eval z=0 → z.re<0

def StrictESS {n : ℕ} (K a : ℝ → ℝ) (u x : Fin n → ℝ) : Prop :=
  StableEquilibrium K a u x ∧
    ∀ v, (∀ i, v ≠ u i) → 0 < residual K a u x v

private theorem stable_det {n : ℕ} {K a : ℝ → ℝ} {u x : Fin n → ℝ}
    (h : StableEquilibrium K a u x) : (interaction a u).det ≠ 0 := by
  intro hd
  let C := interaction a u
  have heq : jacobian K a u x =
      Matrix.diagonal (fun i => ((-(x i/K (u i)) : ℝ) : ℂ)) *
        C.map Complex.ofRealHom := by
    ext i j
    simp [jacobian, C, interaction, Matrix.diagonal_mul]
  have hdet : (jacobian K a u x).det=0 := by
    rw [heq, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change _ * Complex.ofRealHom (interaction a u).det = 0
    simp [hd]
  have hroot : (jacobian K a u x).charpoly.eval 0=0 := by
    rw [Matrix.eval_charpoly]
    simp [hdet, Matrix.scalar_apply, Matrix.det_neg]
  exact (lt_irrefl (0 : ℝ)) (h.2 0 hroot)

/-- Local hypersaturation bound for every nondegenerate scalar ESS in the model
of Honasoge et al. Both ecological stability and strict global ESS are allowed;
the nearby community need only be a positive equilibrium. Every assigned cluster
contains at most two species, and the total is at most twice the reference count. -/
theorem gaussian_local_bound {n : ℕ} (hn : 0<n) {k b : ℝ} (_hk : 0<k)
    {u x : Fin n → ℝ} (hess : StrictESS (capacity k) (competition b) u x)
    (hnondeg : ∀ i, 0 < deriv (deriv (residual (capacity k) (competition b) u x)) (u i)) :
    ∃ r>0, ∀ (m : ℕ) (v y : Fin m → ℝ) (f : Fin m → Fin n),
      Function.Surjective f → (∀ j, |v j-u (f j)|<r) →
      PositiveEquilibrium (capacity k) (competition b) v y →
      m ≤ 2*n ∧ ∀ i, (Finset.univ.filter (fun j => f j = i)).card ≤ 2 := by
  have hK : ContDiff ℝ 2 (capacity k) := by unfold capacity; fun_prop
  have ha : ContDiff ℝ 2 (competition b) := by unfold competition; fun_prop
  have hapos (t : ℝ) : 0 < competition b t := by
    have he : Real.exp (-(b^2)/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])
    unfold competition
    linarith [Real.exp_pos (-((t+b)^2)/2)]
  apply local_bound hn hK ha hess.1.1 (fun i j => hapos (u i-u j))
    (stable_det hess.1)
  intro i
  simpa only [residual_deriv2 hK ha] using hnondeg i


end LocalHypersaturation
