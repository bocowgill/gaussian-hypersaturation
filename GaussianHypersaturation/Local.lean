module

public import Mathlib
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

@[expose] public section

/-!
# A local hypersaturation counterexample in the Gaussian competition model

We formalize a counterexample to the scalar local hypersaturation conjecture
of Honasoge et al., *Hyper Diversity, Species Richness, and Community Structure
in ESS and Non-ESS Communities*, Dynamic Games and Applications (2025),
<https://doi.org/10.1007/s13235-025-00646-2>, equations (4)–(5), Section 2
result (4) and Section 4 conjectures (1)–(2).

The final theorem, `GaussianFamily.local_gaussian_counterexample`, uses the
original Gaussian carrying capacity and asymmetric competition coefficient,
with unit maximum capacity and competition width. It exhibits fixed positive
parameters and a strictly uninvadable, ecologically spectrally stable
two-species ESS satisfying the neighborhood-invader property. Every positive
radius admits an ecologically spectrally stable five-species community with
both ESS peaks represented and an unused trait of positive invasion fitness.
Each nearby resident is in the monomorphic invasion window of another.

The exact parameters are obtained by a kernel-certified contraction in a
rational box. Global strict uninvadability follows from weighted Rolle
arguments. The nearby equilibria are constructed by finite differences and
fourth-order expansions. Outward-rounded dyadic interval certificates verify
the needed matrix and limiting abundance inequalities.
-/

/-! ## Exact Gaussian parameters and global zero counting -/

section

/-!
# Certified root for a degenerate two-species Gaussian equilibrium

The three equations encode equality of residual and its first derivative
at the two resident traits and vanishing second and third derivatives at
the lower trait. Certified dyadic interval arithmetic bounds the derivatives
and displacement of a fixed-point map. Banach contraction yields an exact
root in the specified box. All finite interval checks use kernel reduction.
-/

namespace Inclusion.IntervalDyadicReal

/-- Positive-denominator reciprocal enclosure. An unbounded enclosure is returned
if positivity cannot be established from the input interval. -/
def posRecip (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match I.lb, I.ub with
  | some l, some u =>
    if 0 < l then
      Interval.Icc (rat u.toRat⁻¹ prec).lb (rat l.toRat⁻¹ prec).ub
    else ⟨⊥, ⊤⟩
  | _, _ => ⟨⊥, ⊤⟩

@[inclusion_op interval_dyadic_real]
theorem posRecip_mem {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) (prec : ℕ) :
    x⁻¹ ∈ posRecip I prec := by
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l, _ | u⟩ <;> simp only [posRecip]
  · rw [mem_iff_mem_map, Interval.mem_map_iff]; simp
  · rw [mem_iff_mem_map, Interval.mem_map_iff]; simp
  · rw [mem_iff_mem_map, Interval.mem_map_iff]; simp
  · split
    · rename_i hl
      have hl' : 0 < Dyadic.toReal l := by
        have h0 : Dyadic.toReal (0:Dyadic) < Dyadic.toReal l := Dyadic.toReal_lt_toReal.mpr hl
        simpa [Dyadic.toReal] using h0
      have hxl := hx.1 l rfl
      have hxu := hx.2 u rfl
      have hxpos : 0 < x := hl'.trans_le hxl
      have hu' : 0 < Dyadic.toReal u := hxpos.trans_le hxu
      have h1 : (Dyadic.toReal u)⁻¹ ≤ x⁻¹ := inv_anti₀ hxpos hxu
      have h2 : x⁻¹ ≤ (Dyadic.toReal l)⁻¹ := inv_anti₀ hl' hxl
      apply Interval.mem_Icc_of_le (ratCast_mem u.toRat⁻¹ prec) _ _ (ratCast_mem l.toRat⁻¹ prec)
      · simpa [Dyadic.toReal] using h1
      · simpa [Dyadic.toReal] using h2
    · rw [mem_iff_mem_map, Interval.mem_map_iff]; simp

@[inclusion_op interval_dyadic_real]
theorem posDiv_mem {x y : ℝ} {I J : Interval Dyadic} (hx : x∈I) (hy : y∈J) (prec : ℕ) :
    x/y ∈ I.mul (posRecip J prec) := by
  rw [div_eq_mul_inv]
  exact mul_mem hx (posRecip_mem hy prec)

end Inclusion.IntervalDyadicReal


open scoped BigOperators Matrix Topology
namespace GaussianAD

inductive Expr where
  | lit (q : ℚ)
  | var (i : Fin 3)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)
  | exp (a : Expr)
  deriving Inhabited

namespace Expr
instance : Add Expr := ⟨add⟩
instance : Neg Expr := ⟨neg⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Mul Expr := ⟨mul⟩
instance : Inv Expr := ⟨inv⟩
instance : Div Expr := ⟨fun a b => a*b⁻¹⟩
instance (n : ℕ) : OfNat Expr n := ⟨lit n⟩

def sq (e : Expr) : Expr := e*e
def cube (e : Expr) : Expr := e*e*e
def quart (e : Expr) : Expr := sq e*sq e

noncomputable def val : Expr → (Fin 3 → ℝ) → ℝ
  | lit q, _ => q
  | var i, x => x i
  | add a b, x => a.val x+b.val x
  | neg a, x => -a.val x
  | mul a b, x => a.val x*b.val x
  | inv a, x => (a.val x)⁻¹
  | exp a, x => Real.exp (a.val x)

def diff (i : Fin 3) : Expr → Expr
  | lit _ => 0
  | var j => if i=j then 1 else 0
  | add a b => diff i a+diff i b
  | neg a => -diff i a
  | mul a b => diff i a*b+a*diff i b
  | inv a => -(diff i a*a⁻¹*a⁻¹)
  | exp a => (exp a)*diff i a

def safe : Expr → (Fin 3 → ℝ) → Prop
  | lit _, _ | var _, _ => True
  | add a b, x | mul a b, x => a.safe x ∧ b.safe x
  | neg a,x | exp a,x => a.safe x
  | inv a,x => a.safe x ∧ a.val x≠0

@[simp] theorem val_lit (q : ℚ) (x : Fin 3→ℝ) : (lit q).val x=(q:ℝ) := rfl
@[simp] theorem val_zero (x : Fin 3→ℝ) : (0:Expr).val x=0 := by
  change ((0 : ℚ) : ℝ) = 0
  exact Rat.cast_zero
@[simp] theorem val_one (x : Fin 3→ℝ) : (1:Expr).val x=1 := by
  change ((1 : ℚ) : ℝ) = 1
  exact Rat.cast_one
@[simp] theorem val_var (i : Fin 3) (x : Fin 3→ℝ) : (var i).val x=x i := rfl
@[simp] theorem val_add (a b : Expr) (x : Fin 3→ℝ) : (a+b).val x=a.val x+b.val x := rfl
@[simp] theorem val_sub (a b : Expr) (x : Fin 3→ℝ) : (a-b).val x=a.val x-b.val x := rfl
@[simp] theorem val_neg (a : Expr) (x : Fin 3→ℝ) : (-a).val x= -a.val x := rfl
@[simp] theorem val_mul (a b : Expr) (x : Fin 3→ℝ) : (a*b).val x=a.val x*b.val x := rfl
@[simp] theorem val_inv (a : Expr) (x : Fin 3→ℝ) : (a⁻¹).val x=(a.val x)⁻¹ := rfl
@[simp] theorem val_exp (a : Expr) (x : Fin 3→ℝ) : (exp a).val x=Real.exp (a.val x) := rfl

/-- Exact directional derivative of the expression along a line. -/
theorem line_deriv (e : Expr) (x v : Fin 3→ℝ) (t : ℝ)
    (hs : e.safe (fun j=>x j+t*v j)) :
    HasDerivAt (fun s=>e.val (fun j=>x j+s*v j))
      (∑ j, (e.diff j).val (fun i=>x i+t*v i)*v j) t := by
  induction e with
  | lit q =>
      simpa [diff,val,Fin.sum_univ_three] using (hasDerivAt_const t (q:ℝ))
  | var i =>
      have h := ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
      convert h using 1
      · rfl
      · fin_cases i <;> simp [diff,Fin.sum_univ_three]
  | add a b ha hb =>
      obtain ⟨haS,hbS⟩ := hs
      convert (ha haS).add (hb hbS) using 1
      · rfl
      · simp [diff,Fin.sum_univ_three]
        ring
  | neg a ha =>
      convert (ha hs).neg using 1
      · rfl
      · simp [diff,Fin.sum_univ_three]
  | mul a b ha hb =>
      obtain ⟨haS,hbS⟩ := hs
      convert (ha haS).mul (hb hbS) using 1
      · rfl
      · simp [diff,val,Fin.sum_univ_three]
        ring
  | inv a ha =>
      obtain ⟨haS,hnz⟩ := hs
      convert (ha haS).inv hnz using 1
      · rfl
      · simp [diff,val,Fin.sum_univ_three]
        field_simp
  | exp a ha =>
      convert (ha hs).exp using 1
      · rfl
      · simp [diff,val,Fin.sum_univ_three]
        ring

open Inclusion IntervalDyadicReal
def encl : Expr → (Fin 3→Inclusion.Interval Dyadic) → ℕ → Inclusion.Interval Dyadic
  | lit q,_,p => rat q p
  | var i,box,_ => box i
  | add a b,box,p => roundOut ((a.encl box p).add (b.encl box p)) p
  | neg a,box,p => (a.encl box p).neg
  | mul a b,box,p => roundOut ((a.encl box p).mul (b.encl box p)) p
  | inv a,box,p => posRecip (a.encl box p) p
  | exp a,box,p => IntervalDyadicReal.exp (a.encl box p) p

theorem encl_mem (e : Expr) (x : Fin 3→ℝ) (box : Fin 3→Inclusion.Interval Dyadic)
    (p : ℕ) (hx : ∀ i,x i∈box i) : e.val x∈e.encl box p := by
  induction e with
  | lit q => exact ratCast_mem q p
  | var i => exact hx i
  | add a b ha hb => exact roundOut_mem (add_mem ha hb) p
  | neg a ha => exact neg_mem ha
  | mul a b ha hb => exact roundOut_mem (mul_mem ha hb) p
  | inv a ha => exact posRecip_mem ha p
  | exp a ha => exact exp_mem ha p

end Expr
end GaussianAD

namespace GaussianAD
open GaussianAD.Expr
open Inclusion IntervalDyadicReal
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def pE : Expr := .var 0
def dE : Expr := .var 1
def bE : Expr := .var 2
def halfE : Expr := .lit (1/2)
def AExp (t : Expr) (n : ℕ) : Expr :=
  let s := t+bE
  let e := Expr.exp (-halfE*sq s)
  match n with
  | 0 => 1+e-Expr.exp (-halfE*sq bE)
  | 1 => -s*e
  | 2 => (sq s-1)*e
  | _ => (3*s-cube s)*e

def B1E : Expr := pE+(1-pE)*AExp (-dE) 0
def B2E : Expr := pE*AExp dE 0+(1-pE)
def r1E : Expr := (pE*AExp 0 1+(1-pE)*AExp (-dE) 1)/B1E
def r2E : Expr := (pE*AExp dE 1+(1-pE)*AExp 0 1)/B2E
def qE : Expr := (r1E-r2E)/dE
def FExp : Fin 3→Expr :=
  ![B2E-B1E*Expr.exp (halfE*dE*(r1E+r2E)),
    pE*AExp 0 2+(1-pE)*AExp (-dE) 2-B1E*(sq r1E-qE),
    pE*AExp 0 3+(1-pE)*AExp (-dE) 3-B1E*(cube r1E-3*qE*r1E)]

def inverseApprox : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1135.8384053,-121.282198128,-7.58205053382;
     -959486.715608,66187.8475185,6449.45746746;
     -336398.040039,23131.8352835,2237.60835814]

def TExp (i : Fin 3) : Expr :=
  .var i-(.lit (inverseApprox i 0)*FExp 0+
    .lit (inverseApprox i 1)*FExp 1+.lit (inverseApprox i 2)*FExp 2)

def numer : Fin 3→ℤ := ![499864293228238732355655,549147564387346691888789,91070477872813806940958]
def den : ℕ := 10^24
def radNum : ℤ := 10^7
noncomputable def center (i : Fin 3) : ℝ := (numer i:ℝ)/den
noncomputable def radius : ℝ := (radNum:ℝ)/den
def Box (x : Fin 3→ℝ) : Prop := ∀ i, |x i-center i|≤radius

def ibox (i : Fin 3) : Inclusion.Interval Dyadic := ratBall (numer i) radNum den 100
def icenter (i : Fin 3) : Inclusion.Interval Dyadic := ratBall (numer i) 0 den 100

private theorem ibox_mem {x : Fin 3→ℝ} (hx : Box x) : ∀ i,x i∈ibox i := by
  intro i
  exact ratBall_mem (hx i) 100
private theorem icenter_mem : ∀ i,center i∈icenter i := by
  intro i
  apply ratBall_mem _ 100
  simp [center]

def small (I : Inclusion.Interval Dyadic) (b : ℚ) : Bool :=
  match I.lb,I.ub with
  | some l,some u => decide (-b≤l.toRat) && decide (u.toRat≤b)
  | _,_=>false

private theorem small_abs {I : Inclusion.Interval Dyadic} {b : ℚ} {x : ℝ}
    (hx : x∈I) (h : small I b = true) : |x|≤(b:ℝ) := by
  rw [mem_iff_mem_map,Inclusion.Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l,_ | u⟩
  · simp [small] at h
  · simp [small] at h
  · simp [small] at h
  · have hh : -b≤l.toRat ∧ u.toRat≤b := by simpa [small] using h
    apply abs_le.mpr
    constructor
    · exact (by unfold Dyadic.toReal; exact_mod_cast hh.1 : -(b:ℝ)≤Dyadic.toReal l).trans (hx.1 l rfl)
    · exact (hx.2 u rfl).trans (by unfold Dyadic.toReal; exact_mod_cast hh.2 : Dyadic.toReal u≤(b:ℝ))


end GaussianAD

namespace GaussianAD
open GaussianAD.Expr Inclusion IntervalDyadicReal
open scoped BigOperators Matrix Topology

def posI (I : Inclusion.Interval Dyadic) : Bool :=
  match I.lb with
  | some l => decide (0<l.toRat)
  | _ => false

private theorem posI_pos {I : Inclusion.Interval Dyadic} {x : ℝ}
    (hx : x∈I) (h : posI I=true) : 0<x := by
  rw [mem_iff_mem_map,Inclusion.Interval.mem_map_iff] at hx
  rcases I with ⟨_ | l,u⟩
  · simp [posI] at h
  · have hl : 0<l.toRat := by simpa [posI] using h
    have h1 : 0<Dyadic.toReal l := by unfold Dyadic.toReal; exact_mod_cast hl
    exact h1.trans_le (hx.1 l rfl)

def Expr.safeI : Expr→(Fin 3→Inclusion.Interval Dyadic)→ℕ→Bool
  | .lit _,_,_ | .var _,_,_ => true
  | .add a b,box,p | .mul a b,box,p => a.safeI box p && b.safeI box p
  | .neg a,box,p | .exp a,box,p => a.safeI box p
  | .inv a,box,p => a.safeI box p && posI (a.encl box p)

theorem Expr.safe_from_interval (e : Expr) (x : Fin 3→ℝ)
    (box : Fin 3→Inclusion.Interval Dyadic) (p : ℕ) (hx : ∀ i,x i∈box i)
    (he : e.safeI box p=true) : e.safe x := by
  induction e with
  | lit | var => trivial
  | add a b ha hb | mul a b ha hb =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp he
      exact ⟨ha h1,hb h2⟩
  | neg a ha | exp a ha => exact ha he
  | inv a ha =>
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp he
      exact ⟨ha h1,(posI_pos (a.encl_mem x box p hx) h2).ne'⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem defect_small (i j : Fin 3) :
    small ((TExp i).diff j |>.encl ibox 100) (1/20)=true := by
  fin_cases i <;> fin_cases j <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem T_safeI (i : Fin 3) : (TExp i).safeI ibox 100=true := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem center_small (i : Fin 3) :
    small ((TExp i-.var i).encl icenter 100) (1/10^18)=true := by
  fin_cases i <;> decide +kernel

noncomputable def T (x : Fin 3→ℝ) (i : Fin 3) : ℝ := (TExp i).val x

private theorem T_safe (i : Fin 3) {x : Fin 3→ℝ} (hx : Box x) : (TExp i).safe x :=
  (TExp i).safe_from_interval x ibox 100 (ibox_mem hx) (T_safeI i)
private theorem derivative_bound {x : Fin 3→ℝ} (hx : Box x) (i j : Fin 3) :
    |((TExp i).diff j).val x|≤1/20 := by
  have h := small_abs (((TExp i).diff j).encl_mem x ibox 100 (ibox_mem hx)) (defect_small i j)
  convert h using 1
  norm_num
private theorem displacement_bound (i : Fin 3) : |T center i-center i|≤1/10^18 := by
  have h := small_abs ((TExp i-.var i).encl_mem center icenter 100 icenter_mem) (center_small i)
  change |T center i-center i|≤_
  simpa [T] using h

private theorem radius_pos : 0<radius := by norm_num [radius,radNum,den]
private theorem box_center : Box center := fun i => by simpa using radius_pos.le

private theorem segment_box {x y : Fin 3→ℝ} (hx : Box x) (hy : Box y)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    Box (fun j=>x j+t*(y j-x j)) := by
  intro j
  have heq : x j+t*(y j-x j)-center j=(1-t)*(x j-center j)+t*(y j-center j) := by ring
  rw [heq]
  calc
    _ ≤ |(1-t)*(x j-center j)|+|t*(y j-center j)| := abs_add_le _ _
    _ = (1-t)*|x j-center j|+t*|y j-center j| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [ht.2]),abs_of_nonneg ht.1]
    _ ≤ (1-t)*radius+t*radius := add_le_add
      (mul_le_mul_of_nonneg_left (hx j) (by linarith [ht.2]))
      (mul_le_mul_of_nonneg_left (hy j) ht.1)
    _ = _ := by ring

private theorem T_lipschitz {x y : Fin 3→ℝ} (hx : Box x) (hy : Box y) (i : Fin 3) :
    |T y i-T x i|≤(1/2)*dist y x := by
  let v : Fin 3→ℝ := fun j=>y j-x j
  let f : ℝ→ℝ := fun t=>T (fun j=>x j+t*v j) i
  let f' : ℝ→ℝ := fun t=>∑ j, ((TExp i).diff j).val (fun k=>x k+t*v k)*v j
  have hder (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) : HasDerivAt f (f' t) t :=
    (TExp i).line_deriv x v t (T_safe i (segment_box hx hy ht))
  have hc : ContinuousOn f (Set.Icc 0 1) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  obtain ⟨c,hc0,hceq⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0:ℝ)<1)
    hc (fun t ht=>hder t ⟨ht.1.le,ht.2.le⟩)
  have hf0 : f 0=T x i := by simp [f]
  have hf1 : f 1=T y i := by simp [f,v]
  rw [hf0,hf1] at hceq
  norm_num at hceq
  rw [← hceq]
  have hb := segment_box hx hy (show c∈Set.Icc (0:ℝ) 1 from ⟨hc0.1.le,hc0.2.le⟩)
  have hdist : ∀ j, |v j|≤dist y x := by
    intro j
    have h := (dist_pi_le_iff (dist_nonneg : 0≤dist y x)).mp (le_rfl : dist y x≤dist y x) j
    simpa [v,Real.dist_eq] using h
  unfold f'
  calc
    _ ≤ ∑ j, |((TExp i).diff j).val (fun k=>x k+c*v k)*v j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3,(1/20:ℝ)*dist y x := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (derivative_bound hb i j) (hdist j) (abs_nonneg _) (by norm_num)
    _ ≤ _ := by simp; linarith [dist_nonneg (x:=y) (y:=x)]

private theorem box_eq : {x : Fin 3→ℝ | Box x} = Metric.closedBall center radius := by
  ext x
  simp only [Set.mem_ofPred_eq,Metric.mem_closedBall,Box,dist_pi_le_iff radius_pos.le,Real.dist_eq]

private theorem T_maps : Set.MapsTo T {x | Box x} {x | Box x} := by
  intro x hx i
  have hd : dist x center≤radius := by rw [← Metric.mem_closedBall,← box_eq]; exact hx
  have hb := T_lipschitz box_center hx i
  calc
    |T x i-center i| ≤ |T x i-T center i|+|T center i-center i| := by
      have heq : T x i-center i=(T x i-T center i)+(T center i-center i) := by ring
      rw [heq]
      exact abs_add_le _ _
    _ ≤ (1/2)*dist x center+1/10^18 := add_le_add hb (displacement_bound i)
    _ ≤ radius := by norm_num [radius,radNum,den] at hd ⊢; linarith

theorem exists_fixed : ∃ x : Fin 3→ℝ, Box x ∧ T x=x := by
  have hcomplete : IsComplete {x : Fin 3→ℝ | Box x} := by rw [box_eq]; exact Metric.isClosed_closedBall.isComplete
  have hcontract : ContractingWith (1/2 : NNReal) (T_maps.restrict T _ _) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.1) (T y.1)≤(1/2:NNReal)*dist x.1 y.1
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq]
    exact T_lipschitz y.2 x.2 i
  obtain ⟨x,hx,hfix,_,_⟩ := hcontract.exists_fixedPoint' hcomplete T_maps box_center (by simp)
  exact ⟨x,hx,hfix⟩

noncomputable def F (x : Fin 3→ℝ) (i : Fin 3) : ℝ := (FExp i).val x

private theorem inverseApprox_det_ne_zero : inverseApprox.det≠0 := by
  norm_num [inverseApprox,Matrix.det_fin_three]

theorem exact_root : ∃ x : Fin 3→ℝ, Box x ∧ F x=0 := by
  obtain ⟨x,hx,hfix⟩ := exists_fixed
  let B : Matrix (Fin 3) (Fin 3) ℝ := inverseApprox.map (algebraMap ℚ ℝ)
  have hB : B.det≠0 := by
    have h := inverseApprox_det_ne_zero
    have he : B.det=(inverseApprox.det:ℝ) := by
      change (inverseApprox.map (algebraMap ℚ ℝ)).det = _
      rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
      rfl
    rw [he]
    exact_mod_cast h
  have he : B*ᵥ F x=0 := by
    ext i
    have h := congrFun hfix i
    unfold T at h
    -- expand the exact expression x_i - B F(x)
    simp only [TExp,val_sub,val_var,val_lit,val_add,val_mul] at h
    simp [B,F,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
    linarith
  refine ⟨x,hx,?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.mpr hB))) (by simpa using he)

end GaussianAD


/-!
# Global zero counting for the degenerate Gaussian residual

Repeated weighted Rolle arguments and a strictly convex polynomial factor
exclude any further real zeros of the normalized residual. The theorem
uses explicit equalities and inequalities on the model parameters.
-/

namespace GaussianLocalZeroCount

private theorem weighted_rolle {f g w : ℝ→ℝ} (hpos : ∀ t, w t ≠ 0)
    (hder : ∀ t, HasDerivAt (fun z => w z*f z) (w t*g t) t)
    {a b : ℝ} (hab : a<b) (ha : f a=0) (hb : f b=0) :
    ∃ c, a<c ∧ c<b ∧ g c=0 := by
  have hcont : Continuous (fun z=>w z*f z) :=
    continuous_iff_continuousAt.mpr (fun x=>(hder x).continuousAt)
  obtain ⟨c,hc,hzero⟩ := exists_hasDerivAt_eq_zero hab hcont.continuousOn
    (by simp [ha,hb]) (fun x _ => hder x)
  exact ⟨c,hc.1,hc.2,(mul_eq_zero.mp hzero).resolve_left (hpos c)⟩

private theorem no_three {P : ℝ→ℝ} (hP : StrictConvexOn ℝ Set.univ P)
    {x y z : ℝ} (hxy : x<y) (hyz : y<z) (hx : P x=0) (hy : P y=0) (hz : P z=0) :
    False := by
  have hseg : y ∈ openSegment ℝ x z := by
    rw [openSegment_eq_Ioo (hxy.trans hyz)]
    exact ⟨hxy,hyz⟩
  have h := hP.lt_on_openSegment (Set.mem_univ x) (Set.mem_univ z) (hxy.trans hyz).ne hseg
  rw [hx,hy,hz,max_self] at h
  exact (lt_irrefl 0) h

/-- A repeated weighted Rolle argument for a quadruple and a double zero.
A third zero would force three distinct nonzero zeros of a strictly convex
factor of the last derivative. -/
theorem no_extra_zero {G H J F P : ℝ→ℝ} {d : ℝ} (hd : 0<d)
    (hG0 : G 0=0) (hGd : G d=0) (hH0 : H 0=0) (hHd : H d=0)
    (hJ0 : J 0=0) (_hF0 : F 0=0)
    (hw1 : ∃ w : ℝ→ℝ, (∀ t,w t≠0) ∧ ∀ t, HasDerivAt (fun z=>w z*G z) (w t*H t) t)
    (hw2 : ∃ w : ℝ→ℝ, (∀ t,w t≠0) ∧ ∀ t, HasDerivAt (fun z=>w z*H z) (w t*J t) t)
    (hF : ∀ t, J t=0 → F t=0)
    (hder : ∀ t, ∃ c : ℝ, c≠0 ∧ HasDerivAt F (c*t*P t) t)
    (hP : StrictConvexOn ℝ Set.univ P) :
    ∀ t, t≠0 → t≠d → G t≠0 := by
  intro t ht0 htd ht
  obtain ⟨w1,hpos1,h1⟩ := hw1
  obtain ⟨w2,hpos2,h2⟩ := hw2
  have hrolle1 {a b} (hab:a<b) (ha:G a=0) (hb:G b=0) :
      ∃ c,a<c ∧ c<b ∧ H c=0 := weighted_rolle hpos1 h1 hab ha hb
  have hrolle2 {a b} (hab:a<b) (ha:H a=0) (hb:H b=0) :
      ∃ c,a<c ∧ c<b ∧ J c=0 := weighted_rolle hpos2 h2 hab ha hb
  have hdiff : ∀ t, DifferentiableAt ℝ F t := fun t =>
    let ⟨_,_,hc⟩ := hder t; hc.differentiableAt
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun t => (hdiff t).continuousAt)
  have hrolle3 {a b} (hab:a<b) (ha:J a=0) (hb:J b=0) :
      ∃ c,a<c ∧ c<b ∧ c*P c=0 := by
    obtain ⟨c,hc,hzero⟩ := exists_deriv_eq_zero hab hcont.continuousOn
      ((hF a ha).trans (hF b hb).symm)
    obtain ⟨k,hk,hderc⟩ := hder c
    rw [hderc.deriv] at hzero
    have hprod : k*(c*P c)=0 := by linear_combination hzero
    exact ⟨c,hc.1,hc.2,(mul_eq_zero.mp hprod).resolve_left hk⟩
  -- If the second weighted derivative has four ordered zeros, with 0 among
  -- them, the final Rolle points are three nonzero roots of P.
  have last {a b c e : ℝ} (hab:a<b) (hbc:b<c) (hce:c<e)
      (ha:J a=0) (hb:J b=0) (hc:J c=0) (he:J e=0)
      (hpos : a=0 ∨ b=0) : False := by
    obtain ⟨i,hia,hib,hi⟩ := hrolle3 hab ha hb
    obtain ⟨j,hjb,hjc,hj⟩ := hrolle3 hbc hb hc
    obtain ⟨k,hkc,hke,hk⟩ := hrolle3 hce hc he
    have hi0 : i≠0 := by rcases hpos with h | h <;> linarith
    have hj0 : j≠0 := by rcases hpos with h | h <;> linarith
    have hk0 : k≠0 := by rcases hpos with h | h <;> linarith
    exact no_three hP (hib.trans hjb) (hjc.trans hkc)
      ((mul_eq_zero.mp hi).resolve_left hi0) ((mul_eq_zero.mp hj).resolve_left hj0)
      ((mul_eq_zero.mp hk).resolve_left hk0)
  have second {a b c e : ℝ} (hab:a<b) (hbc:b<c) (hce:c<e)
      (ha:H a=0) (hb:H b=0) (hc:H c=0) (he:H e=0)
      (hpos : a=0 ∨ b=0) : False := by
    obtain ⟨i,hia,hib,hi⟩ := hrolle2 hab ha hb
    obtain ⟨j,hjb,hjc,hj⟩ := hrolle2 hbc hb hc
    obtain ⟨k,hkc,hke,hk⟩ := hrolle2 hce hc he
    rcases hpos with ha0 | hb0
    · exact last (a:=0) (b:=i) (c:=j) (e:=k) (by linarith)
        (hib.trans hjb) (hjc.trans hkc) hJ0 hi hj hk (Or.inl rfl)
    · exact last (a:=i) (b:=0) (c:=j) (e:=k) (by linarith) (by linarith)
        (hjc.trans hkc) hi hJ0 hj hk (Or.inr rfl)
  rcases lt_or_gt_of_ne ht0 with htlt | htgt
  · obtain ⟨a,hat,ha0,ha⟩ := hrolle1 htlt ht hG0
    obtain ⟨b,hb0,hbd,hb⟩ := hrolle1 hd hG0 hGd
    exact second ha0 hb0 hbd ha hH0 hb hHd (Or.inr rfl)
  · rcases lt_or_gt_of_ne htd with hdlt | hdgt
    · obtain ⟨a,ha0,hat,ha⟩ := hrolle1 htgt hG0 ht
      obtain ⟨b,hbt,hbd,hb⟩ := hrolle1 hdlt ht hGd
      exact second ha0 (hat.trans hbt) hbd hH0 ha hb hHd (Or.inl rfl)
    · obtain ⟨a,ha0,had,ha⟩ := hrolle1 hd hG0 hGd
      obtain ⟨b,hbd,hbt,hb⟩ := hrolle1 hdgt hGd ht
      exact second ha0 had hbd hH0 ha hHd hb (Or.inl rfl)


/-- Parameters of the exponentially rescaled Gaussian residual. -/
structure Parameters where
  c : ℝ
  a0 : ℝ
  a1 : ℝ
  B : ℝ
  q : ℝ
  d : ℝ
  b : ℝ
  r : ℝ

namespace Parameters
noncomputable def a (z : Parameters) : ℝ := 1-z.q
noncomputable def E0 (t : ℝ) : ℝ := Real.exp (t^2/2)
noncomputable def E1 (z : Parameters) (t : ℝ) : ℝ :=
  Real.exp (z.a*t^2/2+z.r*t)
noncomputable def G (z : Parameters) (t : ℝ) : ℝ :=
  z.c*E0 t + z.a0*Real.exp (-z.b*t) + z.a1*Real.exp ((z.d-z.b)*t) - z.B*z.E1 t
noncomputable def H (z : Parameters) (t : ℝ) : ℝ :=
  z.c*(t+z.b)*E0 t + z.a1*z.d*Real.exp ((z.d-z.b)*t) -
    z.B*(z.a*t+z.r+z.b)*z.E1 t
noncomputable def Q (z : Parameters) (t : ℝ) : ℝ := 1+(t+z.b)*(t+z.b-z.d)
noncomputable def U (z : Parameters) (t : ℝ) : ℝ :=
  z.a+(z.a*t+z.r+z.b)*(z.a*t+z.r+z.b-z.d)
noncomputable def Q' (z : Parameters) (t : ℝ) : ℝ := 2*t+2*z.b-z.d
noncomputable def U' (z : Parameters) (t : ℝ) : ℝ :=
  z.a*(2*(z.a*t+z.r+z.b)-z.d)
noncomputable def J (z : Parameters) (t : ℝ) : ℝ :=
  z.c*z.Q t*E0 t-z.B*z.U t*z.E1 t
noncomputable def N (z : Parameters) (t : ℝ) : ℝ :=
  (z.q*t-z.r)*z.Q t*z.U t+z.Q' t*z.U t-z.Q t*z.U' t
noncomputable def R (z : Parameters) (t : ℝ) : ℝ :=
  z.c/z.B*(z.Q t/z.U t)*Real.exp (z.q*t^2/2-z.r*t)-1

private theorem E0_deriv (t : ℝ) : HasDerivAt E0 (t*E0 t) t := by
  convert (((hasDerivAt_id t).pow 2).div_const 2).exp using 1
  · rfl
  · simp [E0,id]; ring

private theorem E1_deriv (z : Parameters) (t : ℝ) :
    HasDerivAt z.E1 ((z.a*t+z.r)*z.E1 t) t := by
  have h1 := (((hasDerivAt_id t).pow 2).const_mul z.a).div_const 2
  have h2 := (hasDerivAt_id t).const_mul z.r
  convert (h1.add h2).exp using 1
  · rfl
  · simp [E1,id]; ring

private theorem G_deriv (z : Parameters) (t : ℝ) :
    HasDerivAt z.G (z.H t-z.b*z.G t) t := by
  have h0 := (E0_deriv t).const_mul z.c
  have h1 := ((hasDerivAt_id t).const_mul (-z.b)).exp.const_mul z.a0
  have h2 := ((hasDerivAt_id t).const_mul (z.d-z.b)).exp.const_mul z.a1
  have h3 := (E1_deriv z t).const_mul z.B
  convert ((h0.add h1).add h2).sub h3 using 1
  · rfl
  · simp [G,H,E1,id]; ring

private theorem H_deriv (z : Parameters) (t : ℝ) :
    HasDerivAt z.H (z.J t+(z.d-z.b)*z.H t) t := by
  have h0 := (((hasDerivAt_id t).add_const z.b).mul (E0_deriv t)).const_mul z.c
  have h1 := ((hasDerivAt_id t).const_mul (z.d-z.b)).exp.const_mul (z.a1*z.d)
  have h2 := ((((hasDerivAt_id t).const_mul z.a).add_const z.r).add_const z.b).mul
    (E1_deriv z t)
  convert (h0.add h1).sub (h2.const_mul z.B) using 1
  · funext v; simp [H,id,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]; ring
  · simp [H,J,Q,U,E1,id]; ring

private theorem Q_deriv (z : Parameters) (t : ℝ) : HasDerivAt z.Q (z.Q' t) t := by
  have h := ((hasDerivAt_id t).add_const z.b)
  convert (h.mul (h.sub_const z.d)).const_add 1 using 1
  · rfl
  · simp [Q',id]; ring

private theorem U_deriv (z : Parameters) (t : ℝ) : HasDerivAt z.U (z.U' t) t := by
  have h := (((hasDerivAt_id t).const_mul z.a).add_const z.r).add_const z.b
  convert (h.mul (h.sub_const z.d)).const_add z.a using 1
  · rfl
  · simp [U',id]; ring

private theorem R_deriv (z : Parameters) (t : ℝ) (hU : 0<z.U t) :
    HasDerivAt z.R
      ((z.c/z.B*Real.exp (z.q*t^2/2-z.r*t)/(z.U t)^2)*(z.N t)) t := by
  have hr := (Q_deriv z t).div (U_deriv z t) hU.ne'
  have he := ((((hasDerivAt_id t).pow 2).const_mul z.q).div_const 2).sub
      ((hasDerivAt_id t).const_mul z.r)
  convert ((hr.const_mul (z.c/z.B)).mul he.exp).sub_const 1 using 1
  · rfl
  · simp only [id_eq,N,Pi.pow_apply,Pi.sub_apply,Pi.div_apply]
    field_simp [hU.ne']
    ring

private theorem J_zero_R_zero (z : Parameters) (hc : 0<z.c) (hB : 0<z.B) (t : ℝ)
    (hU : 0<z.U t) (hj : z.J t=0) : z.R t=0 := by
  have he : E0 t= z.E1 t*Real.exp (z.q*t^2/2-z.r*t) := by
    unfold E0 E1 a
    rw [← Real.exp_add]
    congr 1
    ring
  unfold J at hj
  rw [he] at hj
  have hprod : z.c*z.Q t*Real.exp (z.q*t^2/2-z.r*t)=z.B*z.U t := by
    apply (mul_right_cancel₀ (show z.E1 t≠0 from (Real.exp_pos _).ne'))
    linear_combination hj
  unfold R
  have heq : z.c/z.B*(z.Q t/z.U t)*Real.exp (z.q*t^2/2-z.r*t) =
      (z.c*z.Q t*Real.exp (z.q*t^2/2-z.r*t))/(z.B*z.U t) := by
    field_simp [hB.ne',hU.ne']
  rw [heq,hprod,div_self (mul_ne_zero hB.ne' hU.ne'),sub_self]

noncomputable def q0 (z : Parameters) := 1+z.b*(z.b-z.d)
noncomputable def q1 (z : Parameters) := 2*z.b-z.d
noncomputable def u0 (z : Parameters) := z.a+(z.r+z.b)*(z.r+z.b-z.d)
noncomputable def u1 (z : Parameters) := z.a*(2*(z.r+z.b)-z.d)
noncomputable def u2 (z : Parameters) := z.a^2
noncomputable def w0 (z : Parameters) := z.q0*z.u0
noncomputable def w1 (z : Parameters) := z.q0*z.u1+z.q1*z.u0
noncomputable def w2 (z : Parameters) := z.q0*z.u2+z.q1*z.u1+z.u0
noncomputable def w3 (z : Parameters) := z.q1*z.u2+z.u1
noncomputable def w4 (z : Parameters) := z.u2
noncomputable def n0 (z : Parameters) := -z.r*z.w0+z.q1*z.u0-z.q0*z.u1
noncomputable def n1 (z : Parameters) := z.q*z.w0-z.r*z.w1+2*z.u0-2*z.q0*z.u2
noncomputable def n2 (z : Parameters) := z.q*z.w1-z.r*z.w2+z.u1-z.q1*z.u2
noncomputable def n3 (z : Parameters) := z.q*z.w2-z.r*z.w3
noncomputable def n4 (z : Parameters) := z.q*z.w3-z.r*z.w4
noncomputable def n5 (z : Parameters) := z.q*z.w4
noncomputable def P (z : Parameters) (t : ℝ) :=
  z.n1+z.n2*t+z.n3*t^2+z.n4*t^3+z.n5*t^4

private theorem N_factor (z : Parameters) (h0 : z.N 0=0) (t : ℝ) :
    z.N t=t*z.P t := by
  have heq : z.N t=z.n0+t*z.P t := by
    unfold N P n0 n1 n2 n3 n4 n5 w0 w1 w2 w3 w4 Q Q' U U' q0 q1 u0 u1 u2
    ring
  have hn0 : z.n0=0 := by
    unfold N Q Q' U U' at h0
    unfold n0 w0 q0 q1 u0 u1
    simpa [mul_assoc,mul_comm,mul_left_comm] using h0
  rw [heq,hn0,zero_add]

private theorem P_convex (z : Parameters) (_h3 : 0<z.n3) (h5 : 0<z.n5)
    (hdisc : (6*z.n4)^2 < 4*(12*z.n5)*(2*z.n3)) :
    StrictConvexOn ℝ Set.univ z.P := by
  have hd1 : ∀ t, HasDerivAt z.P (z.n2+2*z.n3*t+3*z.n4*t^2+4*z.n5*t^3) t := by
    intro t
    have h1 := (hasDerivAt_id t).const_mul z.n2
    have h2 := ((hasDerivAt_id t).pow 2).const_mul z.n3
    have h3 := ((hasDerivAt_id t).pow 3).const_mul z.n4
    have h4 := ((hasDerivAt_id t).pow 4).const_mul z.n5
    convert (((h1.const_add z.n1).add h2).add h3).add h4 using 1
    · rfl
    · simp [id]; ring
  have hd2 (t : ℝ) : HasDerivAt (deriv z.P) (2*z.n3+6*z.n4*t+12*z.n5*t^2) t := by
    have heq : deriv z.P = fun t=>z.n2+2*z.n3*t+3*z.n4*t^2+4*z.n5*t^3 :=
      funext fun v=>(hd1 v).deriv
    rw [heq]
    have h1 := (hasDerivAt_id t).const_mul (2*z.n3)
    have h2 := ((hasDerivAt_id t).pow 2).const_mul (3*z.n4)
    have h3 := ((hasDerivAt_id t).pow 3).const_mul (4*z.n5)
    convert ((h1.const_add z.n2).add h2).add h3 using 1
    · rfl
    · simp [id]; ring
  apply strictConvexOn_of_deriv2_pos' convex_univ
  · exact (continuous_iff_continuousAt.mpr (fun t => (hd1 t).continuousAt)).continuousOn
  · intro t _
    change 0<deriv (deriv z.P) t
    rw [(hd2 t).deriv]
    apply (mul_pos_iff_of_pos_left (show 0<4*(12*z.n5) by positivity)).mp
    nlinarith only [hdisc, sq_nonneg (2*(12*z.n5)*t+6*z.n4)]

theorem G_has_two_zeros (z : Parameters)
    (hd : 0<z.d) (hc : 0<z.c) (hB : 0<z.B)
    (hU : ∀ t, 0<z.U t)
    (hG0 : z.G 0=0) (hGd : z.G z.d=0)
    (hH0 : z.H 0=0) (hHd : z.H z.d=0) (hJ0 : z.J 0=0)
    (hN0 : z.N 0=0) (h3 : 0<z.n3) (h5 : 0<z.n5)
    (hdisc : (6*z.n4)^2 < 4*(12*z.n5)*(2*z.n3)) :
    ∀ t, t≠0 → t≠z.d → z.G t≠0 := by
  apply no_extra_zero (G:=z.G) (H:=z.H) (J:=z.J) (F:=z.R) (P:=z.P) hd hG0 hGd hH0 hHd hJ0 (J_zero_R_zero z hc hB 0 (hU 0) hJ0)
  · refine ⟨fun t=>Real.exp (z.b*t),fun t=>(Real.exp_pos _).ne',?_⟩
    intro t
    have h := ((hasDerivAt_id t).const_mul z.b).exp
    convert h.mul (G_deriv z t) using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  · refine ⟨fun t=>Real.exp (-(z.d-z.b)*t),fun t=>(Real.exp_pos _).ne',?_⟩
    intro t
    have h := ((hasDerivAt_id t).const_mul (-(z.d-z.b))).exp
    convert h.mul (H_deriv z t) using 1
    · rfl
    · simp only [id_eq,mul_one]; ring
  · intro t
    exact J_zero_R_zero z hc hB t (hU t)
  · intro t
    have hUt := hU t
    refine ⟨z.c/z.B*Real.exp (z.q*t^2/2-z.r*t)/(z.U t)^2,ne_of_gt (by positivity),?_⟩
    rw [mul_assoc,← N_factor z hN0 t]
    exact R_deriv z t (hU t)
  · exact P_convex z h3 h5 hdisc

end Parameters

end GaussianLocalZeroCount

namespace GaussianAD
open GaussianAD.Expr Inclusion IntervalDyadicReal GaussianLocalZeroCount
open scoped BigOperators Matrix Topology

@[simp] theorem Expr.val_div (a b : Expr) (x : Fin 3→ℝ) : (a/b).val x=a.val x/b.val x := rfl
@[simp] theorem Expr.val_sq (a : Expr) (x : Fin 3→ℝ) : (sq a).val x=(a.val x)^2 := by simp [sq,pow_two]
@[simp] theorem Expr.val_cube (a : Expr) (x : Fin 3→ℝ) : (cube a).val x=(a.val x)^3 := by simp [cube,pow_succ]
@[simp] theorem Expr.val_quart (a : Expr) (x : Fin 3→ℝ) : (quart a).val x=(a.val x)^4 := by simp [quart]; ring
@[simp] theorem Expr.val_nat (n : ℕ) (x : Fin 3→ℝ) : (OfNat.ofNat n : Expr).val x=n := by
  change ((n:ℚ):ℝ)=n
  norm_cast

@[simp] theorem Expr.val_2 (x : Fin 3→ℝ) : (2:Expr).val x=2 := by norm_num [Expr.val,OfNat.ofNat]
@[simp] theorem Expr.val_3 (x : Fin 3→ℝ) : (3:Expr).val x=3 := by norm_num [Expr.val,OfNat.ofNat]
@[simp] theorem Expr.val_4 (x : Fin 3→ℝ) : (4:Expr).val x=4 := by norm_num [Expr.val,OfNat.ofNat]
@[simp] theorem Expr.val_6 (x : Fin 3→ℝ) : (6:Expr).val x=6 := by norm_num [Expr.val,OfNat.ofNat]
@[simp] theorem Expr.val_12 (x : Fin 3→ℝ) : (12:Expr).val x=12 := by norm_num [Expr.val,OfNat.ofNat]
def cE : Expr := 1-Expr.exp (-halfE*sq bE)
def a0E : Expr := pE*Expr.exp (-halfE*sq bE)
def a1E : Expr := (1-pE)*Expr.exp (-halfE*sq (dE-bE))
noncomputable def zOf (x : Fin 3→ℝ) : Parameters :=
  ⟨cE.val x,a0E.val x,a1E.val x,B1E.val x,qE.val x,dE.val x,bE.val x,r1E.val x⟩
def aE : Expr := 1-qE
def q0E := 1+bE*(bE-dE)
def q1E := 2*bE-dE
def u0E := aE+(r1E+bE)*(r1E+bE-dE)
def u1E := aE*(2*(r1E+bE)-dE)
def u2E := sq aE
def w2E := q0E*u2E+q1E*u1E+u0E
def w3E := q1E*u2E+u1E
def n3E := qE*w2E-r1E*w3E
def n4E := qE*w3E-r1E*u2E
def n5E := qE*u2E
def GE (t : Expr) := cE*Expr.exp (halfE*sq t)+a0E*Expr.exp (-bE*t)+
  a1E*Expr.exp ((dE-bE)*t)-B1E*Expr.exp (halfE*aE*sq t+r1E*t)

theorem pos_val {x : Fin 3→ℝ} (hx : Box x) (e : Expr)
    (he : posI (e.encl ibox 100)=true) : 0<e.val x :=
  posI_pos (e.encl_mem x ibox 100 (ibox_mem hx)) he

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem root_inequalities {x : Fin 3→ℝ} (hx : Box x) :
    let z := zOf x
    0<z.d ∧ 0<z.c ∧ 0<z.B ∧ 0<z.a-z.d^2/4 ∧ 0<z.n3 ∧ 0<z.n5 ∧
    (6*z.n4)^2<4*(12*z.n5)*(2*z.n3) ∧ 0<z.G (-1) ∧
    0<z.G (z.d/2) ∧ 0<z.G (z.d+1) := by
  have hd := pos_val hx dE (by decide +kernel)
  have hc := pos_val hx cE (by decide +kernel)
  have hB := pos_val hx B1E (by decide +kernel)
  have hU := pos_val hx (aE-sq dE/4) (by decide +kernel)
  have h3 := pos_val hx n3E (by decide +kernel)
  have h5 := pos_val hx n5E (by decide +kernel)
  have hdisc := pos_val hx (4*(12*n5E)*(2*n3E)-sq (6*n4E)) (by decide +kernel)
  have h1 := pos_val hx (GE (-1)) (by decide +kernel)
  have h2 := pos_val hx (GE (halfE*dE)) (by decide +kernel)
  have h4 := pos_val hx (GE (dE+1)) (by decide +kernel)
  refine ⟨hd,hc,hB,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [aE,zOf,Parameters.a] using hU
  · simpa [n3E,w2E,w3E,q0E,q1E,u0E,u1E,u2E,aE,zOf,Parameters.n3,Parameters.w2,Parameters.w3,Parameters.q0,Parameters.q1,Parameters.u0,Parameters.u1,Parameters.u2,Parameters.a] using h3
  · simpa [n5E,u2E,aE,zOf,Parameters.n5,Parameters.w4,Parameters.u2,Parameters.a] using h5
  · simp only [val_sub,val_mul,val_sq] at hdisc
    apply sub_pos.mp
    convert hdisc using 1
    simp [n3E,n4E,n5E,w2E,w3E,q0E,q1E,u0E,u1E,u2E,aE,zOf,Parameters.n3,Parameters.n4,Parameters.n5,Parameters.w2,Parameters.w3,Parameters.w4,Parameters.q0,Parameters.q1,Parameters.u0,Parameters.u1,Parameters.u2,Parameters.a]
  · simpa [GE,aE,zOf,Parameters.G,Parameters.E0,Parameters.E1,Parameters.a,halfE,div_eq_mul_inv,mul_comm] using h1
  · simpa [GE,aE,zOf,Parameters.G,Parameters.E0,Parameters.E1,Parameters.a,halfE,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h2
  · simpa [GE,aE,zOf,Parameters.G,Parameters.E0,Parameters.E1,Parameters.a,halfE,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h4

end GaussianAD


end

/-! ## Strict positivity of the rescaled residual -/

section

namespace GaussianAD
open GaussianLocalZeroCount
private theorem continuous_G (z : Parameters) : Continuous z.G := by
  unfold Parameters.G Parameters.E0 Parameters.E1
  fun_prop

private theorem positive_between_zeros (G : ℝ→ℝ) (hc : Continuous G) {d : ℝ}
    (hd : 0<d) (hnz : ∀ t, t≠0 → t≠d → G t≠0)
    (hl : 0<G (-1)) (hm : 0<G (d/2)) (hr : 0<G (d+1)) :
    ∀ t, t≠0 → t≠d → 0<G t := by
  have sign_seg (t s : ℝ) (ht : G t≤0) (hs : 0<G s)
      (hseg : ∀ v∈Set.uIcc t s, v≠0 ∧ v≠d) : False := by
    have hmem : 0 ∈ Set.uIcc (G t) (G s) := by
      rw [Set.uIcc_of_le (ht.trans hs.le)]
      exact ⟨ht,hs.le⟩
    obtain ⟨v,hv,hv0⟩ := intermediate_value_uIcc (f:=G) hc.continuousOn hmem
    exact (hnz v (hseg v hv).1 (hseg v hv).2) hv0
  intro t ht0 htd
  by_contra! ht
  rcases lt_or_gt_of_ne ht0 with hleft | hright
  · apply sign_seg t (-1) ht hl
    intro v hv
    rw [Set.mem_uIcc] at hv
    rcases hv with h | h <;> constructor <;> linarith [h.1,h.2]
  · rcases lt_or_gt_of_ne htd with hmid | hright'
    · apply sign_seg t (d/2) ht hm
      intro v hv
      rw [Set.mem_uIcc] at hv
      rcases hv with h | h <;> constructor <;> linarith [h.1,h.2]
    · apply sign_seg t (d+1) ht hr
      intro v hv
      rw [Set.mem_uIcc] at hv
      rcases hv with h | h <;> constructor <;> linarith [h.1,h.2]


/-- Global positivity of the scaled Gaussian residual once the six exact
vanishing equations hold at the certified model parameters. -/
theorem strict_residual_of_equalities {x : Fin 3→ℝ} (hx : Box x)
    (hG0 : (zOf x).G 0=0) (hGd : (zOf x).G (zOf x).d=0)
    (hH0 : (zOf x).H 0=0) (hHd : (zOf x).H (zOf x).d=0)
    (hJ0 : (zOf x).J 0=0) (hN0 : (zOf x).N 0=0) :
    ∀ t, t≠0 → t≠(zOf x).d → 0<(zOf x).G t := by
  let z := zOf x
  obtain ⟨hd,hc,hB,hU,h3,h5,hdisc,hl,hm,hr⟩ := root_inequalities hx
  have hu (t : ℝ) : 0<z.U t := by
    unfold Parameters.U
    nlinarith only [hU,sq_nonneg (z.a*t+z.r+z.b-z.d/2)]
  exact positive_between_zeros z.G (continuous_G z) hd
    (z.G_has_two_zeros hd hc hB hu hG0 hGd hH0 hHd hJ0 hN0 h3 h5 hdisc) hl hm hr

end GaussianAD

end

/-! ## Normalized model and exact parameter equations -/

section

open scoped BigOperators Matrix
namespace GaussianFamily

structure Model where
  p : ℝ
  d : ℝ
  b : ℝ
  r : ℝ
  s : ℝ
  q : ℝ
  B : ℝ
  D : ℝ

namespace Model
noncomputable def A (m : Model) (t : ℝ) : ℝ :=
  1+Real.exp (-((t+m.b)^2)/2)-Real.exp (-(m.b^2)/2)
noncomputable def Gaus (m : Model) (t : ℝ) : ℝ := Real.exp (-((t+m.b)^2)/2)
noncomputable def A1 (m : Model) (t : ℝ) : ℝ := -(t+m.b)*m.Gaus t
noncomputable def A2 (m : Model) (t : ℝ) : ℝ := ((t+m.b)^2-1)*m.Gaus t
noncomputable def A3 (m : Model) (t : ℝ) : ℝ := (3*(t+m.b)-(t+m.b)^3)*m.Gaus t
noncomputable def A4 (m : Model) (t : ℝ) : ℝ :=
  ((t+m.b)^4-6*(t+m.b)^2+3)*m.Gaus t
noncomputable def AD (m : Model) (t : ℝ) : ℕ → ℝ
  | 0 => m.A t
  | 1 => m.A1 t
  | 2 => m.A2 t
  | 3 => m.A3 t
  | _ => m.A4 t

noncomputable def K (m : Model) (t : ℝ) : ℝ :=
  m.B*Real.exp (m.r*t-m.q*t^2/2)
noncomputable def K1 (m : Model) (t : ℝ) : ℝ := (m.r-m.q*t)*m.K t
noncomputable def K2 (m : Model) (t : ℝ) : ℝ := ((m.r-m.q*t)^2-m.q)*m.K t
noncomputable def K3 (m : Model) (t : ℝ) : ℝ :=
  ((m.r-m.q*t)^3-3*m.q*(m.r-m.q*t))*m.K t
noncomputable def K4 (m : Model) (t : ℝ) : ℝ :=
  ((m.r-m.q*t)^4-6*m.q*(m.r-m.q*t)^2+3*m.q^2)*m.K t
noncomputable def KD (m : Model) (t : ℝ) : ℕ → ℝ
  | 0 => m.K t
  | 1 => m.K1 t
  | 2 => m.K2 t
  | 3 => m.K3 t
  | _ => m.K4 t

noncomputable def g (m : Model) (t : ℝ) : ℝ :=
  m.p*m.A t+(1-m.p)*m.A (t-m.d)-m.K t
noncomputable def gD (m : Model) (t : ℝ) (n : ℕ) : ℝ :=
  m.p*m.AD t n+(1-m.p)*m.AD (t-m.d) n-m.KD t n

/-- The parameter equations needed for an exact degenerate reference equilibrium. -/
structure Root (m : Model) : Prop where
  p_pos : 0 < m.p
  p_lt : m.p < 1
  d_pos : 0 < m.d
  b_pos : 0 < m.b
  q_pos : 0 < m.q
  B_pos : 0 < m.B
  D_pos : 0 < m.D
  B_eq : m.B=m.p+(1-m.p)*m.A (-m.d)
  D_eq : m.D=m.p*m.A m.d+(1-m.p)
  r_eq : m.B*m.r=m.p*m.A1 0+(1-m.p)*m.A1 (-m.d)
  s_eq : m.D*m.s=m.p*m.A1 m.d+(1-m.p)*m.A1 0
  q_eq : m.q*m.d=m.r-m.s
  D_exp : m.D=m.B*Real.exp (m.d*(m.r+m.s)/2)
  root2 : m.p*m.A2 0+(1-m.p)*m.A2 (-m.d)=m.B*(m.r^2-m.q)
  root3 : m.p*m.A3 0+(1-m.p)*m.A3 (-m.d)=m.B*(m.r^3-3*m.q*m.r)

@[simp] theorem A_zero (m : Model) : m.A 0=1 := by simp [A]
@[simp] theorem K_zero (m : Model) : m.K 0=m.B := by simp [K]
@[simp] theorem K_at_d (m : Model) (hm : m.Root) : m.K m.d=m.D := by
  unfold K
  rw [hm.D_exp]
  congr 2
  linear_combination -m.d/2*hm.q_eq

theorem gD_zero (m : Model) (hm : m.Root) : ∀ n : Fin 4, m.gD 0 n=0 := by
  intro n
  fin_cases n
  · simp [gD,AD,KD,m.A_zero,m.K_zero,hm.B_eq]
  · simp [gD,AD,KD,K1]
    linarith [hm.r_eq]
  · simp [gD,AD,KD,K2]
    linarith [hm.root2]
  · simp [gD,AD,KD,K3]
    linarith [hm.root3]

theorem gD_at_d (m : Model) (hm : m.Root) : m.gD m.d 0=0 ∧ m.gD m.d 1=0 := by
  have hr : m.r-m.q*m.d=m.s := by linarith [hm.q_eq]
  constructor
  · simp [gD,AD,KD,K_at_d m hm,hm.D_eq]
  · simp [gD,AD,KD,K1,hr,K_at_d m hm]
    linarith [hm.s_eq]

noncomputable def params (m : Model) : GaussianLocalZeroCount.Parameters :=
  ⟨1-Real.exp (-(m.b^2)/2), m.p*m.Gaus 0,(1-m.p)*m.Gaus (-m.d),
    m.B,m.q,m.d,m.b,m.r⟩

theorem exp_residual (m : Model) (t : ℝ) :
    m.params.G t = Real.exp (t^2/2)*m.g t := by
  let e0 := Real.exp (t^2/2)
  have h1 : e0*m.Gaus t=m.Gaus 0*Real.exp (-m.b*t) := by
    unfold e0 Gaus
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h2 : e0*m.Gaus (t-m.d)=m.Gaus (-m.d)*Real.exp ((m.d-m.b)*t) := by
    unfold e0 Gaus
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h3 : e0*Real.exp (m.r*t-m.q*t^2/2)=
      Real.exp ((1-m.q)*t^2/2+m.r*t) := by
    unfold e0
    rw [← Real.exp_add]
    congr 1
    ring
  have ha (v : ℝ) : m.A v=1-Real.exp (-(m.b^2)/2)+m.Gaus v := by unfold A Gaus; ring
  unfold params GaussianLocalZeroCount.Parameters.G GaussianLocalZeroCount.Parameters.E0
    GaussianLocalZeroCount.Parameters.E1 GaussianLocalZeroCount.Parameters.a g K
  change (1-Real.exp (-(m.b^2)/2))*e0 + m.p*m.Gaus 0*Real.exp (-m.b*t) +
    (1-m.p)*m.Gaus (-m.d)*Real.exp ((m.d-m.b)*t) -
    m.B*Real.exp ((1-m.q)*t^2/2+m.r*t) =
      e0*(m.p*m.A t+(1-m.p)*m.A (t-m.d)-m.B*Real.exp (m.r*t-m.q*t^2/2))
  rw [mul_assoc m.p, mul_assoc (1-m.p),← h1,← h2,← h3,ha,ha]
  ring


open GaussianLocalZeroCount

theorem zeros_at_zero (z : Parameters) (hc : 0<z.c)
    (e0 : z.c+z.a0+z.a1=z.B)
    (e1 : -z.b*z.a0+(z.d-z.b)*z.a1=z.B*z.r)
    (e2 : z.c+z.b^2*z.a0+(z.d-z.b)^2*z.a1=z.B*(z.a+z.r^2))
    (e3 : -z.b^3*z.a0+(z.d-z.b)^3*z.a1=z.B*(z.r^3+3*z.a*z.r)) :
    z.G 0=0 ∧ z.H 0=0 ∧ z.J 0=0 ∧ z.N 0=0 := by
  have j0 : z.c*z.Q 0=z.B*z.U 0 := by
    simp [Parameters.Q,Parameters.U]
    linear_combination e2+(2*z.b-z.d)*e1+z.b*(z.b-z.d)*e0
  have jp : z.c*z.Q' 0=z.B*(z.U' 0+z.r*z.U 0) := by
    simp [Parameters.Q',Parameters.U',Parameters.U]
    linear_combination e3+(2*z.b-z.d)*e2+z.b*(z.b-z.d)*e1
  refine ⟨?_,?_,?_,?_⟩
  · simp [Parameters.G,Parameters.E0,Parameters.E1]
    linarith
  · simp [Parameters.H,Parameters.E0,Parameters.E1]
    linear_combination e1+z.b*e0
  · simp [Parameters.J,Parameters.E0,Parameters.E1,j0]
  · apply (mul_right_cancel₀ hc.ne' : _*z.c=0*z.c → _)
    simp only [Parameters.N,zero_mul]
    linear_combination z.U 0*jp-(z.U' 0+z.r*z.U 0)*j0


theorem root_zeros_zero (m : Model) (hm : m.Root) (hc : 0 < m.params.c) :
    m.params.G 0=0 ∧ m.params.H 0=0 ∧ m.params.J 0=0 ∧ m.params.N 0=0 := by
  apply zeros_at_zero m.params hc
  · have h := hm.B_eq
    simp [params,A,Gaus] at h ⊢
    linear_combination -h
  · have h := hm.r_eq
    simp [params,A1,Gaus] at h ⊢
    linear_combination -h
  · have h := hm.root2
    have hB := hm.B_eq
    simp [params,Parameters.a,A2,A,Gaus] at h hB ⊢
    linear_combination h-hB
  · have h := hm.root3
    have hr := hm.r_eq
    simp [params,Parameters.a,A3,A1,Gaus] at h hr ⊢
    linear_combination h-3*hr

theorem root_zeros_d (m : Model) (hm : m.Root) :
    m.params.G m.d=0 ∧ m.params.H m.d=0 := by
  let z := m.params
  have hG : z.G m.d=0 := by
    rw [show z.G m.d=m.params.G m.d by rfl,m.exp_residual]
    have h := (m.gD_at_d hm).1
    change m.g m.d=0 at h
    rw [h,mul_zero]
  refine ⟨hG,?_⟩
  let e := Real.exp (m.d^2/2)
  have hA : m.Gaus (-m.d)*Real.exp ((m.d-m.b)*m.d)=e*m.Gaus 0 := by
    unfold Gaus e
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hB : m.B*z.E1 m.d=e*m.D := by
    rw [hm.D_exp]
    have hh : z.E1 m.d=e*Real.exp (m.d*(m.r+m.s)/2) := by
      unfold GaussianLocalZeroCount.Parameters.E1 e GaussianLocalZeroCount.Parameters.a
      rw [← Real.exp_add]
      congr 1
      change (1-m.q)*m.d^2/2+m.r*m.d=m.d^2/2+m.d*(m.r+m.s)/2
      linear_combination -m.d/2*hm.q_eq
    rw [hh]
    ring
  have hd : m.D=m.p*m.A m.d+(1-m.p) := hm.D_eq
  have hs := hm.s_eq
  have hq : (1-m.q)*m.d+m.r+m.b=m.d+m.s+m.b := by linarith [hm.q_eq,show (1-m.q)*m.d=m.d-m.q*m.d by ring]
  change (1-Real.exp (-(m.b^2)/2))*(m.d+m.b)*e+
    (1-m.p)*m.Gaus (-m.d)*m.d*Real.exp ((m.d-m.b)*m.d)-
    m.B*((1-m.q)*m.d+m.r+m.b)*z.E1 m.d=0
  rw [hq,show (1-m.p)*m.Gaus (-m.d)*m.d*Real.exp ((m.d-m.b)*m.d)=(1-m.p)*m.d*(m.Gaus (-m.d)*Real.exp ((m.d-m.b)*m.d)) by ring,
    show m.B*(m.d+m.s+m.b)*z.E1 m.d=(m.d+m.s+m.b)*(m.B*z.E1 m.d) by ring,hA,hB]
  unfold A at hd
  simp [A1,Gaus] at hs
  unfold Gaus
  simp only [zero_add]
  linear_combination e*((m.d+m.b)*(-hd)-hs)

end Model

namespace BoxData
open GaussianAD GaussianAD.Expr

noncomputable def model (x : Fin 3→ℝ) : Model :=
  ⟨pE.val x,dE.val x,bE.val x,r1E.val x,r2E.val x,qE.val x,B1E.val x,B2E.val x⟩

theorem AExp0_val (x : Fin 3→ℝ) (e : Expr) : (AExp e 0).val x=(model x).A (e.val x) := by
  simp [AExp,Model.A,model,halfE,div_eq_mul_inv,mul_comm]
theorem AExp1_val (x : Fin 3→ℝ) (e : Expr) : (AExp e 1).val x=(model x).A1 (e.val x) := by
  simp [AExp,Model.A1,Model.Gaus,model,halfE,div_eq_mul_inv,mul_comm]
theorem AExp2_val (x : Fin 3→ℝ) (e : Expr) : (AExp e 2).val x=(model x).A2 (e.val x) := by
  simp [AExp,Model.A2,Model.Gaus,model,halfE,div_eq_mul_inv,mul_comm]
theorem AExp3_val (x : Fin 3→ℝ) (e : Expr) : (AExp e 3).val x=(model x).A3 (e.val x) := by
  simp [AExp,Model.A3,Model.Gaus,model,halfE,div_eq_mul_inv,mul_comm]

theorem B_eq (x : Fin 3→ℝ) : (model x).B=(model x).p+(1-(model x).p)*(model x).A (-(model x).d) := by
  change B1E.val x=_
  simp only [B1E,val_add,val_sub,val_mul,val_neg,val_one,AExp0_val]
  rfl

theorem D_eq (x : Fin 3→ℝ) : (model x).D=(model x).p*(model x).A (model x).d+(1-(model x).p) := by
  change B2E.val x=_
  simp only [B2E,val_add,val_sub,val_mul,val_one,AExp0_val]
  rfl

theorem B_pos {x : Fin 3→ℝ} (hx : Box x) : 0<(model x).B :=
  pos_val hx B1E (by decide +kernel)
theorem D_pos {x : Fin 3→ℝ} (hx : Box x) : 0<(model x).D :=
  pos_val hx B2E (by decide +kernel)

theorem r_eq {x : Fin 3→ℝ} (hx : Box x) :
    (model x).B*(model x).r=(model x).p*(model x).A1 0+(1-(model x).p)*(model x).A1 (-(model x).d) := by
  have hB := (B_pos hx).ne'
  have h : (model x).r=((model x).p*(model x).A1 0+(1-(model x).p)*(model x).A1 (-(model x).d))/(model x).B := by
    change r1E.val x=_
    simp only [r1E,val_add,val_sub,val_mul,val_div,val_one,val_neg,AExp1_val,val_zero]
    rfl
  rw [h]
  field_simp

theorem s_eq {x : Fin 3→ℝ} (hx : Box x) :
    (model x).D*(model x).s=(model x).p*(model x).A1 (model x).d+(1-(model x).p)*(model x).A1 0 := by
  have hD := (D_pos hx).ne'
  have h : (model x).s=((model x).p*(model x).A1 (model x).d+(1-(model x).p)*(model x).A1 0)/(model x).D := by
    change r2E.val x=_
    simp only [r2E,val_add,val_sub,val_mul,val_div,val_one,AExp1_val,val_zero]
    rfl
  rw [h]
  field_simp

theorem d_pos {x : Fin 3→ℝ} (hx : Box x) : 0<(model x).d :=
  pos_val hx dE (by decide +kernel)

theorem q_eq {x : Fin 3→ℝ} (hx : Box x) :
    (model x).q*(model x).d=(model x).r-(model x).s := by
  change qE.val x*dE.val x=r1E.val x-r2E.val x
  simp only [qE,val_div,val_sub]
  exact div_mul_cancel₀ _ (d_pos hx).ne'

theorem root {x : Fin 3→ℝ} (hx : Box x) (hF : F x=0) : (model x).Root := by
  refine ⟨pos_val hx pE (by decide +kernel),?_,d_pos hx,
    pos_val hx bE (by decide +kernel),pos_val hx qE (by decide +kernel),
    B_pos hx,D_pos hx,B_eq x,D_eq x,r_eq hx,s_eq hx,q_eq hx,?_,?_,?_⟩
  · have h := pos_val hx (1-pE) (by decide +kernel)
    simpa [model] using h
  · have h := congrFun hF (0:Fin 3)
    change (B2E-B1E*Expr.exp (halfE*dE*(r1E+r2E))).val x=0 at h
    simp only [val_sub,val_mul,val_add,val_exp,halfE,val_lit] at h
    change (model x).D-(model x).B*Real.exp ((↑(1/2:ℚ):ℝ)*(model x).d*((model x).r+(model x).s))=0 at h
    rw [show (↑(1/2:ℚ):ℝ)*(model x).d*((model x).r+(model x).s)=(model x).d*((model x).r+(model x).s)/2 by push_cast; ring] at h
    exact sub_eq_zero.mp h
  · have h := congrFun hF (1:Fin 3)
    change (pE*AExp 0 2+(1-pE)*AExp (-dE) 2-B1E*(sq r1E-qE)).val x=0 at h
    simp only [val_add,val_sub,val_mul,val_one,val_zero,val_neg,AExp2_val,val_sq] at h
    exact sub_eq_zero.mp h
  · have h := congrFun hF (2:Fin 3)
    change (pE*AExp 0 3+(1-pE)*AExp (-dE) 3-B1E*(cube r1E-3*qE*r1E)).val x=0 at h
    simp only [val_add,val_sub,val_mul,val_one,val_zero,val_neg,AExp3_val,val_cube,val_3] at h
    exact sub_eq_zero.mp h

theorem model_params (x : Fin 3→ℝ) : (model x).params=zOf x := by
  simp [model,Model.params,Model.Gaus,zOf,cE,a0E,a1E,halfE,div_eq_mul_inv,mul_comm,GaussianLocalZeroCount.Parameters.mk.injEq]
  left
  ring

theorem strict_residual {x : Fin 3→ℝ} (hx : Box x) (hF : F x=0) :
    ∀ t, t≠0 → t≠(model x).d → 0<(model x).g t := by
  have hm := root hx hF
  have hz := model_params x
  have hc : 0<(model x).params.c := by
    rw [hz]
    exact pos_val hx cE (by decide +kernel)
  obtain ⟨hG0,hH0,hJ0,hN0⟩ := (model x).root_zeros_zero hm hc
  obtain ⟨hGd,hHd⟩ := (model x).root_zeros_d hm
  change (model x).params.G (model x).params.d=0 at hGd
  change (model x).params.H (model x).params.d=0 at hHd
  rw [hz] at hG0 hH0 hJ0 hN0 hGd hHd
  intro t ht htd
  have htd' : t≠(zOf x).d := htd
  have h := strict_residual_of_equalities hx hG0 hGd hH0 hHd hJ0 hN0 t ht htd'
  rw [← hz,(model x).exp_residual] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

end BoxData
end GaussianFamily

end

/-! ## Fourth-order approximations and divided differences -/

section

open Filter Asymptotics
open scoped Topology BigOperators Matrix

namespace GaussianFamily
abbrev Jet := Fin 5 → ℝ

noncomputable def poly (a : Jet) (t : ℝ) : ℝ :=
  a 0+a 1*t+a 2*t^2+a 3*t^3+a 4*t^4

def Approximates (f : ℝ→ℝ) (a : Jet) : Prop :=
  (fun t => f t-poly a t) =o[𝓝 0] (fun t => t^4)

namespace Approximates
theorem congr {f g : ℝ→ℝ} {a b : Jet} (h : Approximates f a)
    (hf : ∀ t,f t=g t) (ha : a=b) : Approximates g b := by
  subst b
  unfold Approximates at *
  convert h using 1
  funext t
  rw [hf]

theorem add {f g : ℝ→ℝ} {a b : Jet} (hf : Approximates f a) (hg : Approximates g b) :
    Approximates (fun t=>f t+g t) (a+b) := by
  unfold Approximates at *
  convert hf.add hg using 1
  funext t
  simp [poly]
  ring

theorem sub {f g : ℝ→ℝ} {a b : Jet} (hf : Approximates f a) (hg : Approximates g b) :
    Approximates (fun t=>f t-g t) (a-b) := by
  unfold Approximates at *
  convert hf.sub hg using 1
  funext t
  simp [poly]
  ring

theorem const_mul (c : ℝ) {f : ℝ→ℝ} {a : Jet} (h : Approximates f a) :
    Approximates (fun t=>c*f t) (fun i=>c*a i) := by
  unfold Approximates at *
  convert h.const_mul_left c using 1
  funext t
  simp [poly]
  ring

theorem const (c : ℝ) : Approximates (fun _=>c) (![c,0,0,0,0]) := by
  unfold Approximates
  simp [poly]

theorem sum {ι : Type*} [Fintype ι] {f : ι→ℝ→ℝ} {a : ι→Jet}
    (h : ∀ i, Approximates (f i) (a i)) :
    Approximates (fun t=>∑ i, f i t) (fun k=>∑ i,a i k) := by
  unfold Approximates at *
  have hsum : (fun t=>∑ i, (f i t-poly (a i) t)) =o[𝓝 0] (fun t=>t^4) :=
    by
      convert (IsLittleO.sum (s:=Finset.univ) fun i _ => h i) using 1
      funext t
      simp
  convert hsum using 1
  funext t
  simp only [Finset.sum_sub_distrib,poly,Finset.sum_add_distrib,Finset.sum_mul]

end Approximates

private theorem quad_pow_bigO (b c : ℝ) :
    (fun t:ℝ=>(b*t+c*t^2)^4) =O[𝓝 0] (fun t=>t^4) := by
  have hc : Continuous (fun t:ℝ=>(b+c*t)^4) := by fun_prop
  have ho := (hc.continuousAt (x:=0)).isBigO_one ℝ
  have he := (isBigO_refl (fun t:ℝ=>t^4) (𝓝 0)).mul ho
  convert he using 1
  · funext t; ring
  · simp

private theorem high_order {f : ℝ→ℝ} (hf : Continuous f) :
    (fun t=>t^5*f t) =o[𝓝 0] (fun t=>t^4) := by
  have ho := (hf.continuousAt (x:=0)).isBigO_one ℝ
  have h : (fun t:ℝ=>t^5) =o[𝓝 0] (fun t=>t^4) := isLittleO_pow_pow (by decide)
  simpa using h.mul_isBigO ho

theorem exp_quad (b c : ℝ) :
    Approximates (fun t=>Real.exp (b*t+c*t^2))
      ![1,b,c+b^2/2,b*c+b^3/6,c^2/2+b^2*c/2+b^4/24] := by
  let w (t : ℝ) := b*t+c*t^2
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    have hc : Continuous w := by unfold w; fun_prop
    have h0 : Tendsto w (𝓝 0) (𝓝 (w 0)) := hc.continuousAt
    simpa [w] using h0
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 4).comp_tendsto hw
  have h' := h.trans_isBigO (quad_pow_bigO b c)
  let tail (t : ℝ) := b*c^2/2+b^3*c/6+(c^3/6+b^2*c^2/4)*t+b*c^3/6*t^2+c^4/24*t^3
  have ht := high_order (f:=tail) (by unfold tail; fun_prop)
  unfold Approximates
  convert h'.add ht using 1
  funext t
  simp [poly,w,tail,Finset.sum_range_succ]
  ring

noncomputable def compQuad (a : Jet) (b c : ℝ) : Jet :=
  ![a 0, b*a 1,c*a 1+b^2*a 2,2*b*c*a 2+b^3*a 3,
    c^2*a 2+3*b^2*c*a 3+b^4*a 4]

theorem Approximates.comp_quad {f : ℝ→ℝ} {a : Jet} (h : Approximates f a) (b c : ℝ) :
    Approximates (fun t=>f (b*t+c*t^2)) (compQuad a b c) := by
  let w (t : ℝ) := b*t+c*t^2
  have hw : Tendsto w (𝓝 0) (𝓝 0) := by
    have hc : Continuous w := by unfold w; fun_prop
    have h0 : Tendsto w (𝓝 0) (𝓝 (w 0)) := hc.continuousAt
    simpa [w] using h0
  have h' := (h.comp_tendsto hw).trans_isBigO (quad_pow_bigO b c)
  let tail (t : ℝ) := 3*b*c^2*a 3+4*b^3*c*a 4+
    (c^3*a 3+6*b^2*c^2*a 4)*t+4*b*c^3*a 4*t^2+c^4*a 4*t^3
  have ht := high_order (f:=tail) (by unfold tail; fun_prop)
  unfold Approximates
  convert h'.add ht using 1
  funext t
  simp [poly,w,tail,compQuad]
  ring

theorem Approximates.leading {f : ℝ→ℝ} {a : Jet} (h : Approximates f a) (k : Fin 5)
    (hz : ∀ j : Fin 5, j<k → a j=0) :
    Tendsto (fun t=>f t/t^k.val) (𝓝[≠] (0:ℝ)) (𝓝 (a k)) := by
  have hb : (fun t:ℝ=>t^4) =O[𝓝 0] (fun t=>t^k.val) := by
    rcases eq_or_lt_of_le (show k.val≤4 by omega) with he|hl
    · rw [he]
    · exact (isLittleO_pow_pow hl).isBigO
  have hsmall := (h.trans_isBigO hb).tendsto_div_nhds_zero.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  have hpoly : ∃ q : ℝ→ℝ, Continuous q ∧ q 0=a k ∧
      ∀ t≠0, poly a t/t^k.val=q t := by
    fin_cases k
    · refine ⟨fun t=>a 0+a 1*t+a 2*t^2+a 3*t^3+a 4*t^4,by fun_prop,by simp,?_⟩
      intro t ht
      norm_num [poly]
    · have h0 := hz 0 (by decide)
      refine ⟨fun t=>a 1+a 2*t+a 3*t^2+a 4*t^3,by fun_prop,by simp,?_⟩
      intro t ht
      norm_num [poly,h0]
      field_simp [ht]
    · have h0 := hz 0 (by decide)
      have h1 := hz 1 (by decide)
      refine ⟨fun t=>a 2+a 3*t+a 4*t^2,by fun_prop,by simp,?_⟩
      intro t ht
      norm_num [poly,h0,h1]
      field_simp [ht]
      ring
    · have h0 := hz 0 (by decide)
      have h1 := hz 1 (by decide)
      have h2 := hz 2 (by decide)
      refine ⟨fun t=>a 3+a 4*t,by fun_prop,by simp,?_⟩
      intro t ht
      norm_num [poly,h0,h1,h2]
      field_simp [ht]
      ring
    · have h0 := hz 0 (by decide)
      have h1 := hz 1 (by decide)
      have h2 := hz 2 (by decide)
      have h3 := hz 3 (by decide)
      refine ⟨fun t=>a 4,by fun_prop,by simp,?_⟩
      intro t ht
      norm_num [poly,h0,h1,h2,h3]
      field_simp [ht]
  obtain ⟨q,hq,hq0,hqeq⟩ := hpoly
  have hq' : Tendsto q (𝓝[≠] (0:ℝ)) (𝓝 (a k)) := by
    rw [← hq0]
    exact hq.continuousAt.continuousWithinAt
  have heq : (fun t=>f t/t^k.val) =ᶠ[𝓝[≠] (0:ℝ)]
      (fun t=>(f t-poly a t)/t^k.val+q t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t≠0 := ht
    rw [← hqeq t ht']
    ring
  rw [Filter.tendsto_congr' heq]
  simpa using hsmall.add hq'

end GaussianFamily

end

/-! ## Limiting interaction matrices on the six-trait union -/

section

open Filter Asymptotics
open scoped BigOperators Matrix Topology

namespace GaussianFamily
namespace Model

noncomputable def aJet (m : Model) (t : ℝ) : Jet :=
  ![m.A t,m.A1 t,m.A2 t/2,m.A3 t/6,m.A4 t/24]
noncomputable def kJet (m : Model) (t : ℝ) : Jet :=
  ![m.K t,m.K1 t,m.K2 t/2,m.K3 t/6,m.K4 t/24]
noncomputable def gJet (m : Model) (t : ℝ) : Jet :=
  ![m.gD t 0,m.gD t 1,m.gD t 2/2,m.gD t 3/6,m.gD t 4/24]

theorem a_approx (m : Model) (s : ℝ) :
    Approximates (fun t=>m.A (s+t)) (m.aJet s) := by
  have h := (Approximates.const (1-Real.exp (-(m.b^2)/2))).add
    ((exp_quad (-(s+m.b)) (-1/2)).const_mul (m.Gaus s))
  apply h.congr
  · intro t
    unfold A Gaus
    rw [← Real.exp_add]
    have he : -((s+m.b)^2)/2+(-(s+m.b)*t+(-1/2)*t^2)=-((s+t+m.b)^2)/2 := by ring
    rw [he]
    ring
  · funext i
    fin_cases i <;> norm_num [aJet,A,A1,A2,A3,A4,Gaus] <;> ring

theorem k_approx (m : Model) (s : ℝ) :
    Approximates (fun t=>m.K (s+t)) (m.kJet s) := by
  have h := (exp_quad (m.r-m.q*s) (-m.q/2)).const_mul (m.K s)
  apply h.congr
  · intro t
    unfold K
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  · funext i
    fin_cases i <;> norm_num [kJet,K1,K2,K3,K4] <;> ring

theorem g_approx (m : Model) (s : ℝ) :
    Approximates (fun t=>m.g (s+t)) (m.gJet s) := by
  have h := ((m.a_approx s).const_mul m.p).add ((m.a_approx (s-m.d)).const_mul (1-m.p))
  apply (h.sub (m.k_approx s)).congr
  · intro t
    unfold g
    rw [show s-m.d+t=s+t-m.d by ring]
  · funext i
    fin_cases i <;> norm_num [aJet,kJet,gJet,gD,AD,KD] <;> ring

end Model

/-- The original reference peak of each of the six traits in the union. -/
def cluster6 : Fin 6→Fin 2 := ![0,0,0,1,1,1]
def degree6 : Fin 6→Fin 3 := ![0,1,2,0,1,2]
def base6 (d : ℝ) : Fin 6→ℝ := ![0,0,0,d,d,d]
def slope6 : Fin 6→ℝ := ![-1,0,1,-1,1,0]
def shift6 : Fin 6→ℝ := ![0,0,0,-100,-100,0]
def traits6 (d e : ℝ) : Fin 6→ℝ := fun i=>base6 d i+slope6 i*e+shift6 i*e^2

noncomputable def M6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0,1,0,0,0,0;
    -1/2,0,1/2,0,0,0;
    1,-2,1,0,0,0;
    0,0,0,1/2,1/2,0;
    0,0,0,-1/2,1/2,0;
    0,0,0,1,1,-2]

noncomputable def P6 (e : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j=>M6 i j/e^(degree6 i).val

noncomputable def matrix6 (m : Model) (e : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j=>m.A (traits6 m.d e i-traits6 m.d e j)

noncomputable def jet6 (m : Model) (i j : Fin 6) : Jet :=
  compQuad (m.aJet (base6 m.d i-base6 m.d j)) (slope6 i-slope6 j) (shift6 i-shift6 j)

theorem matrix6_approx (m : Model) (i j : Fin 6) :
    Approximates (fun e=>matrix6 m e i j) (jet6 m i j) := by
  apply ((m.a_approx (base6 m.d i-base6 m.d j)).comp_quad (slope6 i-slope6 j) (shift6 i-shift6 j)).congr
  · intro e
    unfold matrix6 traits6
    congr 1
    ring
  · rfl

noncomputable def weighedJet6 (m : Model) (i j : Fin 6) : Jet :=
  fun k=>∑ u : Fin 6,∑ v : Fin 6,M6 i u*M6 j v*jet6 m u v k

set_option maxHeartbeats 3000000 in
theorem weighed6_approx (m : Model) (i j : Fin 6) :
    Approximates (fun e=>(M6*matrix6 m e*M6ᵀ) i j) (weighedJet6 m i j) := by
  have h := Approximates.sum (fun u : Fin 6 => Approximates.sum (fun v : Fin 6 =>
    (matrix6_approx m u v).const_mul (M6 i u*M6 j v)))
  apply h.congr
  · intro e
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun v _=>by ring
  · rfl

noncomputable def degreeSum (i j : Fin 6) : Fin 5 :=
  ⟨(degree6 i).val+(degree6 j).val, by omega⟩

noncomputable def C6raw (m : Model) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j=>weighedJet6 m i j (degreeSum i j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem weighed6_low (m : Model) (i j : Fin 6) (k : Fin 5)
    (hk : k<degreeSum i j) : weighedJet6 m i j k=0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [degreeSum,degree6] at hk <;>
    norm_num [weighedJet6,Fin.sum_univ_six,M6,jet6,compQuad,base6,slope6,shift6,Model.aJet] <;> ring

theorem matrix6_limit_entry (m : Model) (i j : Fin 6) :
    Tendsto (fun e=>(P6 e*matrix6 m e*(P6 e)ᵀ) i j)
      (𝓝[≠] (0:ℝ)) (𝓝 (C6raw m i j)) := by
  have h := (weighed6_approx m i j).leading (degreeSum i j) (weighed6_low m i j)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have hne : e≠0 := he
  simp only [P6,Matrix.mul_apply,Matrix.transpose_apply,degreeSum,Finset.sum_mul]
  rw [pow_add]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  field_simp

end GaussianFamily

end

/-! ## Confluent interaction matrix and change of coordinates -/

section

open scoped Matrix BigOperators
namespace GaussianFamily
noncomputable def confluent6 (m : Model) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j=>(-1:ℝ)^(degree6 j).val*m.AD (base6 m.d i-base6 m.d j) (degreeSum i j).val

noncomputable def raw6 (m : Model) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j=>confluent6 m i j+
    (if i=5 then -200*confluent6 m 4 j else 0)+
    (if j=5 then -200*confluent6 m i 4 else 0)+
    (if i=5 ∧ j=5 then 40000*confluent6 m 4 4 else 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem C6raw_eq (m : Model) : C6raw m=raw6 m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [C6raw,raw6,confluent6,weighedJet6,degreeSum,degree6,Fin.sum_univ_six,
      M6,jet6,compQuad,base6,slope6,shift6,Model.aJet,Model.AD] <;> ring

end GaussianFamily

end

/-! ## Limiting forcing vector for the five-species equilibrium -/

section

open Filter Asymptotics
open scoped Topology BigOperators Matrix

namespace GaussianFamily


def degree5 : Fin 5→Fin 3 := ![0,1,2,0,1]
def base5 (d : ℝ) : Fin 5→ℝ := ![0,0,0,d,d]
def slope5 : Fin 5→ℝ := ![-1,0,1,-1,1]
def shift5 : Fin 5→ℝ := ![0,0,0,-100,-100]
def traits5 (d e : ℝ) : Fin 5→ℝ := fun i=>base5 d i+slope5 i*e+shift5 i*e^2

noncomputable def M5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0,1,0,0,0;
    -1/2,0,1/2,0,0;
    1,-2,1,0,0;
    0,0,0,1/2,1/2;
    0,0,0,-1/2,1/2]

noncomputable def P5 (e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>M5 i j/e^(degree5 i).val

noncomputable def matrix5 (m : Model) (e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>m.A (traits5 m.d e i-traits5 m.d e j)

noncomputable def Kvec (m : Model) (e : ℝ) : Fin 5→ℝ := fun i=>m.K (traits5 m.d e i)

noncomputable def y0 (m : Model) : Fin 5→ℝ := ![0,m.p,0,(1-m.p)/2,(1-m.p)/2]

noncomputable def rvec (m : Model) (e : ℝ) : Fin 5→ℝ := Kvec m e-matrix5 m e *ᵥ y0 m

theorem rvec_eq (m : Model) (e : ℝ) (i : Fin 5) :
    rvec m e i= -m.g (traits5 m.d e i)-(1-m.p)/2*
      (m.A (traits5 m.d e i-m.d+e+100*e^2)+
       m.A (traits5 m.d e i-m.d-e+100*e^2)-2*m.A (traits5 m.d e i-m.d)) := by
  unfold rvec Kvec matrix5 y0 Model.g
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_five]
  have h0 : traits5 m.d e 0= -e := by norm_num [traits5,base5,slope5,shift5]
  have h1 : traits5 m.d e 1=0 := by norm_num [traits5,base5,slope5,shift5]
  have h2 : traits5 m.d e 2=e := by norm_num [traits5,base5,slope5,shift5]
  have h3 : traits5 m.d e 3=m.d-e-100*e^2 := by norm_num [traits5,base5,slope5,shift5]; ring
  have h4 : traits5 m.d e 4=m.d+e-100*e^2 := by norm_num [traits5,base5,slope5,shift5]; ring
  norm_num [h0,h1,h2,h3,h4]
  rw [show traits5 m.d e i-(m.d-e-100*e^2)=traits5 m.d e i-m.d+e+100*e^2 by ring,
    show traits5 m.d e i-(m.d+e-100*e^2)=traits5 m.d e i-m.d-e+100*e^2 by ring]
  ring

noncomputable def residJet (m : Model) (i : Fin 5) : Jet :=
  fun k=> -(compQuad (m.gJet (base5 m.d i)) (slope5 i) (shift5 i) k)-
    (1-m.p)/2*(compQuad (m.aJet (base5 m.d i-m.d)) (slope5 i+1) (shift5 i+100) k+
    compQuad (m.aJet (base5 m.d i-m.d)) (slope5 i-1) (shift5 i+100) k-
    2*compQuad (m.aJet (base5 m.d i-m.d)) (slope5 i) (shift5 i) k)

set_option maxHeartbeats 3000000 in
theorem rvec_approx (m : Model) (i : Fin 5) :
    Approximates (fun e=>rvec m e i) (residJet m i) := by
  have hg := ((m.g_approx (base5 m.d i)).comp_quad (slope5 i) (shift5 i)).const_mul (-1)
  have a := (m.a_approx (base5 m.d i-m.d)).comp_quad (slope5 i+1) (shift5 i+100)
  have b := (m.a_approx (base5 m.d i-m.d)).comp_quad (slope5 i-1) (shift5 i+100)
  have c := ((m.a_approx (base5 m.d i-m.d)).comp_quad (slope5 i) (shift5 i)).const_mul 2
  apply (hg.sub (((a.add b).sub c).const_mul ((1-m.p)/2))).congr
  · intro e
    rw [rvec_eq]
    have h0 : base5 m.d i+(slope5 i*e+shift5 i*e^2)=traits5 m.d e i := by unfold traits5; ring
    have h1 : base5 m.d i-m.d+((slope5 i+1)*e+(shift5 i+100)*e^2)=
        traits5 m.d e i-m.d+e+100*e^2 := by unfold traits5; ring
    have h2 : base5 m.d i-m.d+((slope5 i-1)*e+(shift5 i+100)*e^2)=
        traits5 m.d e i-m.d-e+100*e^2 := by unfold traits5; ring
    have h3 : base5 m.d i-m.d+(slope5 i*e+shift5 i*e^2)=traits5 m.d e i-m.d := by unfold traits5; ring
    rw [h0,h1,h2,h3]
    ring
  · funext k
    simp [residJet]

noncomputable def wjet5 (m : Model) (i : Fin 5) : Jet :=
  fun k=>∑ j,M5 i j*residJet m j k

theorem wvec_approx (m : Model) (i : Fin 5) :
    Approximates (fun e=>(M5 *ᵥ rvec m e) i) (wjet5 m i) := by
  have h := Approximates.sum (fun j : Fin 5=>(rvec_approx m j).const_mul (M5 i j))
  exact h

noncomputable def rdegree (i : Fin 5) : Fin 5 := ⟨(degree5 i).val+2,by omega⟩

theorem gJet_zero (m : Model) (hm : m.Root) :
    m.gJet 0 0=0 ∧ m.gJet 0 1=0 ∧ m.gJet 0 2=0 ∧ m.gJet 0 3=0 := by
  have h := m.gD_zero hm
  simpa [Model.gJet] using And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))

theorem gJet_d (m : Model) (hm : m.Root) :
    m.gJet m.d 0=0 ∧ m.gJet m.d 1=0 := by
  simpa [Model.gJet] using m.gD_at_d hm

set_option maxHeartbeats 0 in
theorem wjet5_low (m : Model) (hm : m.Root) (i : Fin 5) (k : Fin 5) (hk : k<rdegree i) :
    wjet5 m i k=0 := by
  obtain ⟨h00,h01,h02,h03⟩ := gJet_zero m hm
  obtain ⟨hd0,hd1⟩ := gJet_d m hm
  fin_cases i <;> fin_cases k <;>
    norm_num [rdegree,degree5] at hk <;>
    norm_num [wjet5,Fin.sum_univ_five,M5,residJet,compQuad,base5,slope5,shift5,h00,h01,h02,h03,hd0,hd1] <;> ring <;> simp

noncomputable def Hlim (m : Model) : Fin 5→ℝ :=
  let J (t : ℝ) := (1-m.p)*(100*m.A1 (t-m.d)+m.A2 (t-m.d)/2)
  let J1 (t : ℝ) := (1-m.p)*(100*m.A2 (t-m.d)+m.A3 (t-m.d)/2)
  let J2 (t : ℝ) := (1-m.p)*(100*m.A3 (t-m.d)+m.A4 (t-m.d)/2)
  ![-J 0,-J1 0,-(J2 0+m.gD 0 4/12),
    -(J m.d+m.gD m.d 2/2),-(J1 m.d-100*m.gD m.d 2+m.gD m.d 3/6)]

set_option maxHeartbeats 0 in
theorem Hlim_eq (m : Model) (hm : m.Root) (i : Fin 5) :
    wjet5 m i (rdegree i)=Hlim m i := by
  obtain ⟨h00,h01,h02,h03⟩ := gJet_zero m hm
  obtain ⟨hd0,hd1⟩ := gJet_d m hm
  fin_cases i <;>
    norm_num [wjet5,rdegree,degree5,Fin.sum_univ_five,M5,residJet,compQuad,base5,slope5,shift5,h00,h01,h02,h03,hd0,hd1] <;>
    norm_num [Hlim,Model.gJet,Model.aJet] <;> ring

theorem rlimit_entry (m : Model) (hm : m.Root) (i : Fin 5) :
    Tendsto (fun e=>(P5 e *ᵥ rvec m e) i/e^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (Hlim m i)) := by
  rw [← Hlim_eq m hm]
  have h := (wvec_approx m i).leading (rdegree i) (wjet5_low m hm i)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have hne : e≠0 := he
  simp only [P5,Matrix.mulVec,dotProduct,rdegree,Finset.sum_div,pow_add]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

end GaussianFamily

end

/-! ## Quadratic positivity and ecological spectral stability -/

section

open Filter
open scoped BigOperators Matrix Topology

namespace GaussianFamily
def QPos {n : Type*} [Fintype n] (A : Matrix n n ℝ) : Prop :=
  ∀ v : n→ℝ, v≠0 → 0<v ⬝ᵥ (A *ᵥ v)

theorem QPos.nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ} (h : QPos A)
    (v : n→ℝ) : 0≤v ⬝ᵥ (A *ᵥ v) := by
  by_cases hv : v=0
  · simp [hv]
  · exact (h v hv).le

theorem QPos.det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (h : QPos A) : A.det≠0 := by
  intro hd
  obtain ⟨v,hv,hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  simpa [hAv] using h v hv

theorem QPos.of_near_id {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {c : ℝ} (hc : 0≤c) (hn : c*Fintype.card n<1)
    (h : ∀ i j, |A i j-(1:Matrix n n ℝ) i j|≤c) : QPos A := by
  intro v hv
  let E := A-1
  have he (i j : n) : |E i j|≤c := h i j
  have hterm (i j : n) : -(c*(v i^2+v j^2)/2)≤v i*E i j*v j := by
    have habs : |v i*E i j*v j|≤c * |v i| * |v j| := by
      rw [abs_mul,abs_mul]
      calc
        _ ≤ |v i| * c * |v j| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (he i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    have hsq : |v i| * |v j|≤(v i^2+v j^2)/2 := by
      nlinarith only [sq_nonneg (|v i| - |v j|),sq_abs (v i),sq_abs (v j)]
    calc
      _ ≤ -(c * (|v i| * |v j|)) := by
        have hb := mul_le_mul_of_nonneg_left hsq hc
        linarith only [hb]
      _ ≤ -|v i*E i j*v j| := by linarith only [habs]
      _ ≤ _ := neg_abs_le _
  have herr : -(c*Fintype.card n*∑ i,v i^2)≤v ⬝ᵥ (E *ᵥ v) := by
    have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hterm i j)
    have hl : (∑ i : n,∑ j : n,-(c*(v i^2+v j^2)/2))=-(c*Fintype.card n*∑ i,v i^2) := by
      simp only [mul_add,add_div,neg_add_rev,Finset.sum_add_distrib,Finset.sum_neg_distrib,
        ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp only [← Finset.sum_div,← Finset.mul_sum]
      ring
    have hr : (∑ i : n,∑ j : n,v i*E i j*v j)=v ⬝ᵥ (E *ᵥ v) := by
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [hl,hr] at hs
  have hsum : 0<∑ i,v i^2 := by
    obtain ⟨i,hi⟩ : ∃ i,v i≠0 := by
      by_contra! hh
      exact hv (funext hh)
    exact Finset.sum_pos' (fun i _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hq : v ⬝ᵥ (A *ᵥ v)=(∑ i,v i^2)+v ⬝ᵥ (E *ᵥ v) := by
    rw [show A=1+E by simp [E],Matrix.add_mulVec,Matrix.one_mulVec,dotProduct_add]
    simp [dotProduct,pow_two]
  rw [hq]
  nlinarith only [herr,mul_pos (sub_pos.mpr hn) hsum]

theorem quadratic_congr {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℝ) (R : Matrix m n ℝ) (v : m→ℝ) :
    v ⬝ᵥ ((R*A*Rᵀ) *ᵥ v)=(Rᵀ *ᵥ v) ⬝ᵥ (A *ᵥ (Rᵀ *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]

theorem QPos.congr {m n : Type*} [Fintype m] [Fintype n] {A : Matrix n n ℝ}
    {R : Matrix m n ℝ} (h : QPos A) (hR : Function.Injective (Rᵀ *ᵥ ·)) :
    QPos (R*A*Rᵀ) := by
  intro v hv
  rw [quadratic_congr]
  apply h
  intro hv'
  apply hv
  apply hR
  simpa using hv'

theorem QPos.of_congr {n : Type*} [Fintype n] [DecidableEq n] {A R : Matrix n n ℝ}
    (h : QPos (R*A*Rᵀ)) (hR : R.det≠0) : QPos A := by
  intro v hv
  have hRt : (Rᵀ).det≠0 := by simpa using hR
  let w := (Rᵀ)⁻¹ *ᵥ v
  have hw : Rᵀ *ᵥ w=v := by
    rw [show w=(Rᵀ)⁻¹ *ᵥ v by rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRt),Matrix.one_mulVec]
  have hwne : w≠0 := by
    intro h0
    simp [h0] at hw
    exact hv hw.symm
  simpa [quadratic_congr,hw] using h w hwne

/-- A positive real quadratic form of the competition matrix ensures strict
spectral stability after any positive diagonal row scaling and negation. -/
theorem negative_spectrum {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : QPos A) (d : n→ℝ) (hd : ∀ i,0<d i)
    {z : ℂ} (hz : (Matrix.charpoly (fun i j => ((-(d i)*A i j:ℝ):ℂ) : Matrix n n ℂ)).eval z=0) :
    z.re<0 := by
  let J : Matrix n n ℂ := fun i j => ((-(d i)*A i j:ℝ):ℂ)
  change J.charpoly.eval z=0 at hz
  rw [Matrix.eval_charpoly] at hz
  obtain ⟨v,hv,hvEq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have he : J *ᵥ v= z • v := by
    rw [Matrix.sub_mulVec] at hvEq
    have h := sub_eq_zero.mp hvEq
    funext i
    simpa [Matrix.scalar_apply,Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun h.symm i
  let x : n→ℝ := fun i=>(v i).re
  let y : n→ℝ := fun i=>(v i).im
  have hre (i : n) : -d i*(A*ᵥ x) i=z.re*x i-z.im*y i := by
    have h := congrArg Complex.re (congrFun he i)
    simp [J,Matrix.mulVec,dotProduct, x,y,Complex.mul_re,Finset.mul_sum,Pi.smul_apply,smul_eq_mul] at h ⊢
    simpa [mul_assoc] using h
  have him (i : n) : -d i*(A*ᵥ y) i=z.re*y i+z.im*x i := by
    have h := congrArg Complex.im (congrFun he i)
    simp [J,Matrix.mulVec,dotProduct,x,y,Complex.mul_im,Finset.mul_sum,Pi.smul_apply,smul_eq_mul] at h ⊢
    simpa [mul_assoc,add_comm] using h
  have hpos : 0<x ⬝ᵥ (A*ᵥ x)+y ⬝ᵥ (A*ᵥ y) := by
    by_cases hx : x=0
    · have hy : y≠0 := by
        intro hy
        apply hv
        funext i
        apply Complex.ext
        · simpa [x] using congrFun hx i
        · simpa [y] using congrFun hy i
      exact add_pos_of_nonneg_of_pos (hA.nonneg x) (hA y hy)
    · exact add_pos_of_pos_of_nonneg (hA x hx) (hA.nonneg y)
  by_contra! hz'
  have hi (i : n) : x i*(A*ᵥ x) i+y i*(A*ᵥ y) i≤0 := by
    have hk : -d i*(x i*(A*ᵥ x) i+y i*(A*ᵥ y) i)=z.re*(x i^2+y i^2) := by
      linear_combination (x i)*hre i+(y i)*him i
    have hnon := mul_nonneg hz' (add_nonneg (sq_nonneg (x i)) (sq_nonneg (y i)))
    by_contra! hp
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (hd i)) hp
    linarith only [hk,hnon,hneg]
  have hsum := Finset.sum_nonpos fun i (_ : i∈Finset.univ) => hi i
  rw [Finset.sum_add_distrib] at hsum
  change x ⬝ᵥ (A*ᵥ x)+y ⬝ᵥ (A*ᵥ y)≤0 at hsum
  exact (not_lt_of_ge hsum) hpos

theorem matrix_limit {α m n : Type*} [Fintype m] [Fintype n]
    {l : Filter α} {A : α→Matrix m n ℝ} {B : Matrix m n ℝ}
    (h : ∀ i j,Tendsto (fun t=>A t i j) l (𝓝 (B i j))) : Tendsto A l (𝓝 B) := by
  change Tendsto (fun t i j=>A t i j) l (𝓝 (fun i j=>B i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

theorem inv_limit {α n : Type*} [Fintype n] [DecidableEq n] {l : Filter α}
    {A : α→Matrix n n ℝ} {B : Matrix n n ℝ} (h : Tendsto A l (𝓝 B))
    (hB : B.det≠0) : Tendsto (fun t=>(A t)⁻¹) l (𝓝 B⁻¹) := by
  have hi : ContinuousAt (Ring.inverse : ℝ→ℝ) B.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB
  have hh := continuousAt_matrix_inv B hi
  exact hh.tendsto.comp h

end GaussianFamily

end

/-! ## Certified matrix estimates and positive definiteness -/

section

open Filter
open scoped Matrix BigOperators Topology

namespace GaussianFamily

noncomputable def symm {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1/2:ℝ) • (A+Aᵀ)

theorem symm_apply {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    symm A i j=(A i j+A j i)/2 := by simp [symm,div_eq_mul_inv,mul_comm]

theorem quadratic_symm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (v : n→ℝ) :
    v ⬝ᵥ (symm A *ᵥ v)=v ⬝ᵥ (A *ᵥ v) := by
  rw [symm,Matrix.smul_mulVec,Matrix.add_mulVec,dotProduct_smul,dotProduct_add,
    Matrix.dotProduct_transpose_mulVec]
  simp
  ring

theorem QPos.symm_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    QPos (symm A) ↔ QPos A := by
  simp only [QPos,quadratic_symm]

theorem symm_congr {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℝ) (R : Matrix m n ℝ) :
    symm (R*A*Rᵀ)=R*symm A*Rᵀ := by
  simp [symm,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]

theorem QPos.of_congr_auto {n : Type*} [Fintype n] [DecidableEq n] {A R : Matrix n n ℝ}
    (h : QPos (R*A*Rᵀ)) : QPos A := by
  have hr : R.det≠0 := by
    intro he
    have hd := h.det_ne_zero
    simp [Matrix.det_mul,he] at hd
  exact h.of_congr hr

theorem QPos.submatrix {m n : Type*} [Fintype m] [Fintype n] {A : Matrix n n ℝ}
    (h : QPos A) {f : m→n} (hf : Function.Injective f) : QPos (A.submatrix f f) := by
  have hs : (symm A).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp [symm_apply,add_comm]
    · intro x hx
      simpa [quadratic_symm] using h x hx
  have hsub := hs.submatrix hf
  apply QPos.symm_iff.mp
  intro v hv
  have he : symm (A.submatrix f f)=(symm A).submatrix f f := by
    ext i j
    simp [symm_apply,Matrix.submatrix_apply]
  rw [he]
  simpa using hsub.dotProduct_mulVec_pos hv

theorem matrix_entry_mul_bound {m n k : Type*} [Fintype n]
    {A : Matrix m n ℝ} {B : Matrix n k ℝ} {a b : ℝ}
    (ha : ∀ i j,|A i j|≤a) (hb : ∀ i j,|B i j|≤b) (ha0 : 0≤a)
    (i : m) (j : k) : |(A*B) i j|≤Fintype.card n*(a*b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l,|A i l*B l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : n,a*b := Finset.sum_le_sum fun l _=>by
      rw [abs_mul]
      exact mul_le_mul (ha i l) (hb l j) (abs_nonneg _) ha0
    _ = _ := by simp

theorem vec_entry_mul_bound {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {v : n→ℝ} {a b : ℝ}
    (ha : ∀ i j,|A i j|≤a) (hb : ∀ i,|v i|≤b) (ha0 : 0≤a)
    (i : m) : |(A*ᵥ v) i|≤Fintype.card n*(a*b) := by
  rw [Matrix.mulVec,dotProduct]
  calc
    _ ≤ ∑ j,|A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : n,a*b := Finset.sum_le_sum fun j _=>by
      rw [abs_mul]
      exact mul_le_mul (ha i j) (hb j) (abs_nonneg _) ha0
    _ = _ := by simp

theorem symm_error {n : Type*} {A B : Matrix n n ℝ} {δ : ℝ}
    (h : ∀ i j,|A i j-B i j|≤δ) (i j : n) :
    |symm A i j-symm B i j|≤δ := by
  rw [symm_apply,symm_apply,show (A i j+A j i)/2-(B i j+B j i)/2=
    ((A i j-B i j)+(A j i-B j i))/2 by ring,abs_div]
  norm_num
  linarith only [abs_add_le (A i j-B i j) (A j i-B j i),h i j,h j i]

theorem congr_error {n : Type*} [Fintype n] {A B R : Matrix n n ℝ}
    {δ r : ℝ} (hδ : 0≤δ) (hr0 : 0≤r) (hR : ∀ i j,|R i j|≤r)
    (h : ∀ i j,|A i j-B i j|≤δ) (i j : n) :
    |(R*A*Rᵀ) i j-(R*B*Rᵀ) i j|≤Fintype.card n*(Fintype.card n*(r*δ)*r) := by
  have h1 : ∀ i j,|(R*(A-B)) i j|≤Fintype.card n*(r*δ) :=
    fun i j=>matrix_entry_mul_bound hR h hr0 i j
  have h2 := matrix_entry_mul_bound (B:=Rᵀ) h1 (fun i j=>hR j i) (by positivity : 0≤Fintype.card n*(r*δ)) i j
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_apply] at h2
  exact h2

theorem QPos.eventually_of_near_id {α n : Type*} [Fintype n] [DecidableEq n]
    {l : Filter α} {A : α→Matrix n n ℝ} {B : Matrix n n ℝ}
    (hA : Tendsto A l (𝓝 B)) {c : ℝ} (hc : 0≤c) (hn : c*Fintype.card n<1)
    (hB : ∀ i j,|B i j-(1:Matrix n n ℝ) i j|<c) :
    ∀ᶠ t in l,QPos (A t) := by
  have he (i j : n) : ∀ᶠ t in l, |A t i j-(1:Matrix n n ℝ) i j|<c := by
    have hcont : Continuous (fun M : Matrix n n ℝ => |M i j-(1:Matrix n n ℝ) i j|) := by fun_prop
    exact (hcont.continuousAt.tendsto.comp hA).eventually_lt_const (hB i j)
  filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr (he i)] with t ht
  exact QPos.of_near_id hc hn (fun i j=>(ht i j).le)

theorem solution_bound {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {C D : Matrix n n ℝ} {h w v : n→ℝ}
    (hw : C*ᵥ w=h) {ε η B : ℝ} (he0 : 0≤ε)
    (he : ∀ i j,|(D*C) i j-(1:Matrix n n ℝ) i j|≤ε)
    (hh : ∀ i,|(D*ᵥ h) i-v i|≤η) (hv : ∀ i,|v i|≤B)
    {M : ℝ} (hm : (1-Fintype.card n*ε)*M>B+η)
    (hc : Fintype.card n*ε<1) :
    ∀ i,|w i-v i|≤η+Fintype.card n*(ε*M) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i=>|w i|) Finset.univ_nonempty
  have hk' (i : n) : |w i|≤|w k| := hk i (Finset.mem_univ _)
  let E := D*C-1
  have hE : E*ᵥ w=D*ᵥ h-w := by
    rw [show E=D*C-1 by rfl,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,hw,Matrix.one_mulVec]
  have herr (i : n) : |(D*ᵥ h) i-w i|≤Fintype.card n*(ε*|w k|) := by
    simpa [hE,Pi.sub_apply] using vec_entry_mul_bound (A:=E) he hk' he0 i
  have hbound : |w k|≤M := by
    have htri : |w k|≤|(D*ᵥ h) k-w k|+|(D*ᵥ h) k-v k|+|v k| := by
      calc
        _ = |(w k-(D*ᵥ h) k)+((D*ᵥ h) k-v k+v k)| := by congr 1; ring
        _ ≤ _ := by
          have h1 := abs_add_le (w k-(D*ᵥ h) k) ((D*ᵥ h) k-v k+v k)
          have h2 := abs_add_le ((D*ᵥ h) k-v k) (v k)
          rw [abs_sub_comm] at h1
          linarith only [h1,h2]
    have hb : (1-Fintype.card n*ε)*|w k|≤B+η := by linarith only [htri,herr k,hh k,hv k]
    exact le_of_lt (lt_of_mul_lt_mul_left (hb.trans_lt hm) (sub_nonneg.mpr hc.le))
  intro i
  have hr : |w i-v i|≤|(D*ᵥ h) i-w i|+|(D*ᵥ h) i-v i| := by
    rw [show w i-v i=(w i-(D*ᵥ h) i)+((D*ᵥ h) i-v i) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (w i)])
  have hM := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound he0) (Nat.cast_nonneg (Fintype.card n))
  linarith only [hr,herr i,hh i,hM]

end GaussianFamily

end

/-! ## Openness of positive quadratic forms and matrix limits -/

section

open Filter
open scoped BigOperators Matrix Topology

namespace GaussianFamily
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem mulVec_limit {α m n : Type*} [Fintype n] {l : Filter α}
    {A : α→Matrix m n ℝ} {B : Matrix m n ℝ} {v : α→n→ℝ} {w : n→ℝ}
    (hA : Tendsto A l (𝓝 B)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun t=>A t *ᵥ v t) l (𝓝 (B *ᵥ w)) := by
  have hcont : Continuous (fun p : Matrix m n ℝ × (n→ℝ) => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hprod : Tendsto (fun t=>(A t,v t)) l (𝓝 (B,w)) := hA.prodMk_nhds hv
  exact (hcont.tendsto (B,w)).comp hprod

theorem QPos.eventually {α n : Type*} [Fintype n]
    {l : Filter α} {A : α→Matrix n n ℝ} {B : Matrix n n ℝ}
    (hA : Tendsto A l (𝓝 B)) (hB : QPos B) : ∀ᶠ t in l,QPos (A t) := by
  let S := Metric.sphere (0:n→ℝ) 1
  have hc : IsCompact S := isCompact_sphere _ _
  have hf : Continuous (fun p : Matrix n n ℝ × (n→ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) := by
    unfold dotProduct Matrix.mulVec
    fun_prop
  have hloc : ∀ v∈S, ∀ᶠ p : Matrix n n ℝ × (n→ℝ) in 𝓝 (B,v),0<p.2 ⬝ᵥ (p.1 *ᵥ p.2) := by
    intro v hv
    have hvne : v≠0 := by
      intro h
      simp [S,h] at hv
    exact hf.continuousAt.tendsto.eventually_const_lt (hB v hvne)
  have hev := hc.eventually_forall_of_forall_eventually (x₀:=B)
    (P:=fun M v=>0<v ⬝ᵥ (M*ᵥ v)) hloc
  filter_upwards [hA.eventually hev] with t ht
  intro v hv
  let z := ‖v‖⁻¹ • v
  have hvn : 0<‖v‖ := norm_pos_iff.mpr hv
  have hz : z∈S := by
    change dist z 0=1
    rw [dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvn),inv_mul_cancel₀ hvn.ne']
  have h := ht z hz
  unfold z at h
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul] at h
  simp only [smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_pos.mpr hvn).le) (inv_pos.mpr hvn).le

end GaussianFamily

end

/-! ## Five-species matrix limit -/

section

open Filter
open scoped BigOperators Matrix Topology
namespace GaussianFamily
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
def embed5 (i : Fin 5) : Fin 6 := i.castSucc
theorem embed5_inj : Function.Injective embed5 := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun i : Fin 6=>i.val) h

noncomputable def C5 (m : Model) : Matrix (Fin 5) (Fin 5) ℝ :=
  (confluent6 m).submatrix embed5 embed5

noncomputable def correction : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,0,0,0;
    0,1,0,0,0,0;
    0,0,1,0,0,0;
    0,0,0,1,0,0;
    0,0,0,0,1,0;
    0,0,0,0,-200,1]

noncomputable def correctionInv : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,0,0,0,0;
    0,1,0,0,0,0;
    0,0,1,0,0,0;
    0,0,0,1,0,0;
    0,0,0,0,1,0;
    0,0,0,0,200,1]

theorem correction_inv : correctionInv*correction=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [correctionInv,correction,Matrix.mul_apply,Fin.sum_univ_six,Matrix.one_apply]

theorem raw6_congr (m : Model) : raw6 m=correction*confluent6 m*correctionᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [raw6,correction,Matrix.mul_apply,Matrix.transpose_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_six] <;> ring

theorem traits_prefix (d e : ℝ) (i : Fin 5) : traits5 d e i=traits6 d e (embed5 i) := by
  fin_cases i <;> rfl

theorem matrix_prefix (m : Model) (e : ℝ) : matrix5 m e=(matrix6 m e).submatrix embed5 embed5 := by
  ext i j
  simp only [matrix5,matrix6,Matrix.submatrix_apply,traits_prefix]

noncomputable def B5 (m : Model) (e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  P5 e*matrix5 m e*(P5 e)ᵀ

theorem B5_prefix (m : Model) (e : ℝ) (i j : Fin 5) :
    B5 m e i j=(P6 e*matrix6 m e*(P6 e)ᵀ) (embed5 i) (embed5 j) := by
  have hP (u v : Fin 5) : P6 e (embed5 u) (embed5 v)=P5 e u v := by
    fin_cases u <;> fin_cases v <;> rfl
  have hz (u : Fin 5) : P6 e (embed5 u) 5=0 := by
    fin_cases u <;> norm_num [P6,M6,embed5,degree6]
  have hA (u v : Fin 5) : matrix6 m e (embed5 u) (embed5 v)=matrix5 m e u v := by
    simp [matrix6,matrix5,← traits_prefix]
  have split (f : Fin 6→ℝ) : ∑ u,f u=(∑ u : Fin 5,f (embed5 u))+f 5 :=
    Fin.sum_univ_castSucc f
  simp only [B5,Matrix.mul_apply,Matrix.transpose_apply]
  simp_rw [split,hz,mul_zero,add_zero,zero_mul,hP,hA]
  simp


theorem B5_limit (m : Model) : Tendsto (B5 m) (𝓝[≠] (0:ℝ)) (𝓝 (C5 m)) := by
  apply matrix_limit
  intro i j
  have h := matrix6_limit_entry m (embed5 i) (embed5 j)
  rw [C6raw_eq] at h
  have hi : embed5 i≠5 := by intro h; have hh := congrArg Fin.val h; simp [embed5] at hh; omega
  have hj : embed5 j≠5 := by intro h; have hh := congrArg Fin.val h; simp [embed5] at hh; omega
  have hraw : raw6 m (embed5 i) (embed5 j)=C5 m i j := by simp [raw6,C5,hi,hj]
  rw [hraw] at h
  convert h using 1
  funext e
  exact B5_prefix m e i j

noncomputable def Hvec (m : Model) (e : ℝ) : Fin 5→ℝ :=
  fun i=>(P5 e *ᵥ rvec m e) i/e^2
theorem Hvec_limit (m : Model) (hm : m.Root) :
    Tendsto (Hvec m) (𝓝[≠] (0:ℝ)) (𝓝 (Hlim m)) :=
  tendsto_pi_nhds.mpr (rlimit_entry m hm)


noncomputable def wlim (m : Model) : Fin 5→ℝ := (C5 m)⁻¹ *ᵥ Hlim m

end GaussianFamily

end

/-! ## Equilibrium limit, positivity, and stability -/

section

open Filter
open scoped BigOperators Matrix Topology
namespace GaussianFamily
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000
noncomputable def wvec (m : Model) (e : ℝ) : Fin 5→ℝ := (B5 m e)⁻¹ *ᵥ Hvec m e

theorem wvec_limit (m : Model) (hm : m.Root) (hC : QPos (C5 m)) :
    Tendsto (wvec m) (𝓝[≠] (0:ℝ)) (𝓝 (wlim m)) := by
  have h1 := inv_limit (B5_limit m) hC.det_ne_zero
  have h2 := Hvec_limit m hm
  exact mulVec_limit h1 h2


noncomputable def scaledP5 (e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>M5 i j*e^(2-(degree5 i).val)

theorem scaledP_eq {e : ℝ} (he : e≠0) : scaledP5 e=e^2 • P5 e := by
  ext i j
  fin_cases i <;> norm_num [scaledP5,P5,degree5,Matrix.smul_apply,smul_eq_mul] <;> field_simp [he]

noncomputable def yvec (m : Model) (e : ℝ) : Fin 5→ℝ :=
  y0 m+(scaledP5 e)ᵀ *ᵥ wvec m e

noncomputable def ylim (m : Model) : Fin 5→ℝ :=
  ![wlim m 2,m.p-2*wlim m 2,wlim m 2,(1-m.p)/2,(1-m.p)/2]

theorem ylim_eq (m : Model) : y0 m+(scaledP5 0)ᵀ *ᵥ wlim m=ylim m := by
  funext i
  fin_cases i <;> norm_num [y0,scaledP5,M5,degree5,Matrix.transpose_apply,Matrix.mulVec,dotProduct,
    Fin.sum_univ_five,ylim,Pi.add_apply]
  ring

theorem yvec_limit (m : Model) (hm : m.Root) (hC : QPos (C5 m)) :
    Tendsto (yvec m) (𝓝[≠] (0:ℝ)) (𝓝 (ylim m)) := by
  have hs : Continuous (fun e=> (scaledP5 e)ᵀ) := by
    unfold scaledP5
    fun_prop
  have hs' : Tendsto (fun e=>(scaledP5 e)ᵀ) (𝓝[≠] (0:ℝ)) (𝓝 ((scaledP5 0)ᵀ)) :=
    hs.continuousAt.continuousWithinAt
  have hw := wvec_limit m hm hC
  have hmul := mulVec_limit hs' hw
  have ht : Tendsto (fun e=>y0 m+(scaledP5 e)ᵀ *ᵥ wvec m e) (𝓝[≠] (0:ℝ))
      (𝓝 (y0 m+(scaledP5 0)ᵀ *ᵥ wlim m)) := tendsto_const_nhds.add hmul
  rw [ylim_eq] at ht
  exact ht


theorem yvec_eventually_pos (m : Model) (hm : m.Root) (hC : QPos (C5 m))
    (hlambda : 0<wlim m 2) (hmid : 0 < m.p-2*wlim m 2) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ),∀ i,0<yvec m e i := by
  have hpos (i : Fin 5) : 0<ylim m i := by
    fin_cases i
    · exact hlambda
    · exact hmid
    · exact hlambda
    · change 0<(1-m.p)/2
      linarith only [hm.p_lt]
    · change 0<(1-m.p)/2
      linarith only [hm.p_lt]
  exact eventually_all.mpr fun i=>(tendsto_pi_nhds.mp (yvec_limit m hm hC) i).eventually_const_lt (hpos i)

theorem M5_det_ne : M5.det≠0 := by
  intro h
  obtain ⟨v,hv,heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h0 := congrFun heq 0
  have h1 := congrFun heq 1
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  have h4 := congrFun heq 4
  norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_five,M5] at h0 h1 h2 h3 h4
  apply hv
  funext i
  fin_cases i <;> norm_num <;> linarith only [h0,h1,h2,h3,h4]

theorem P5_det_ne {e : ℝ} (he : e≠0) : (P5 e).det≠0 := by
  have h : P5 e=Matrix.diagonal (fun i=>(e^(degree5 i).val)⁻¹)*M5 := by
    ext i j
    simp [P5,Matrix.diagonal_mul,div_eq_mul_inv,mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_diagonal]
  apply mul_ne_zero _ M5_det_ne
  exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (pow_ne_zero _ he)

theorem B5_det_ne (m : Model) {e : ℝ} (he : e≠0) (hA : QPos (matrix5 m e)) :
    (B5 m e).det≠0 := by
  simp only [B5,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero (P5_det_ne he) hA.det_ne_zero) (P5_det_ne he)


theorem yvec_equilibrium (m : Model) {e : ℝ} (he : e≠0) (hB : (B5 m e).det≠0) :
    matrix5 m e *ᵥ yvec m e=Kvec m e := by
  have hp : (P5 e).det≠0 := by
    intro hp
    apply hB
    simp [B5,Matrix.det_mul,hp]
  have hw : B5 m e *ᵥ wvec m e=Hvec m e := by
    rw [wvec,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),Matrix.one_mulVec]
  have hH : e^2 • Hvec m e=P5 e *ᵥ rvec m e := by
    funext i
    simp only [Hvec,Pi.smul_apply,smul_eq_mul]
    field_simp [he]
  apply Matrix.mulVec_injective_of_det_ne_zero hp
  unfold yvec
  rw [scaledP_eq he,Matrix.transpose_smul,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_add,Matrix.mulVec_smul]
  have heB : P5 e *ᵥ (matrix5 m e *ᵥ ((P5 e)ᵀ *ᵥ wvec m e)) = Hvec m e := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← B5,hw]
  rw [heB,hH,rvec,Matrix.mulVec_sub]
  abel

theorem union_eventually_qpos (m : Model) (hC : QPos (confluent6 m)) :
    ∀ᶠ e in 𝓝[≠] (0:ℝ), QPos (matrix6 m e) := by
  have hL : Tendsto (fun e=>P6 e*matrix6 m e*(P6 e)ᵀ) (𝓝[≠] (0:ℝ)) (𝓝 (raw6 m)) := by
    rw [← C6raw_eq]
    exact matrix_limit (matrix6_limit_entry m)
  have hc : correction.det≠0 := by
    intro h0
    have h := congrArg Matrix.det correction_inv
    simp [Matrix.det_mul,h0] at h
  have hr : QPos (raw6 m) := by
    rw [raw6_congr]
    apply hC.congr
    apply Matrix.mulVec_injective_of_det_ne_zero
    simpa using hc
  filter_upwards [QPos.eventually hL hr] with e he
  exact he.of_congr_auto

end GaussianFamily

end

/-! ## Finite interval certificates for the limiting data -/

section

open scoped Matrix BigOperators
namespace GaussianFamily
namespace Cert
open GaussianAD GaussianAD.Expr

def A4E (t : Expr) : Expr :=
  let s := t+bE
  (quart s-6*sq s+3)*Expr.exp (-halfE*sq s)
def ADE (t : Expr) (n : ℕ) : Expr :=
  if n=4 then A4E t else AExp t n

theorem A4E_val (x : Fin 3→ℝ) (t : Expr) :
    (A4E t).val x=(BoxData.model x).A4 (t.val x) := by
  simp [A4E,Model.A4,Model.Gaus,BoxData.model,halfE,div_eq_mul_inv,mul_comm]

theorem ADE_val (x : Fin 3→ℝ) (t : Expr) (n : Fin 5) :
    (ADE t n).val x=(BoxData.model x).AD (t.val x) n := by
  fin_cases n
  · exact BoxData.AExp0_val x t
  · exact BoxData.AExp1_val x t
  · exact BoxData.AExp2_val x t
  · exact BoxData.AExp3_val x t
  · exact A4E_val x t

def baseE (i : Fin 6) : Expr := if i.val<3 then 0 else dE
def signE (i : Fin 6) : Expr := if degree6 i=1 then -1 else 1
def CE (i j : Fin 6) : Expr :=
  signE j*ADE (baseE i-baseE j) ((degree6 i).val+(degree6 j).val)

theorem CE_val (x : Fin 3→ℝ) (i j : Fin 6) :
    (CE i j).val x=confluent6 (BoxData.model x) i j := by
  have hb (k : Fin 6) : (baseE k).val x=base6 (BoxData.model x).d k := by
    fin_cases k <;> first | rfl | simp [baseE, base6]
  have hs (k : Fin 6) : (signE k).val x=(-1:ℝ)^(degree6 k).val := by
    fin_cases k <;> norm_num [signE,degree6]
  change (signE j*ADE (baseE i-baseE j) (degreeSum i j).val).val x=_
  rw [val_mul,ADE_val,hs,val_sub,hb,hb]
  rfl

def g4E : Expr := pE*A4E 0+(1-pE)*A4E (-dE)-B1E*(quart r1E-6*qE*sq r1E+3*sq qE)
def gd2E : Expr := pE*AExp dE 2+(1-pE)*AExp 0 2-B2E*(sq r2E-qE)
def gd3E : Expr := pE*AExp dE 3+(1-pE)*AExp 0 3-B2E*(cube r2E-3*qE*r2E)

theorem g4E_val (x : Fin 3→ℝ) : g4E.val x=(BoxData.model x).gD 0 4 := by
  simp only [g4E,val_sub,val_add,val_mul,val_zero,val_neg,val_one,val_3,val_6,val_sq,val_quart,A4E_val]
  simp [Model.gD,Model.AD,Model.KD,Model.K4]
  rw [mul_comm (B1E.val x)]
  rfl

theorem gd2E_val (x : Fin 3→ℝ) (hm : (BoxData.model x).Root) :
    gd2E.val x=(BoxData.model x).gD (BoxData.model x).d 2 := by
  let m := BoxData.model x
  have hr : m.r-m.q*m.d=m.s := by linarith [hm.q_eq]
  simp only [gd2E,val_sub,val_add,val_mul,val_zero,val_one,val_sq,BoxData.AExp2_val]
  change m.p*m.A2 m.d+(1-m.p)*m.A2 0-m.D*(m.s^2-m.q)=m.gD m.d 2
  simp [Model.gD,Model.AD,Model.KD,Model.K2,hr,m.K_at_d hm]
  ring

theorem gd3E_val (x : Fin 3→ℝ) (hm : (BoxData.model x).Root) :
    gd3E.val x=(BoxData.model x).gD (BoxData.model x).d 3 := by
  let m := BoxData.model x
  have hr : m.r-m.q*m.d=m.s := by linarith [hm.q_eq]
  simp only [gd3E,val_sub,val_add,val_mul,val_zero,val_one,val_cube,val_3,BoxData.AExp3_val]
  change m.p*m.A3 m.d+(1-m.p)*m.A3 0-m.D*(m.s^3-3*m.q*m.s)=m.gD m.d 3
  simp [Model.gD,Model.AD,Model.KD,Model.K3,hr,m.K_at_d hm]
  ring

def JE (t : Expr) (j : ℕ) : Expr :=
  (1-pE)*((.lit 100)*ADE t (j+1)+halfE*ADE t (j+2))
def HE : Fin 5→Expr :=
  ![-JE (-dE) 0,-JE (-dE) 1,-(JE (-dE) 2+g4E/.lit 12),
    -(JE 0 0+gd2E/2),-(JE 0 1-(.lit 100)*gd2E+gd3E/.lit 6)]

theorem JE_val (x : Fin 3→ℝ) (t : Expr) (j : Fin 3) :
    (JE t j).val x=(1-(BoxData.model x).p)*
      (100*(BoxData.model x).AD (t.val x) (j.val+1)+(BoxData.model x).AD (t.val x) (j.val+2)/2) := by
  have h1 := ADE_val x t (⟨j.val+1,by omega⟩:Fin 5)
  have h2 := ADE_val x t (⟨j.val+2,by omega⟩:Fin 5)
  simp only [JE,val_mul,val_add,val_sub,val_one,val_lit,halfE,h1,h2]
  push_cast
  change (1-(BoxData.model x).p)*_=_
  ring

theorem JE_val_nat (x : Fin 3→ℝ) (t : Expr) (j : ℕ) (hj : j<3) :
    (JE t j).val x=(1-(BoxData.model x).p)*
      (100*(BoxData.model x).AD (t.val x) (j+1)+(BoxData.model x).AD (t.val x) (j+2)/2) :=
  JE_val x t ⟨j,hj⟩

theorem HE_val (x : Fin 3→ℝ) (hm : (BoxData.model x).Root) (i : Fin 5) :
    (HE i).val x=Hlim (BoxData.model x) i := by
  fin_cases i
  · change (-JE (-dE) 0).val x=_
    rw [val_neg,JE_val_nat x (-dE) 0 (by decide)]
    simp [Hlim,Model.AD]
    left
    rfl
  · change (-JE (-dE) 1).val x=_
    rw [val_neg,JE_val_nat x (-dE) 1 (by decide)]
    simp [Hlim,Model.AD]
    left
    rfl
  · change (-(JE (-dE) 2+g4E/.lit 12)).val x=_
    rw [val_neg,val_add,val_div,JE_val_nat x (-dE) 2 (by decide),g4E_val]
    norm_num [Hlim,Model.AD]
    left
    rfl
  · change (-(JE 0 0+gd2E/2)).val x=_
    rw [val_neg,val_add,val_div,JE_val_nat x 0 0 (by decide),gd2E_val x hm]
    norm_num [Hlim,Model.AD]
  · change (-(JE 0 1-(.lit 100)*gd2E+gd3E/.lit 6)).val x=_
    rw [val_neg,val_add,val_sub,val_mul,val_div,JE_val_nat x 0 1 (by decide),gd2E_val x hm,gd3E_val x hm]
    norm_num [Hlim,Model.AD]

def C0q : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1.00000000000000,0.09069359823791,-0.98760216128113,0.90453730415173,-0.41245213906074,-0.71146410057676;
  -0.09069359823791,0.98760216128113,0.27132859725192,0.41245213906074,0.71146410057676,-1.15080968047337;
  -0.98760216128113,-0.27132859725192,2.93809645883109,-0.71146410057676,1.15080968047337,1.60723275616631;
  0.81883487575738,0.52158342795314,-0.48076942525054,1.00000000000000,0.09069359823791,-0.98760216128113;
  -0.52158342795314,0.48076942525054,1.35096411611873,-0.09069359823791,0.98760216128113,0.27132859725192;
  -0.48076942525054,-1.35096411611873,0.57739667416635,-0.98760216128113,-0.27132859725192,2.93809645883109]

def H0q : Fin 5→ℚ := ![-20.45028990747466,35.87064058492087,57.15413703245690,4.78287140094302,49.32697933099695]
def Rq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1,0,0,0,0,0;
    0,1.00625716,0,0,0,0;
    0.70493783,0,0.71378725,0,0,0;
    -16.60704874,-7.93296545,-2.17855341,16.77583618,0,0;
    163.60207132,57.63894572,8.21001759,-162.99791271,32.20606722,0;
    -1322.327609,-360.7771016,-34.35986273,1322.40065262,-364.01796499,35.40141442]
def Dq : Matrix (Fin 5) (Fin 5) ℚ :=
  !![26140.64974342,9182.6524159,1291.56389436,-26043.12632524,5188.56698096;
    9292.44341456,3269.53028076,461.32060336,-9258.96403441,1838.16050854;
    1378.05430083,486.9629043,70.2829892,-1372.95955024,268.89483165;
    -26043.09332014,-9149.1605794,-1286.46707041,25947.46033609,-5169.10576942;
    5005.41965517,1751.70680593,243.26127211,-4985.96383328,1003.91346768]
def Wq : Fin 5→ℚ := ![-2.60925609,-0.1640843,0.10578942,2.63497761,48.74531577]
noncomputable def C0 : Matrix (Fin 6) (Fin 6) ℝ := C0q.map (Rat.cast : ℚ→ℝ)
noncomputable def H0 : Fin 5→ℝ := fun i=>H0q i
noncomputable def R : Matrix (Fin 6) (Fin 6) ℝ := Rq.map (Rat.cast : ℚ→ℝ)
noncomputable def D : Matrix (Fin 5) (Fin 5) ℝ := Dq.map (Rat.cast : ℚ→ℝ)
noncomputable def W : Fin 5→ℝ := fun i=>Wq i

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem Ccert {x : Fin 3→ℝ} (hx : Box x) (i j : Fin 6) :
    |confluent6 (BoxData.model x) i j-C0 i j|≤1/10^12 := by
  have h1 := pos_val hx (.lit (1/10^12)+(CE i j-.lit (C0q i j))) (by fin_cases i <;> fin_cases j <;> decide +kernel)
  have h2 := pos_val hx (.lit (1/10^12)-(CE i j-.lit (C0q i j))) (by fin_cases i <;> fin_cases j <;> decide +kernel)
  simp only [val_add,val_sub,val_lit,CE_val] at h1 h2
  apply abs_le.mpr
  simp only [C0,Matrix.map_apply]
  constructor <;> push_cast at h1 h2 <;> linarith only [h1,h2]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem Hcert {x : Fin 3→ℝ} (hx : Box x) (hm : (BoxData.model x).Root) (i : Fin 5) :
    |Hlim (BoxData.model x) i-H0 i|≤1/10^10 := by
  have h1 := pos_val hx (.lit (1/10^10)+(HE i-.lit (H0q i))) (by fin_cases i <;> decide +kernel)
  have h2 := pos_val hx (.lit (1/10^10)-(HE i-.lit (H0q i))) (by fin_cases i <;> decide +kernel)
  simp only [val_add,val_sub,val_lit,HE_val x hm] at h1 h2
  apply abs_le.mpr
  unfold H0
  constructor <;> push_cast at h1 h2 <;> linarith only [h1,h2]

end Cert
end GaussianFamily

end

/-! ## Certified quadratic form and abundance bounds -/

section

open Filter
open scoped BigOperators Matrix Topology

namespace GaussianFamily
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Cert
open GaussianAD GaussianAD.Expr

noncomputable def C50 : Matrix (Fin 5) (Fin 5) ℝ := C0.submatrix embed5 embed5
theorem R_bound (i j : Fin 6) : |R i j|≤1400 := by
  fin_cases i <;> fin_cases j <;> norm_num [R,Rq,Matrix.map_apply]

theorem D_bound (i j : Fin 5) : |D i j|≤30000 := by
  fin_cases i <;> fin_cases j <;> norm_num [D,Dq,Matrix.map_apply]

theorem W_bound (i : Fin 5) : |W i|≤50 := by
  fin_cases i <;> norm_num [W,Wq]

def S0q : Matrix (Fin 6) (Fin 6) ℚ := fun i j=>(C0q i j+C0q j i)/2
theorem Rsym_eq : R*symm C0*Rᵀ=(Rq*S0q*Rqᵀ).map (Rat.cast : ℚ→ℝ) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,R,C0,symm_apply,S0q]
  push_cast
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem R0_close (i j : Fin 6) :
    |(R*symm C0*Rᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℝ) i j|≤1/1000 := by
  have hq : |(Rq*S0q*Rqᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℚ) i j|≤1/1000 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  have he : (↑((1:Matrix (Fin 6) (Fin 6) ℚ) i j):ℝ)=(1:Matrix (Fin 6) (Fin 6) ℝ) i j := by
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  rw [Rsym_eq,Matrix.map_apply,← he]
  have hqR := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hqR
  exact hqR

theorem R_close {x : Fin 3→ℝ} (hx : Box x) (i j : Fin 6) :
    |(R*symm (confluent6 (BoxData.model x))*Rᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℝ) i j|<1/12 := by
  have he := congr_error (A:=symm (confluent6 (BoxData.model x))) (B:=symm C0)
    (R:=R) (δ:=1/10^12) (r:=1400) (by norm_num) (by norm_num)
    R_bound (fun i j=>symm_error (Ccert hx) i j) i j
  have h0 := R0_close i j
  calc
    _ ≤ |(R*symm (confluent6 (BoxData.model x))*Rᵀ) i j-(R*symm C0*Rᵀ) i j|+
      |(R*symm C0*Rᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℝ) i j| := by
        rw [show (R*symm (confluent6 (BoxData.model x))*Rᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℝ) i j=
          ((R*symm (confluent6 (BoxData.model x))*Rᵀ) i j-(R*symm C0*Rᵀ) i j)+
          ((R*symm C0*Rᵀ) i j-(1:Matrix (Fin 6) (Fin 6) ℝ) i j) by ring]
        exact abs_add_le _ _
    _ < _ := by norm_num at he; linarith only [he,h0]

theorem confluent_pos {x : Fin 3→ℝ} (hx : Box x) : QPos (confluent6 (BoxData.model x)) := by
  apply QPos.symm_iff.mp
  apply QPos.of_congr_auto (R:=R)
  exact QPos.of_near_id (c:=1/12) (by norm_num) (by norm_num) (fun i j=>(R_close hx i j).le)

theorem C5_pos {x : Fin 3→ℝ} (hx : Box x) : QPos (C5 (BoxData.model x)) :=
  (confluent_pos hx).submatrix embed5_inj

def C50q : Matrix (Fin 5) (Fin 5) ℚ := C0q.submatrix embed5 embed5

theorem DC50_eq : D*C50=(Dq*C50q).map (Rat.cast : ℚ→ℝ) := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.map_apply,D,C50,C0,C50q,Matrix.submatrix_apply]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem DC0_close (i j : Fin 5) : |(D*C50) i j-(1:Matrix (Fin 5) (Fin 5) ℝ) i j|≤1/10^7 := by
  have hq : |(Dq*C50q) i j-(1:Matrix (Fin 5) (Fin 5) ℚ) i j|≤1/10^7 := by
    fin_cases i <;> fin_cases j <;> decide +kernel
  have he : (↑((1:Matrix (Fin 5) (Fin 5) ℚ) i j):ℝ)=(1:Matrix (Fin 5) (Fin 5) ℝ) i j := by
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
  rw [DC50_eq,Matrix.map_apply,← he]
  have hqR := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hqR
  exact hqR

theorem DC_close {x : Fin 3→ℝ} (hx : Box x) (i j : Fin 5) :
    |(D*C5 (BoxData.model x)) i j-(1:Matrix (Fin 5) (Fin 5) ℝ) i j|≤1/10^6 := by
  have he : ∀ i j,|(C5 (BoxData.model x)-C50) i j|≤1/10^12 :=
    fun i j=>Ccert hx (embed5 i) (embed5 j)
  have h := matrix_entry_mul_bound D_bound he (by norm_num : 0≤(30000:ℝ)) i j
  rw [Matrix.mul_sub,Matrix.sub_apply] at h
  have h0 := DC0_close i j
  calc
    _ ≤ |(D*C5 (BoxData.model x)) i j-(D*C50) i j|+|(D*C50) i j-(1:Matrix (Fin 5) (Fin 5) ℝ) i j| := by
      rw [show (D*C5 (BoxData.model x)) i j-(1:Matrix (Fin 5) (Fin 5) ℝ) i j=
        ((D*C5 (BoxData.model x)) i j-(D*C50) i j)+((D*C50) i j-(1:Matrix (Fin 5) (Fin 5) ℝ) i j) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by norm_num at h; linarith only [h,h0]

theorem DH0_eq (i : Fin 5) : (D*ᵥ H0) i=↑((Dq*ᵥ H0q) i) := by
  simp only [Matrix.mulVec,dotProduct,D,Matrix.map_apply,H0]
  push_cast
  rfl

set_option maxHeartbeats 0 in
theorem DH0_close (i : Fin 5) : |(D*ᵥ H0) i-W i|≤1/10^7 := by
  have hq : |(Dq*ᵥ H0q) i-Wq i|≤1/10^7 := by fin_cases i <;> decide +kernel
  rw [DH0_eq]
  unfold W
  have hqR := (Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hqR
  exact hqR

theorem DH_close {x : Fin 3→ℝ} (hx : Box x) (hm : (BoxData.model x).Root) (i : Fin 5) :
    |(D*ᵥ Hlim (BoxData.model x)) i-W i|≤1/10000 := by
  have he : ∀ i,|(Hlim (BoxData.model x)-H0) i|≤1/10^10 := Hcert hx hm
  have h := vec_entry_mul_bound D_bound he (by norm_num : 0≤(30000:ℝ)) i
  rw [Matrix.mulVec_sub,Pi.sub_apply] at h
  have h0 := DH0_close i
  calc
    _ ≤ |(D*ᵥ Hlim (BoxData.model x)) i-(D*ᵥ H0) i|+|(D*ᵥ H0) i-W i| := by
      rw [show (D*ᵥ Hlim (BoxData.model x)) i-W i=
        ((D*ᵥ Hlim (BoxData.model x)) i-(D*ᵥ H0) i)+((D*ᵥ H0) i-W i) by ring]
      exact abs_add_le _ _
    _ ≤ _ := by norm_num at h; linarith only [h,h0]

theorem wlim_eq {x : Fin 3→ℝ} (hx : Box x) :
    C5 (BoxData.model x)*ᵥ wlim (BoxData.model x)=Hlim (BoxData.model x) := by
  unfold wlim
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (C5_pos hx).det_ne_zero),Matrix.one_mulVec]

theorem wlim_bound {x : Fin 3→ℝ} (hx : Box x) (hm : (BoxData.model x).Root) :
    ∀ i, |wlim (BoxData.model x) i-W i|≤1/1000 := by
  intro i
  have hh := solution_bound (C:=C5 (BoxData.model x)) (D:=D)
    (h:=Hlim (BoxData.model x)) (w:=wlim (BoxData.model x)) (v:=W)
    (wlim_eq hx) (ε:=1/10^6) (η:=1/10000) (B:=50) (by norm_num)
    (DC_close hx) (DH_close hx hm) W_bound (M:=100) (by norm_num) (by norm_num) i
  norm_num at hh
  linarith only [hh]

theorem lambda_bounds {x : Fin 3→ℝ} (hx : Box x) (hm : (BoxData.model x).Root) :
    0<wlim (BoxData.model x) 2 ∧ 0 < (BoxData.model x).p-2*wlim (BoxData.model x) 2 := by
  have hp := pos_val hx (pE-.lit (2/5)) (by decide +kernel)
  have hp' : (2/5:ℝ)<(BoxData.model x).p := by
    change 0<(pE-.lit (2/5)).val x at hp
    change (2/5:ℝ)<pE.val x
    simp only [val_sub,val_lit] at hp
    push_cast at hp
    linarith only [hp]
  have h := abs_le.mp (wlim_bound hx hm 2)
  generalize hv : wlim (BoxData.model x) 2=v at h ⊢
  generalize hpv : (BoxData.model x).p=p at hp' ⊢
  norm_num [W,Wq] at h
  constructor <;> linarith only [h.1,h.2,hp']

end Cert
end GaussianFamily

end

/-! ## Trait separation and invasion by the unused reference trait -/

section

open scoped BigOperators Matrix Topology

namespace GaussianFamily
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem competing_residuals {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : QPos A) {X Y K : n→ℝ} (hXY : Y≠X)
    (hX : X ⬝ᵥ (A*ᵥ X-K)=0) (hY : Y ⬝ᵥ (A*ᵥ Y-K)=0)
    (hYX : 0<Y ⬝ᵥ (A*ᵥ X-K)) (hXY' : 0≤X ⬝ᵥ (A*ᵥ Y-K)) : False := by
  have h := hA (Y-X) (sub_ne_zero.mpr hXY)
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub] at h
  simp only [dotProduct_sub] at hX hY hYX hXY'
  linarith only [h,hX,hY,hYX,hXY']

def cluster5 : Fin 5→Fin 2 := ![0,0,0,1,1]
theorem cluster5_surj : Function.Surjective cluster5 := by
  intro i
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨3,rfl⟩

def refTraits (m : Model) : Fin 2→ℝ := ![0,m.d]
def refPop (m : Model) : Fin 2→ℝ := ![m.p,1-m.p]
def X6 (m : Model) : Fin 6→ℝ := ![0,m.p,0,0,0,1-m.p]
def Y6 (y : Fin 5→ℝ) : Fin 6→ℝ := ![y 0,y 1,y 2,y 3,y 4,0]

noncomputable def K6 (m : Model) (e : ℝ) : Fin 6→ℝ := fun i=>m.K (traits6 m.d e i)

theorem traits6_injective {d e : ℝ} (_hd : 0<d) (he : 0<e)
    (hsmall : e<1/200) (hnear : e<d/4) : Function.Injective (traits6 d e) := by
  have he2 : 100*e^2<e/2 := by nlinarith [mul_pos he (sub_pos.mpr hsmall)]
  intro i j h
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | norm_num [traits6,base6,slope6,shift6] at h
    exfalso
    nlinarith only [h,he2,hnear,he,_hd,sq_nonneg e]

theorem traits_near {d e r : ℝ} (he : 0<e) (hsmall : e<1/200) (hnear : 2*e<r)
    (i : Fin 5) : |traits5 d e i-(![0,d] : Fin 2→ℝ) (cluster5 i)|<r := by
  have he2 : 100*e^2<e/2 := by nlinarith [mul_pos he (sub_pos.mpr hsmall)]
  fin_cases i <;> norm_num [traits5,base5,slope5,shift5,cluster5,abs_lt]
  all_goals (try constructor) <;> nlinarith only [he,he2,hnear,sq_nonneg e]

theorem X6_resid (m : Model) (e : ℝ) (i : Fin 6) :
    (matrix6 m e *ᵥ X6 m-K6 m e) i=m.g (traits6 m.d e i) := by
  simp only [Pi.sub_apply,matrix6,K6,Matrix.mulVec,dotProduct,Fin.sum_univ_six,X6]
  norm_num [traits6,base6,slope6,shift6,Model.g]
  ring

theorem Y6_eq (m : Model) (e : ℝ) (y : Fin 5→ℝ)
    (hy : matrix5 m e *ᵥ y=Kvec m e) (i : Fin 5) :
    (matrix6 m e *ᵥ Y6 y-K6 m e) (i.castLE (by decide))=0 := by
  have h := congrFun hy i
  fin_cases i <;>
    norm_num [Pi.sub_apply,matrix5,matrix6,Kvec,K6,Matrix.mulVec,dotProduct,Fin.sum_univ_five,
      Fin.sum_univ_six,Y6,traits5,traits6,base5,base6,slope5,slope6,shift5,shift6] at h ⊢ <;>
    linarith only [h]

theorem unused_trait_invades (m : Model) (hm : m.Root)
    (hstrict : ∀ t, t≠0 → t≠m.d → 0 < m.g t)
    {e : ℝ} (he : 0<e) (_hsmall : e<1/200) (hnear : e < m.d/4)
    (hA : QPos (matrix6 m e)) (y : Fin 5→ℝ) (hy : ∀ i,0<y i)
    (heq : matrix5 m e *ᵥ y=Kvec m e) :
    (matrix6 m e *ᵥ Y6 y) 5<K6 m e 5 := by
  have h0 : m.g 0=0 := (m.gD_zero hm 0)
  have hd : m.g m.d=0 := (m.gD_at_d hm).1
  have hnon (t : ℝ) : 0 ≤ m.g t := by
    by_cases ht : t=0
    · simp [ht,h0]
    · by_cases ht' : t=m.d
      · simp [ht',hd]
      · exact (hstrict t ht ht').le
  let X := X6 m
  let Y := Y6 y
  let A := matrix6 m e
  let K := K6 m e
  have hXY : Y≠X := by
    intro h
    have h' := congrFun h 0
    change y 0=0 at h'
    exact (hy 0).ne' h'
  have hX : X ⬝ᵥ (A*ᵥ X-K)=0 := by
    change X6 m ⬝ᵥ (matrix6 m e *ᵥ X6 m-K6 m e)=0
    unfold dotProduct
    simp only [X6_resid]
    norm_num [Fin.sum_univ_six,X6,traits6,base6,slope6,shift6,h0,hd]
  have hY : Y ⬝ᵥ (A*ᵥ Y-K)=0 := by
    have h0' := Y6_eq m e y heq 0
    have h1' := Y6_eq m e y heq 1
    have h2' := Y6_eq m e y heq 2
    have h3' := Y6_eq m e y heq 3
    have h4' := Y6_eq m e y heq 4
    change (A*ᵥ Y-K) 0=0 at h0'
    change (A*ᵥ Y-K) 1=0 at h1'
    change (A*ᵥ Y-K) 2=0 at h2'
    change (A*ᵥ Y-K) 3=0 at h3'
    change (A*ᵥ Y-K) 4=0 at h4'
    unfold dotProduct
    rw [Fin.sum_univ_six,h0',h1',h2',h3',h4']
    simp [Y,Y6]
  have hYX : 0<Y ⬝ᵥ (A*ᵥ X-K) := by
    change 0<Y6 y ⬝ᵥ (matrix6 m e *ᵥ X6 m-K6 m e)
    simp only [dotProduct,X6_resid]
    apply Finset.sum_pos'
    · intro i _
      apply mul_nonneg _ (hnon _)
      fin_cases i <;> simp [Y6,(hy _).le]
    · refine ⟨0,Finset.mem_univ _,?_⟩
      apply mul_pos (hy 0)
      apply hstrict
      · norm_num [traits6,base6,slope6,shift6,he.ne']
      · norm_num [traits6,base6,slope6,shift6]
        linarith [hm.d_pos]
  by_contra! hinv
  have hAY (i : Fin 6) : 0≤(A*ᵥ Y-K) i := by
    fin_cases i
    · exact (Y6_eq m e y heq 0).ge
    · exact (Y6_eq m e y heq 1).ge
    · exact (Y6_eq m e y heq 2).ge
    · exact (Y6_eq m e y heq 3).ge
    · exact (Y6_eq m e y heq 4).ge
    · exact sub_nonneg.mpr hinv
  have hXY' : 0≤X ⬝ᵥ (A*ᵥ Y-K) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg _ (hAY i)
    fin_cases i <;> simp [X,X6,hm.p_pos.le,hm.p_lt.le]
  exact competing_residuals hA hXY hX hY hYX hXY'

end GaussianFamily

end

/-! ## Translation and scaling to the original Gaussian model -/

section

open scoped Matrix BigOperators Topology
open Filter

namespace GaussianFamily
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/-- Original scalar carrying capacity and competition coefficient
with unit maximum capacity and unit competition width. -/
noncomputable def capacity (k v : ℝ) : ℝ := Real.exp (-(v^2)/(2*k))
noncomputable def competition (b t : ℝ) : ℝ :=
  1+Real.exp (-((t+b)^2)/2)-Real.exp (-(b^2)/2)

def interaction {n : ℕ} (a : ℝ→ℝ) (u : Fin n→ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j=>a (u i-u j)

def PositiveEq {n : ℕ} (K a : ℝ→ℝ) (u x : Fin n→ℝ) : Prop :=
  Function.Injective u ∧ (∀ i,0<x i) ∧
    ∀ i, ∑ j,x j*a (u i-u j)=K (u i)

noncomputable def jacobian {n : ℕ} (K a : ℝ→ℝ) (u x : Fin n→ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j=>((-(x i/K (u i))*a (u i-u j):ℝ):ℂ)

def StableEq {n : ℕ} (K a : ℝ→ℝ) (u x : Fin n→ℝ) : Prop :=
  PositiveEq K a u x ∧ ∀ z : ℂ, (jacobian K a u x).charpoly.eval z=0 → z.re<0

def StrictESS {n : ℕ} (K a : ℝ→ℝ) (u x : Fin n→ℝ) : Prop :=
  StableEq K a u x ∧ ∀ w, (∀ i,w≠u i) → K w<∑ j,x j*a (w-u j)

theorem stable_of_QPos {n : ℕ} {K a : ℝ→ℝ} {u x : Fin n→ℝ}
    (hK : ∀ v,0<K v) (he : PositiveEq K a u x) (hA : QPos (interaction a u)) :
    StableEq K a u x := by
  refine ⟨he,?_⟩
  intro z hz
  exact negative_spectrum hA (fun i=>x i/K (u i)) (fun i=>div_pos (he.2.1 i) (hK _)) hz

namespace Model

noncomputable def offset (m : Model) : ℝ := -m.r/m.q
noncomputable def scale (m : Model) : ℝ := Real.exp (-m.q*m.offset^2/2)/m.B
noncomputable def width (m : Model) : ℝ := 1/m.q

theorem scale_pos (m : Model) (hm : m.Root) : 0 < m.scale :=
  div_pos (Real.exp_pos _) hm.B_pos

theorem width_pos (m : Model) (hm : m.Root) : 0 < m.width := one_div_pos.mpr hm.q_pos

theorem offset_rel (m : Model) (hm : m.Root) : m.q*m.offset= -m.r := by
  unfold offset
  field_simp [hm.q_pos.ne']

theorem capacity_shift (m : Model) (hm : m.Root) (t : ℝ) :
    capacity m.width (m.offset+t)=m.scale*m.K t := by
  unfold capacity width scale K
  have hq := hm.q_pos.ne'
  have hB := hm.B_pos.ne'
  rw [show Real.exp (-m.q*m.offset^2/2)/m.B*(m.B*Real.exp (m.r*t-m.q*t^2/2))=
    Real.exp (-m.q*m.offset^2/2)*Real.exp (m.r*t-m.q*t^2/2) by field_simp]
  rw [← Real.exp_add]
  congr 1
  have he : -(m.offset+t)^2/(2*(1/m.q))= -m.q*(m.offset+t)^2/2 := by field_simp
  rw [he]
  linear_combination -t*m.offset_rel hm

theorem competition_shift (m : Model) (s t : ℝ) :
    competition m.b ((m.offset+s)-(m.offset+t))=m.A (s-t) := by
  unfold competition A
  rw [show m.offset+s-(m.offset+t)=s-t by ring]

noncomputable def physTraits {n : ℕ} (m : Model) (u : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>m.offset+u i

noncomputable def physPop {n : ℕ} (m : Model) (x : Fin n→ℝ) : Fin n→ℝ :=
  fun i=>m.scale*x i

theorem phys_interaction {n : ℕ} (m : Model) (u : Fin n→ℝ) :
    interaction (competition m.b) (m.physTraits u)=interaction m.A u := by
  ext i j
  exact m.competition_shift (u i) (u j)

theorem phys_eq {n : ℕ} (m : Model) (hm : m.Root) {u x : Fin n→ℝ}
    (he : PositiveEq m.K m.A u x) :
    PositiveEq (capacity m.width) (competition m.b) (m.physTraits u) (m.physPop x) := by
  refine ⟨?_,fun i=>mul_pos (m.scale_pos hm) (he.2.1 i),?_⟩
  · intro i j hij
    apply he.1
    have h : m.offset+u i=m.offset+u j := hij
    linarith
  · intro i
    simp only [physTraits,physPop,m.competition_shift,m.capacity_shift hm]
    rw [← he.2.2 i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _=>by ring

theorem phys_stable {n : ℕ} (m : Model) (hm : m.Root) {u x : Fin n→ℝ}
    (he : PositiveEq m.K m.A u x) (hA : QPos (interaction m.A u)) :
    StableEq (capacity m.width) (competition m.b) (m.physTraits u) (m.physPop x) := by
  apply stable_of_QPos (fun _=>Real.exp_pos _) (m.phys_eq hm he)
  rwa [m.phys_interaction]

theorem phys_load_difference {n : ℕ} (m : Model) (hm : m.Root) (u x : Fin n→ℝ) (t : ℝ) :
    (∑ j,m.physPop x j*competition m.b (m.offset+t-m.physTraits u j))-
      capacity m.width (m.offset+t)=m.scale*((∑ j,x j*m.A (t-u j))-m.K t) := by
  simp only [physTraits,physPop,m.competition_shift,m.capacity_shift hm,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _=>by ring

theorem phys_ess {n : ℕ} (m : Model) (hm : m.Root) {u x : Fin n→ℝ}
    (he : PositiveEq m.K m.A u x) (hA : QPos (interaction m.A u))
    (hstrict : ∀ w, (∀ i,w≠u i) → m.K w<∑ j,x j*m.A (w-u j)) :
    StrictESS (capacity m.width) (competition m.b) (m.physTraits u) (m.physPop x) := by
  refine ⟨m.phys_stable hm he hA,?_⟩
  intro w hw
  let t := w-m.offset
  have ht : ∀ i,t≠u i := by
    intro i heq
    apply hw i
    change w=m.offset+u i
    dsimp [t] at heq
    linarith
  have h := mul_pos (m.scale_pos hm) (sub_pos.mpr (hstrict t ht))
  rw [← m.phys_load_difference hm,show m.offset+t=w by dsimp [t]; ring] at h
  exact sub_pos.mp h

end Model

theorem ref_equilibrium (m : Model) (hm : m.Root) :
    PositiveEq m.K m.A (refTraits m) (refPop m) := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [refTraits] at hij; linarith [hm.d_pos])
  · intro i
    fin_cases i <;> norm_num [refPop] <;> linarith [hm.p_pos,hm.p_lt]
  · intro i
    fin_cases i
    · simp [Fin.sum_univ_two,refTraits,refPop,hm.B_eq]
    · simp [Fin.sum_univ_two,refTraits,refPop,m.K_at_d hm,hm.D_eq]

theorem ref_strict (m : Model) (hstrict : ∀ t,t≠0 → t≠m.d → 0 < m.g t) :
    ∀ w, (∀ i,w≠refTraits m i) → m.K w<∑ j,refPop m j*m.A (w-refTraits m j) := by
  intro w hw
  have h := hstrict w (hw 0) (hw 1)
  apply sub_pos.mp
  simpa [Fin.sum_univ_two,refPop,refTraits,Model.g] using h

theorem ref_qpos_of_union (m : Model) (e : ℝ) (hA : QPos (matrix6 m e)) :
    QPos (interaction m.A (refTraits m)) := by
  let f : Fin 2→Fin 6 := ![1,5]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | cases hij
  have he : interaction m.A (refTraits m)=(matrix6 m e).submatrix f f := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [interaction,Matrix.submatrix_apply,matrix6,traits6,base6,slope6,shift6,refTraits,f]
  rw [he]
  exact hA.submatrix hf

end GaussianFamily

end

/-! ## Monomorphic invasion windows -/

section

open Filter
open scoped Matrix BigOperators Topology
namespace GaussianFamily
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem A_pos (m : Model) (t : ℝ) : 0 < m.A t := by
  have h : Real.exp (-(m.b^2)/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m.b])
  unfold Model.A
  linarith [Real.exp_pos (-((t+m.b)^2)/2)]

theorem ref_det_pos (m : Model) (hR : QPos (interaction m.A (refTraits m))) :
    0<1-m.A m.d*m.A (-m.d) := by
  let v : Fin 2→ℝ := ![1,-1]
  have hv : v≠0 := by
    intro hh
    have h := congrFun hh 0
    norm_num [v] at h
  have h := hR v hv
  norm_num [v,interaction,refTraits,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at h
  have hsum : m.A m.d+m.A (-m.d)<2 := by linarith
  have hpos : 0< m.A m.d+m.A (-m.d) := add_pos (A_pos m _) (A_pos m _)
  have hsq : (m.A m.d+m.A (-m.d))^2<4 := by
    nlinarith only [mul_pos (sub_pos.mpr hsum) (show 0<2+(m.A m.d+m.A (-m.d)) by linarith)]
  nlinarith only [hsq,sq_nonneg (m.A m.d-m.A (-m.d))]

theorem ref_invades (m : Model) (hm : m.Root) (hR : QPos (interaction m.A (refTraits m))) :
    0 < m.K 0-m.A (-m.d)*m.K m.d ∧ 0 < m.K m.d-m.A m.d*m.K 0 := by
  have hdet := ref_det_pos m hR
  constructor
  · rw [m.K_zero,m.K_at_d hm,hm.B_eq,hm.D_eq]
    have hp := mul_pos hm.p_pos hdet
    nlinarith only [hp]
  · rw [m.K_zero,m.K_at_d hm,hm.B_eq,hm.D_eq]
    have hp := mul_pos (sub_pos.mpr hm.p_lt) hdet
    nlinarith only [hp]

def partner : Fin 5→Fin 5 := ![3,3,3,0,0]
theorem partner_ne (i : Fin 5) : partner i≠i := by fin_cases i <;> decide

theorem invasion_window_event (m : Model) (hm : m.Root) (hR : QPos (interaction m.A (refTraits m))) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, m.A (traits5 m.d t i-traits5 m.d t (partner i))*
        m.K (traits5 m.d t (partner i))< m.K (traits5 m.d t i) := by
  obtain ⟨hl,hu⟩ := ref_invades m hm hR
  have hcont (i : Fin 5) : Continuous (fun t=>m.K (traits5 m.d t i)-
    m.A (traits5 m.d t i-traits5 m.d t (partner i))*m.K (traits5 m.d t (partner i))) := by
    unfold traits5 Model.A Model.K
    fun_prop
  have h0 (i : Fin 5) : 0 < m.K (traits5 m.d 0 i)-
    m.A (traits5 m.d 0 i-traits5 m.d 0 (partner i))*m.K (traits5 m.d 0 (partner i)) := by
    fin_cases i
    · simpa [traits5,base5,slope5,shift5,partner] using hl
    · simpa [traits5,base5,slope5,shift5,partner] using hl
    · simpa [traits5,base5,slope5,shift5,partner] using hl
    · simpa [traits5,base5,slope5,shift5,partner] using hu
    · simpa [traits5,base5,slope5,shift5,partner] using hu
  apply eventually_all.mpr
  intro i
  have h := (hcont i).tendsto 0 |>.eventually_const_lt (h0 i)
  exact (h.filter_mono nhdsWithin_le_nhds).mono fun t ht=>sub_pos.mp ht

theorem Model.phys_window (m : Model) (hm : m.Root) {s t : ℝ}
    (h : m.A (s-t)*m.K t< m.K s) :
    competition m.b ((m.offset+s)-(m.offset+t))*capacity m.width (m.offset+t)<
      capacity m.width (m.offset+s) := by
  rw [m.competition_shift,m.capacity_shift hm,m.capacity_shift hm]
  have h' := mul_lt_mul_of_pos_left h (m.scale_pos hm)
  linarith only [h',show m.A (s-t)*(m.scale*m.K t)=m.scale*(m.A (s-t)*m.K t) by ring]

end GaussianFamily

end

/-! ## Neighborhood-invader equilibria -/

section

open Filter
open scoped BigOperators Matrix Topology

namespace GaussianFamily
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

noncomputable def upperOffsetInv (t : ℝ) : ℝ := (1-Real.sqrt (1-400*t))/200

theorem upperOffsetInv_eq {t : ℝ} (ht : t<1/400) :
    upperOffsetInv t-100*(upperOffsetInv t)^2=t := by
  have h : (Real.sqrt (1-400*t))^2=1-400*t := Real.sq_sqrt (by linarith)
  unfold upperOffsetInv
  nlinarith only [h]

theorem upperOffsetInv_lim :
    Tendsto upperOffsetInv (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
  have hc : Continuous upperOffsetInv := by unfold upperOffsetInv; fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht : Tendsto upperOffsetInv (𝓝 0) (𝓝 (upperOffsetInv 0)) := hc.continuousAt
    have hz : upperOffsetInv 0=0 := by norm_num [upperOffsetInv]
    rw [hz] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ)<1/400 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    have htne : t≠0 := ht
    change upperOffsetInv t≠0
    intro hz
    have h := upperOffsetInv_eq (show t<1/400 from ht')
    simp [hz] at h
    exact htne h.symm

def tripleTraits (m : Model) (i : Fin 2) (t : ℝ) : Fin 3→ℝ :=
  ![0,m.d,refTraits m i+t]

noncomputable def tripleMat (m : Model) (i : Fin 2) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  interaction m.A (tripleTraits m i t)

theorem triple_qpos_event (m : Model) (i : Fin 2)
    (hQ : ∀ᶠ e in 𝓝[≠] (0:ℝ), QPos (matrix6 m e)) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), QPos (tripleMat m i t) := by
  fin_cases i
  · filter_upwards [hQ] with t ht
    let f : Fin 3→Fin 6 := ![1,5,2]
    have hf : Function.Injective f := by
      intro j k h
      fin_cases j <;> fin_cases k <;> first | rfl | cases h
    have he : tripleMat m 0 t=(matrix6 m t).submatrix f f := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        norm_num [tripleMat,interaction,tripleTraits,refTraits,matrix6,traits6,base6,slope6,shift6,f,Matrix.submatrix_apply]
    change QPos (tripleMat m 0 t)
    rw [he]
    exact ht.submatrix hf
  · filter_upwards [(upperOffsetInv_lim.eventually hQ),
      (eventually_lt_nhds (show (0:ℝ)<1/400 by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht'
    let f : Fin 3→Fin 6 := ![1,5,4]
    have hf : Function.Injective f := by
      intro j k h
      fin_cases j <;> fin_cases k <;> first | rfl | cases h
    have hφ := upperOffsetInv_eq (show t<1/400 from ht')
    have htr (j : Fin 3) : tripleTraits m 1 t j=traits6 m.d (upperOffsetInv t) (f j) := by
      fin_cases j
      · norm_num [tripleTraits,refTraits,traits6,base6,slope6,shift6,f]
      · norm_num [tripleTraits,refTraits,traits6,base6,slope6,shift6,f]
      · norm_num [tripleTraits,refTraits,traits6,base6,slope6,shift6,f]
        linarith only [hφ]
    have he : tripleMat m 1 t=(matrix6 m (upperOffsetInv t)).submatrix f f := by
      ext j k
      simp [tripleMat,interaction,matrix6,Matrix.submatrix_apply,htr]
    change QPos (tripleMat m 1 t)
    rw [he]
    exact ht.submatrix hf

def replace {n : ℕ} (u : Fin n→ℝ) (i : Fin n) (t : ℝ) : Fin n→ℝ :=
  Function.update u i (u i+t)

def replEmbed (i : Fin 2) (j : Fin 2) : Fin 3 := if j=i then 2 else j.castSucc

theorem replEmbed_inj (i : Fin 2) : Function.Injective (replEmbed i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | rfl | cases h

theorem replacement_traits_eq (m : Model) (i : Fin 2) (t : ℝ) (j : Fin 2) :
    replace (refTraits m) i t j=tripleTraits m i t (replEmbed i j) := by
  fin_cases i <;> fin_cases j <;> norm_num [replace,refTraits,tripleTraits,replEmbed,Function.update]

noncomputable def replMat (m : Model) (i : Fin 2) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  interaction m.A (replace (refTraits m) i t)
noncomputable def replK (m : Model) (i : Fin 2) (t : ℝ) : Fin 2→ℝ :=
  fun j=>m.K (replace (refTraits m) i t j)
noncomputable def replPop (m : Model) (i : Fin 2) (t : ℝ) : Fin 2→ℝ :=
  (replMat m i t)⁻¹ *ᵥ replK m i t

theorem replMat_sub (m : Model) (i : Fin 2) (t : ℝ) :
    replMat m i t=(tripleMat m i t).submatrix (replEmbed i) (replEmbed i) := by
  ext j k
  simp [replMat,tripleMat,interaction,Matrix.submatrix_apply,replacement_traits_eq]

theorem replPop_lim (m : Model) (hm : m.Root) (hR : QPos (interaction m.A (refTraits m))) (i : Fin 2) :
    Tendsto (replPop m i) (𝓝[≠] (0:ℝ)) (𝓝 (refPop m)) := by
  have hT (j : Fin 2) : Continuous (fun t=>replace (refTraits m) i t j) := by
    by_cases h : j=i
    · subst j; simp [replace]; fun_prop
    · simpa [replace,Function.update_of_ne h] using (continuous_const : Continuous (fun _ : ℝ=>refTraits m j))
  have hK : Continuous (replK m i) := by
    apply continuous_pi
    intro j
    unfold replK Model.K
    fun_prop
  have hA : Continuous (replMat m i) := by
    apply continuous_matrix
    intro j k
    unfold replMat interaction Model.A
    fun_prop
  have h0 : replace (refTraits m) i 0=refTraits m := by simp [replace]
  have hA0 : replMat m i 0=interaction m.A (refTraits m) := by simp [replMat,h0]
  have h1 : Tendsto (replMat m i) (𝓝[≠] (0:ℝ)) (𝓝 (interaction m.A (refTraits m))) := by
    rw [← hA0]
    exact hA.continuousAt.continuousWithinAt
  have h2 : Tendsto (replK m i) (𝓝[≠] (0:ℝ)) (𝓝 (replK m i 0)) :=
    hK.continuousAt.continuousWithinAt
  have heq : interaction m.A (refTraits m) *ᵥ refPop m=replK m i 0 := by
    funext j
    have h := (ref_equilibrium m hm).2.2 j
    simpa [replK,h0,interaction,Matrix.mulVec,dotProduct,mul_comm] using h
  have hlim₀ : (interaction m.A (refTraits m))⁻¹ *ᵥ replK m i 0=refPop m := by
    rw [← heq,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR.det_ne_zero),Matrix.one_mulVec]
  have h := mulVec_limit (inv_limit h1 hR.det_ne_zero) h2
  rw [hlim₀] at h
  exact h

theorem replPop_event (m : Model) (hm : m.Root) (hR : QPos (interaction m.A (refTraits m))) (i : Fin 2) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),∀ j,0<replPop m i t j := by
  have hpos (j : Fin 2) : 0<refPop m j := (ref_equilibrium m hm).2.1 j
  exact eventually_all.mpr fun j=>(tendsto_pi_nhds.mp (replPop_lim m hm hR i) j).eventually_const_lt (hpos j)

theorem replacement_eq (m : Model) (i : Fin 2) (t : ℝ) (hQ : QPos (tripleMat m i t)) :
    replMat m i t *ᵥ replPop m i t=replK m i t := by
  have hA : QPos (replMat m i t) := by
    rw [replMat_sub]
    exact hQ.submatrix (replEmbed_inj i)
  unfold replPop
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_ne_zero),Matrix.one_mulVec]

end GaussianFamily

end

/-! ## Strict invasion by each original resident -/

section

open Filter
open scoped BigOperators Matrix Topology
namespace GaussianFamily
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def X3 (m : Model) : Fin 3→ℝ := ![m.p,1-m.p,0]
def Y3 (i : Fin 2) (y : Fin 2→ℝ) : Fin 3→ℝ :=
  if i=0 then ![0,y 1,y 0] else ![y 0,0,y 1]

noncomputable def K3vec (m : Model) (i : Fin 2) (t : ℝ) : Fin 3→ℝ :=
  fun j=>m.K (tripleTraits m i t j)

theorem X3_resid (m : Model) (i : Fin 2) (t : ℝ) (j : Fin 3) :
    (tripleMat m i t *ᵥ X3 m-K3vec m i t) j=m.g (tripleTraits m i t j) := by
  norm_num [Pi.sub_apply,tripleMat,interaction,Matrix.mulVec,dotProduct,Fin.sum_univ_three,X3,
    K3vec,tripleTraits,Model.g]
  ring

theorem Y3_load (m : Model) (i : Fin 2) (t : ℝ) (y : Fin 2→ℝ) (j : Fin 3) :
    (tripleMat m i t *ᵥ Y3 i y) j=
      ∑ k,y k*m.A (tripleTraits m i t j-replace (refTraits m) i t k) := by
  fin_cases i <;> norm_num [tripleMat,interaction,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Fin.sum_univ_two,Y3,replace,Function.update,tripleTraits,refTraits] <;> ring

theorem Y3_resid_eq (m : Model) (i : Fin 2) (t : ℝ) (y : Fin 2→ℝ)
    (heq : replMat m i t *ᵥ y=replK m i t) (j : Fin 2) :
    (tripleMat m i t *ᵥ Y3 i y-K3vec m i t) (replEmbed i j)=0 := by
  rw [Pi.sub_apply,Y3_load,K3vec,← replacement_traits_eq]
  apply sub_eq_zero.mpr
  simpa [replMat,interaction,replK,Matrix.mulVec,dotProduct,mul_comm] using congrFun heq j

theorem triple_cover (i : Fin 2) (j : Fin 3) :
    j=i.castSucc ∨ ∃ k,replEmbed i k=j := by
  fin_cases i <;> fin_cases j <;> decide

theorem replacement_invades (m : Model) (hm : m.Root)
    (hs : ∀ t,t≠0 → t≠m.d → 0 < m.g t) (i : Fin 2) (t : ℝ)
    (ht : t≠0) (hsmall : |t|< m.d/2)
    (hQ : QPos (tripleMat m i t)) (y : Fin 2→ℝ) (hy : ∀ j,0<y j)
    (heq : replMat m i t *ᵥ y=replK m i t) :
    (∑ j,y j*m.A (refTraits m i-replace (refTraits m) i t j))< m.K (refTraits m i) := by
  have h0 : m.g 0=0 := m.gD_zero hm 0
  have hd : m.g m.d=0 := (m.gD_at_d hm).1
  have hnew0 : refTraits m i+t≠0 := by
    intro he
    have h := abs_lt.mp hsmall
    fin_cases i
    · apply ht; simpa [refTraits] using he
    · norm_num [refTraits] at he
      linarith only [he,h.1,hm.d_pos]
  have hnewd : refTraits m i+t≠m.d := by
    intro he
    have h := abs_lt.mp hsmall
    fin_cases i
    · norm_num [refTraits] at he
      linarith only [he,h.2,hm.d_pos]
    · apply ht
      norm_num [refTraits] at he
      linarith
  have hnew := hs (refTraits m i+t) hnew0 hnewd
  let A := tripleMat m i t
  let K := K3vec m i t
  let X := X3 m
  let Y := Y3 i y
  have hne : Y≠X := by
    intro h
    have h' := congrFun h i.castSucc
    fin_cases i <;> norm_num [Y,Y3,X,X3] at h' <;> linarith only [h',hm.p_pos,hm.p_lt]
  have hX : X ⬝ᵥ (A*ᵥ X-K)=0 := by
    change X3 m ⬝ᵥ (tripleMat m i t *ᵥ X3 m-K3vec m i t)=0
    simp only [dotProduct,X3_resid]
    norm_num [Fin.sum_univ_three,X3,tripleTraits,h0,hd]
  have hY : Y ⬝ᵥ (A*ᵥ Y-K)=0 := by
    have ha := Y3_resid_eq m i t y heq 0
    have hb := Y3_resid_eq m i t y heq 1
    change (A*ᵥ Y-K) (replEmbed i 0)=0 at ha
    change (A*ᵥ Y-K) (replEmbed i 1)=0 at hb
    fin_cases i
    · change (A*ᵥ Y-K) 2=0 at ha
      change (A*ᵥ Y-K) 1=0 at hb
      unfold dotProduct
      rw [Fin.sum_univ_three,ha,hb]
      norm_num [Y,Y3]
    · change (A*ᵥ Y-K) 0=0 at ha
      change (A*ᵥ Y-K) 2=0 at hb
      unfold dotProduct
      rw [Fin.sum_univ_three,ha,hb]
      norm_num [Y,Y3]
  have hYX : 0<Y ⬝ᵥ (A*ᵥ X-K) := by
    change 0<Y3 i y ⬝ᵥ (tripleMat m i t *ᵥ X3 m-K3vec m i t)
    simp only [dotProduct,X3_resid]
    fin_cases i <;>
      norm_num [Fin.sum_univ_three,Y3,tripleTraits,refTraits,h0,hd] at hnew ⊢ <;>
      exact mul_pos (hy _) hnew
  by_contra! hbad
  have hAY (j : Fin 3) : 0≤(A*ᵥ Y-K) j := by
    rcases triple_cover i j with hj|⟨k,hk⟩
    · subst j
      change 0≤(tripleMat m i t *ᵥ Y3 i y-K3vec m i t) i.castSucc
      rw [Pi.sub_apply,Y3_load,K3vec]
      have hh : tripleTraits m i t i.castSucc=refTraits m i := by fin_cases i <;> rfl
      rw [hh]
      exact sub_nonneg.mpr hbad
    · rw [← hk]
      exact (Y3_resid_eq m i t y heq k).ge
  have hXY : 0≤X ⬝ᵥ (A*ᵥ Y-K) := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (hAY j)
    fin_cases j <;> simp [X,X3,hm.p_pos.le,hm.p_lt.le]
  exact competing_residuals hQ hne hX hY hYX hXY

theorem repl_stable (m : Model) (hm : m.Root) (i : Fin 2) (t : ℝ)
    (hsmall : |t|< m.d/2) (hQ : QPos (tripleMat m i t))
    (hy : ∀ j,0<replPop m i t j) :
    StableEq m.K m.A (replace (refTraits m) i t) (replPop m i t) := by
  have hA : QPos (replMat m i t) := by rw [replMat_sub]; exact hQ.submatrix (replEmbed_inj i)
  apply stable_of_QPos (K:=m.K) (a:=m.A) (fun _=>mul_pos hm.B_pos (Real.exp_pos _)) _ hA
  refine ⟨?_,hy,?_⟩
  · have h := abs_lt.mp hsmall
    intro j k hj
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | rfl | (norm_num [replace,refTraits,Function.update] at hj; linarith only [hj,h.1,h.2,hm.d_pos])
  · intro j
    have h := congrFun (replacement_eq m i t hQ) j
    simpa [replMat,interaction,replK,Matrix.mulVec,dotProduct,mul_comm] using h

/-- The neighborhood-invader property using equilibrium populations of the
community where one resident is replaced by a nearby strategy. -/
def NIS {n : ℕ} (K a : ℝ→ℝ) (u : Fin n→ℝ) : Prop :=
  ∀ i, ∃ r>0, ∀ t, t≠0 → |t|<r →
    ∃ y, StableEq K a (replace u i t) y ∧
      (∑ j,y j*a (u i-replace u i t j))<K (u i)

theorem normalized_nis (m : Model) (hm : m.Root) (hs : ∀ t,t≠0 → t≠m.d → 0 < m.g t)
    (hR : QPos (interaction m.A (refTraits m)))
    (hQ : ∀ᶠ e in 𝓝[≠] (0:ℝ), QPos (matrix6 m e)) :
    NIS m.K m.A (refTraits m) := by
  intro i
  have hQ3 := triple_qpos_event m i hQ
  have hy := replPop_event m hm hR i
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t|< m.d/2 := by
    have h : ∀ᶠ t : ℝ in 𝓝 0, |t|< m.d/2 := by
      have hcont : Continuous (abs : ℝ→ℝ) := continuous_abs
      exact (hcont.tendsto 0).eventually_lt_const (by simp; linarith [hm.d_pos])
    exact h.filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ y, StableEq m.K m.A (replace (refTraits m) i t) y ∧
      (∑ j,y j*m.A (refTraits m i-replace (refTraits m) i t j))< m.K (refTraits m i) := by
    filter_upwards [self_mem_nhdsWithin,hQ3,hy,hsmall] with t ht hqt hyt hst
    exact ⟨replPop m i t,repl_stable m hm i t hst hqt hyt,
      replacement_invades m hm hs i t ht hst hqt _ hyt (replacement_eq m i t hqt)⟩
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r,hr,?_⟩
  intro t ht ht'
  exact hh (by simpa [Real.dist_eq] using ht') ht

theorem Model.phys_stable_transfer {n : ℕ} (m : Model) (hm : m.Root) {u y : Fin n→ℝ}
    (h : StableEq m.K m.A u y) :
    StableEq (capacity m.width) (competition m.b) (m.physTraits u) (m.physPop y) := by
  refine ⟨m.phys_eq hm h.1,?_⟩
  have hJ : jacobian (capacity m.width) (competition m.b) (m.physTraits u) (m.physPop y)=
      jacobian m.K m.A u y := by
    ext i j
    simp only [jacobian,Model.physTraits,Model.physPop,m.competition_shift,m.capacity_shift hm]
    have he : m.scale*y i/(m.scale*m.K (u i))=y i/m.K (u i) := by
      have hK : m.K (u i)≠0 := (mul_pos hm.B_pos (Real.exp_pos _)).ne'
      field_simp [(m.scale_pos hm).ne',hK]
    rw [he]
  rw [hJ]
  exact h.2

theorem Model.phys_replace {n : ℕ} (m : Model) (u : Fin n→ℝ) (i : Fin n) (t : ℝ) :
    m.physTraits (replace u i t)=replace (m.physTraits u) i t := by
  funext j
  by_cases h : j=i
  · subst j
    simp [replace,Model.physTraits]
    ring
  · simp [replace,Model.physTraits,Function.update_of_ne h]

theorem Model.phys_nis (m : Model) (hm : m.Root)
    (h : NIS m.K m.A (refTraits m)) :
    NIS (capacity m.width) (competition m.b) (m.physTraits (refTraits m)) := by
  intro i
  obtain ⟨r,hr,hreg⟩ := h i
  refine ⟨r,hr,?_⟩
  intro t ht htr
  obtain ⟨y,hy,hinv⟩ := hreg t ht htr
  refine ⟨m.physPop y,?_,?_⟩
  · rw [← m.phys_replace]
    exact m.phys_stable_transfer hm hy
  · have hneg := mul_neg_of_pos_of_neg (m.scale_pos hm) (sub_neg.mpr hinv)
    rw [← m.phys_load_difference hm, m.phys_replace] at hneg
    exact sub_neg.mp hneg

end GaussianFamily

end

/-! ## Extracting a sufficiently small positive displacement -/

section

open Filter
open scoped Topology
namespace GaussianFamily
theorem choose_near {P Q W : ℝ→Prop} (hP : ∀ᶠ e in 𝓝[≠] (0:ℝ),P e)
    (hQ : ∀ᶠ e in 𝓝[≠] (0:ℝ),Q e) (hW : ∀ᶠ e in 𝓝[≠] (0:ℝ),W e)
    {δ : ℝ} (hδ : 0<δ) : ∃ e,0<e ∧ e<δ ∧ P e ∧ Q e ∧ W e := by
  have hf : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (fun t ht=>ne_of_gt ht)
  have hevent : ∀ᶠ e in 𝓝[>] (0:ℝ),0<e ∧ e<δ ∧ P e ∧ Q e ∧ W e := by
    filter_upwards [Ioo_mem_nhdsGT hδ,hP.filter_mono hf,hQ.filter_mono hf,hW.filter_mono hf] with e he hp hq hw
    exact ⟨he.1,he.2,hp,hq,hw⟩
  exact hevent.exists
end GaussianFamily

end

/-! ## The exact Gaussian local counterexample -/

section

open Filter
open scoped Matrix BigOperators Topology

namespace GaussianFamily
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

section
attribute [local irreducible] wlim yvec wvec ylim B5 P5 matrix5 matrix6 Hlim Hvec

theorem choose_family (m : Model) (hm : m.Root) (hC : QPos (confluent6 m))
    (hRef : QPos (interaction m.A (refTraits m)))
    (hlambda : 0<wlim m 2) (hmid : 0 < m.p-2*wlim m 2)
    {r : ℝ} (hr : 0<r) :
    ∃ e : ℝ, 0<e ∧ e<1/200 ∧ e < m.d/4 ∧ 2*e<r ∧
      QPos (matrix6 m e) ∧ (∀ i,0<yvec m e i) ∧
      matrix5 m e *ᵥ yvec m e=Kvec m e ∧
      (∀ i,m.A (traits5 m.d e i-traits5 m.d e (partner i))*m.K (traits5 m.d e (partner i))< m.K (traits5 m.d e i)) := by
  have h5 : QPos (C5 m) := hC.submatrix embed5_inj
  have hQ := union_eventually_qpos m hC
  have hY : ∀ᶠ e in 𝓝[≠] (0:ℝ), ∀ i,0<yvec m e i := yvec_eventually_pos m hm h5 hlambda hmid
  have hW := invasion_window_event m hm hRef
  let δ := min (min (1/200:ℝ) (m.d/4)) (r/2)
  have hδ : 0<δ := lt_min (lt_min (by norm_num) (by linarith only [hm.d_pos])) (by linarith only [hr])
  obtain ⟨e,he,heδ,hqe,hye,hwe⟩ := choose_near
    (P:=fun e=>QPos (matrix6 m e)) (Q:=fun e=>∀ i,0<yvec m e i)
    (W:=fun e=>∀ i,m.A (traits5 m.d e i-traits5 m.d e (partner i))*
      m.K (traits5 m.d e (partner i))< m.K (traits5 m.d e i)) hQ hY hW hδ
  have hsmall : e<1/200 := heδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hnear : e < m.d/4 := heδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have her : e<r/2 := heδ.trans_le (min_le_right _ _)
  have hQ5 : QPos (matrix5 m e) := by
    rw [matrix_prefix]
    exact hqe.submatrix embed5_inj
  have heq : matrix5 m e *ᵥ yvec m e=Kvec m e :=
    yvec_equilibrium m he.ne' (B5_det_ne m he.ne' hQ5)
  exact ⟨e,he,hsmall,hnear,by linarith only [her],hqe,hye,heq,hwe⟩



end

attribute [local irreducible] wlim yvec wvec ylim B5 P5 Hlim Hvec

theorem family_positive (m : Model) {e : ℝ} (he : 0<e) (hsmall : e<1/200)
    (hnear : e < m.d/4) (hd : 0 < m.d) (hy : ∀ i,0<yvec m e i)
    (heq : matrix5 m e *ᵥ yvec m e=Kvec m e) :
    PositiveEq m.K m.A (traits5 m.d e) (yvec m e) := by
  refine ⟨?_,hy,?_⟩
  · intro i j hij
    apply embed5_inj
    apply traits6_injective hd he hsmall hnear
    simpa only [← traits_prefix] using hij
  · intro i
    have h := congrFun heq i
    simpa [matrix5,Kvec,Matrix.mulVec,dotProduct,mul_comm] using h

theorem unused_ref_invasion (m : Model) (hm : m.Root)
    (hstrict : ∀ t,t≠0 → t≠m.d → 0 < m.g t) {e : ℝ}
    (he : 0<e) (hsmall : e<1/200) (hnear : e < m.d/4)
    (hQ : QPos (matrix6 m e)) (hy : ∀ i,0<yvec m e i)
    (heq : matrix5 m e *ᵥ yvec m e=Kvec m e) :
    (∀ i,m.d≠traits5 m.d e i) ∧
    (∑ j,yvec m e j*m.A (m.d-traits5 m.d e j))< m.K m.d := by
  constructor
  · intro i hi
    have h := traits6_injective hm.d_pos he hsmall hnear
    have hEq : traits6 m.d e 5=traits6 m.d e (embed5 i) := by
      rw [← traits_prefix]
      simpa [traits6,base6,slope6,shift6] using hi
    have hh := congrArg (fun i : Fin 6=>i.val) (h hEq)
    simp [embed5] at hh
    omega
  · have h := unused_trait_invades m hm hstrict he hsmall hnear hQ (yvec m e) hy heq
    simpa [matrix6,Y6,K6,traits6,base6,slope6,shift6,Matrix.mulVec,dotProduct,
      Fin.sum_univ_six,Fin.sum_univ_five,traits5,base5,slope5,shift5,mul_comm] using h

/-- A fixed Gaussian competition model with an ecologically stable, strictly
uninvadable two-species ESS and stable invadable five-species equilibria in
every neighborhood of its two traits. Both reference peaks are represented. -/
def LocalCounterexample : Prop :=
    ∃ (k b : ℝ) (u x : Fin 2→ℝ),
      0<k ∧ 0<b ∧ StrictESS (capacity k) (competition b) u x ∧
      NIS (capacity k) (competition b) u ∧
      ∀ r>0, ∃ (v y : Fin 5→ℝ) (f : Fin 5→Fin 2),
        Function.Surjective f ∧ (∀ j, |v j-u (f j)|<r) ∧
        StableEq (capacity k) (competition b) v y ∧
        (∀ i,∃ j≠i,competition b (v i-v j)*capacity k (v j)<capacity k (v i)) ∧
        (∃ w, (∀ j,w≠v j) ∧ (∑ j,y j*competition b (w-v j))<capacity k w)

theorem local_gaussian_counterexample_of_model (m : Model) (hm : m.Root)
    (hs : ∀ t,t≠0 → t≠m.d → 0 < m.g t) (hC : QPos (confluent6 m))
    (hlambda : 0<wlim m 2) (hmid : 0 < m.p-2*wlim m 2) : LocalCounterexample := by
  unfold LocalCounterexample
  have hQev := union_eventually_qpos m hC
  have hRef : QPos (interaction m.A (refTraits m)) := by
    obtain ⟨e,hQ⟩ := hQev.exists
    exact ref_qpos_of_union m e hQ
  refine ⟨m.width,m.b,m.physTraits (refTraits m),m.physPop (refPop m),
    m.width_pos hm,hm.b_pos,m.phys_ess hm (ref_equilibrium m hm) hRef (ref_strict m hs),
    m.phys_nis hm (normalized_nis m hm hs hRef hQev),?_⟩
  intro r hr
  obtain ⟨e,he,hsmall,hnear,her,hQ,hy,heq,hwe⟩ := choose_family m hm hC hRef hlambda hmid hr
  have hE := family_positive m he hsmall hnear hm.d_pos hy heq
  have hQ5 : QPos (interaction m.A (traits5 m.d e)) := by
    change QPos (matrix5 m e)
    rw [matrix_prefix]
    exact hQ.submatrix embed5_inj
  refine ⟨m.physTraits (traits5 m.d e),m.physPop (yvec m e),cluster5,
    cluster5_surj,?_,m.phys_stable hm hE hQ5,?_,?_⟩
  · intro j
    change |(m.offset+traits5 m.d e j)-(m.offset+refTraits m (cluster5 j))|<r
    rw [show (m.offset+traits5 m.d e j)-(m.offset+refTraits m (cluster5 j))=
      traits5 m.d e j-refTraits m (cluster5 j) by ring]
    exact traits_near he hsmall her j
  · intro i
    exact ⟨partner i,partner_ne i,m.phys_window hm (hwe i)⟩
  · obtain ⟨hunused,hinv⟩ := unused_ref_invasion m hm hs he hsmall hnear hQ hy heq
    refine ⟨m.offset+m.d,?_,?_⟩
    · intro i hi
      apply hunused i
      change m.offset+m.d=m.offset+traits5 m.d e i at hi
      linarith only [hi]
    · have h := mul_neg_of_pos_of_neg (m.scale_pos hm) (sub_neg.mpr hinv)
      rw [← m.phys_load_difference hm] at h
      exact sub_neg.mp h


theorem local_gaussian_counterexample : LocalCounterexample := by
  obtain ⟨z,hz,hF⟩ := GaussianAD.exact_root
  have hm := BoxData.root hz hF
  obtain ⟨hlambda,hmid⟩ := Cert.lambda_bounds hz hm
  exact local_gaussian_counterexample_of_model (BoxData.model z) hm
    (BoxData.strict_residual hz hF) (Cert.confluent_pos hz) hlambda hmid

end GaussianFamily

end
