/-
AI attempt at Section 3 (Real Closures): Theorem 35, a corollary of Sturm's theorem.

The number of distinct roots of `f ∈ F[X]` in a real closure `R` of `F` equals
`V(-∞) - V(+∞)` for the Sturm sequence of `(f, f')` (Sturm's theorem, proved in
`RealClosedField/AIAttempt/Sturm`, a repaired copy of `RealClosedField/SturmTarski`). The Sturm sequence of `f.map φ` is the image of the Sturm
sequence of `f` computed over `F`, and the signs at `±∞` only depend on the leading
coefficients and degrees, whose signs are preserved by the order embedding `F → R`.
So the count only depends on `f` and the ordering of `F`.

Note: the Sturm files equip every real closed field with the order
`LinearOrder.ofIsSemireal`; the helper lemmas below are stated without mentioning any
order on `R`, so that they apply to the (equal) order coming from `IsRealClosure`.
-/
import RealClosedField.AIAttempt.Basic
import RealClosedField.AIAttempt.Sturm.Theorem

open Polynomial

namespace AIAttempt

open AIAttempt.Sturm

section Seq

variable {F : Type*} [Field F]

open Classical in
/-- The Sturm sequence over an arbitrary field (same recursion as `sturmSeq`). -/
noncomputable def sturmSeqF (f g : F[X]) : List F[X] :=
  if f = 0 then [] else f :: sturmSeqF g (-f % g)
termination_by if f = 0 then 0 else if g = 0 then 1 else g.natDegree + 2
decreasing_by
  rename_i hf
  by_cases hg : g = 0
  · simp [hf, hg]
  · by_cases hr : -f % g = 0
    · simp [hf, hg, hr]
    · have hdeg : g.natDegree ≠ 0 := by
        intro h0
        apply hr
        rw [EuclideanDomain.mod_eq_zero]
        exact (Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hg, h0]; rfl)).dvd
      have := natDegree_mod_lt (-f) hdeg
      simp only [hf, hg, hr, if_false]
      omega

variable {R : Type*} [Field R] [IsRealClosed R]

theorem sturmSeq_map (φ : F →+* R) (f g : F[X]) :
    sturmSeq (f.map φ) (g.map φ) = (sturmSeqF f g).map (Polynomial.map φ) := by
  induction f, g using sturmSeqF.induct with
  | case1 g =>
    rw [sturmSeqF, sturmSeq]
    simp
  | case2 f g hf ih =>
    rw [sturmSeqF, sturmSeq]
    simp [hf, ← ih, Polynomial.map_mod]

end Seq

/-- Number of sign variations of a list of integers (same recursion as `seqVar`). -/
def seqVarZ : List ℤ → ℕ
  | [] => 0
  | _ :: [] => 0
  | a :: b :: as =>
    if b = 0 then seqVarZ (a :: as)
    else if a * b < 0 then 1 + seqVarZ (b :: as)
    else seqVarZ (b :: as)

section Signs

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Sign of an element of an ordered field. -/
def sgnF (k : F) : ℤ := if 0 < k then 1 else if k = 0 then 0 else -1

/-- Sign of a polynomial at `+∞`. -/
def sgnPosInfF (p : F[X]) : ℤ := sgnF p.leadingCoeff

/-- Sign of a polynomial at `-∞`. -/
def sgnNegInfF (p : F[X]) : ℤ :=
  if Even p.natDegree then sgnF p.leadingCoeff else - sgnF p.leadingCoeff

/-- The Sturm count `V(-∞) - V(+∞)` of `f`, computed over `F`. -/
noncomputable def sturmCount (f : F[X]) : ℤ :=
  (seqVarZ ((sturmSeqF f (derivative f)).map sgnNegInfF) : ℤ) -
    seqVarZ ((sturmSeqF f (derivative f)).map sgnPosInfF)

variable {R : Type*} [Field R] [IsRealClosed R]

theorem seqVar_map_intCast : (l : List ℤ) → seqVar (l.map (Int.cast : ℤ → R)) = seqVarZ l
  | [] => by simp [seqVar, seqVarZ]
  | [a] => by simp [seqVar, seqVarZ]
  | a :: b :: as => by
    have ih1 := seqVar_map_intCast (a :: as)
    have ih2 := seqVar_map_intCast (b :: as)
    simp only [List.map_cons] at ih1 ih2 ⊢
    rw [seqVar, seqVarZ]
    by_cases hb : b = 0
    · simp [hb, ih1]
    · by_cases hab : a * b < 0
      · have : ((a : R) * (b : R) < 0) := by exact_mod_cast hab
        simp [hb, hab, this, ih2]
      · have : ¬ ((a : R) * (b : R) < 0) := by exact_mod_cast hab
        simp [hb, hab, this, ih2]

variable (φ : F →+* R) (hφ : ∀ c, 0 < c → IsSquare (φ c))
include hφ

theorem sgn_map (k : F) : sgn (φ k) = sgnF k := by
  have pos : ∀ c, 0 < c → 0 < φ c := fun c hc ↦
    lt_of_le_of_ne (hφ c hc).nonneg fun h ↦ hc.ne' (φ.injective (by simp [← h]))
  rcases lt_trichotomy k 0 with h | rfl | h
  · have h1 : φ k < 0 := by
      have := pos (-k) (neg_pos.mpr h)
      rw [map_neg] at this
      exact neg_pos.mp this
    simp [sgn, sgnF, h.not_gt, h.ne, h1.not_gt, h1.ne]
  · simp [sgn, sgnF]
  · simp [sgn, sgnF, h, pos k h]

theorem seq_sgn_pos_inf_map (L : List F[X]) :
    seq_sgn_pos_inf (L.map (Polynomial.map φ)) = (L.map sgnPosInfF).map (Int.cast : ℤ → R) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, seq_sgn_pos_inf, sgn_pos_inf, sgnPosInfF, leadingCoeff_map,
      sgn_map φ hφ, ih]

theorem seq_sgn_neg_inf_map (L : List F[X]) :
    seq_sgn_neg_inf (L.map (Polynomial.map φ)) = (L.map sgnNegInfF).map (Int.cast : ℤ → R) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons, seq_sgn_neg_inf, sgn_neg_inf, sgnNegInfF, leadingCoeff_map,
      natDegree_map, sgn_map φ hφ, ih]

/-- The number of distinct roots of `f` in `R` is the Sturm count of `f`. -/
theorem card_roots_map_eq_sturmCount (f : F[X]) :
    ((f.map φ).roots.toFinset.card : ℤ) = sturmCount f := by
  rw [sturm_R, seqVarRSturm, derivative_map, sturmSeq_map, seqVarR,
    seq_sgn_neg_inf_map φ hφ, seq_sgn_pos_inf_map φ hφ, seqVar_map_intCast, seqVar_map_intCast]
  rfl

end Signs

/-- **Theorem 35** (corollary to Sturm's theorem): a polynomial over an ordered field `F`
has the same number of roots in any two real closures of `F`. -/
theorem card_roots_eq_of_isRealClosure {F R₁ R₂ : Type*}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Algebra F R₁] [IsRealClosure F R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [Algebra F R₂] [IsRealClosure F R₂]
    (f : F[X]) :
    (f.map (algebraMap F R₁)).roots.toFinset.card =
      (f.map (algebraMap F R₂)).roots.toFinset.card := by
  have h₁ : ∀ c : F, 0 < c → IsSquare (algebraMap F R₁ c) := fun c hc ↦ by
    have := algebraMap_strictMono (F := F) (K := R₁) hc
    rw [map_zero] at this
    exact IsRealClosed.nonneg_iff_isSquare.mp this.le
  have h₂ : ∀ c : F, 0 < c → IsSquare (algebraMap F R₂ c) := fun c hc ↦ by
    have := algebraMap_strictMono (F := F) (K := R₂) hc
    rw [map_zero] at this
    exact IsRealClosed.nonneg_iff_isSquare.mp this.le
  have := (card_roots_map_eq_sturmCount (algebraMap F R₁) h₁ f).trans
    (card_roots_map_eq_sturmCount (algebraMap F R₂) h₂ f).symm
  zify
  convert this using 3 <;> ext <;> simp

end AIAttempt
