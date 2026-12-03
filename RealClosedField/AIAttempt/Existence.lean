/-
AI attempt at Section 3 (Real Closures): Lemma 34, existence of real closures.

Strategy: work inside a fixed algebraic closure `C` of `F`. Call an intermediate field `L`
*`F`-real* if there is no relation `∑ aᵢ xᵢ² = -1` with `0 ≤ aᵢ ∈ F` and `xᵢ ∈ L`.
By Theorem 5 (`Field.exists_isOrderedAlgebra_iff_neg_one_notMem_span_nonneg_isSquare`)
this is equivalent to `L` admitting an ordering extending that of `F`, and it is
clearly preserved under unions of chains. Zorn's lemma gives a maximal `F`-real `L`;
with any ordering extending `F`, it has no proper ordered algebraic extensions
(those embed into `C`), so it is real closed by Theorem 28.
-/
import RealClosedField.AIAttempt.Basic

open Polynomial

universe u

namespace AIAttempt

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

section FReal

variable {C : Type*} [Field C] [Algebra F C]

/-- An intermediate field `L` of `C / F` is `F`-real if `-1` is not of the form
`∑ aᵢ xᵢ²` with `aᵢ ≥ 0` in `F` and `xᵢ ∈ L`. -/
def FReal (L : IntermediateField F C) : Prop :=
  ∀ (n : ℕ) (a : Fin n → F) (x : Fin n → C), (∀ i, 0 ≤ a i) → (∀ i, x i ∈ L) →
    ∑ i, algebraMap F C (a i) * x i ^ 2 ≠ -1

theorem FReal.mono {L M : IntermediateField F C} (hLM : L ≤ M) (hM : FReal M) : FReal L :=
  fun n a x ha hx ↦ hM n a x ha fun i ↦ hLM (hx i)

theorem fReal_bot : FReal (⊥ : IntermediateField F C) := by
  intro n a x ha hx h
  choose b hb using fun i ↦ IntermediateField.mem_bot.mp (hx i)
  have : algebraMap F C (∑ i, a i * b i ^ 2) = algebraMap F C (-1) := by
    simp [map_sum, hb, h]
  have h' := (algebraMap F C).injective this
  have : 0 ≤ ∑ i, a i * b i ^ 2 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (sq_nonneg _)
  linarith

theorem fReal_sSup {c : Set (IntermediateField F C)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (h : ∀ L ∈ c, FReal L) : FReal (sSup c) := by
  classical
  intro n a x ha hx
  have : Nonempty c := hne.to_subtype
  have hdir : Directed (· ≤ ·) (Subtype.val : c → IntermediateField F C) :=
    hc.directedOn.directed_val
  have hx' : ∀ i, ∃ M : c, x i ∈ (M : IntermediateField F C) := fun i ↦ by
    have := hx i
    rw [sSup_eq_iSup', ← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hdir,
      Set.mem_iUnion] at this
    exact this
  choose M hM using hx'
  obtain ⟨N, hN⟩ := hdir.finset_le (Finset.univ.image M)
  exact h N N.2 n a x ha fun i ↦ hN (M i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hM i)

open Pointwise in
/-- An `F`-real intermediate field can be ordered compatibly with `F` (Theorem 5). -/
theorem FReal.exists_order {L : IntermediateField F C} (hL : FReal L) :
    ∃ _ : LinearOrder L, IsStrictOrderedRing L ∧ IsOrderedModule F L := by
  rw [Field.exists_isOrderedAlgebra_iff_neg_one_notMem_span_nonneg_isSquare]
  intro hmem
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hmem
  choose y hy using fun i ↦ (g i).2
  refine hL n (fun i ↦ (f i : F)) (fun i ↦ ((y i : L) : C)) (fun i ↦ (f i).2)
    (fun i ↦ (y i).2) ?_
  have := congrArg (fun z : L ↦ (z : C)) hfg
  simp only [IntermediateField.coe_sum, IntermediateField.coe_neg,
    IntermediateField.coe_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Subsemiring.smul_def, Algebra.smul_def, hy i]
  simp [pow_two]

/-- The image of an ordered extension of `F` is `F`-real. -/
theorem fReal_fieldRange {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Algebra F K] [IsOrderedModule F K] (ι : K →ₐ[F] C) : FReal ι.fieldRange := by
  intro n a x ha hx h
  choose k hk using fun i ↦ AlgHom.mem_fieldRange.mp (hx i)
  have : ι (∑ i, algebraMap F K (a i) * k i ^ 2) = ι (-1) := by
    simp [map_sum, hk, h]
  have h' := ι.toRingHom.injective this
  have : 0 ≤ ∑ i, algebraMap F K (a i) * k i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (algebraMap_nonneg K (ha i)) (sq_nonneg _)
  linarith

end FReal

/-- **Lemma 34**: every ordered field has a real closure. -/
theorem exists_isRealClosure :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (_ : Algebra F R), IsRealClosure F R := by
  let C := AlgebraicClosure F
  obtain ⟨L, -, hL⟩ := zorn_le_nonempty₀ {L : IntermediateField F C | FReal L}
    (fun c hcs hc y hy ↦ ⟨sSup c, fReal_sSup hc ⟨y, hy⟩ hcs, fun z hz ↦ le_sSup hz⟩)
    ⊥ fReal_bot
  obtain ⟨o, ho, hoF⟩ := hL.prop.exists_order
  refine ⟨L, inferInstance, o, ho, inferInstance, ?_⟩
  have hrc : IsRealClosed L := by
    refine IsRealClosed.of_maximal_isOrderedAlgebra fun K _ _ _ _ _ _ ↦ ?_
    letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
    haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    haveI : IsOrderedModule F K := isOrderedModule_trans (K := L) K
    -- embed `K` into `C` over `L`; its image is `F`-real and contains `L`, so equals `L`
    let ι : K →ₐ[L] C := IsAlgClosed.lift
    let ιF : K →ₐ[F] C := ι.restrictScalars F
    have hι (l : L) : ι (algebraMap L K l) = l := ι.commutes l
    have hle : L ≤ ιF.fieldRange := fun x hx ↦ ⟨algebraMap L K ⟨x, hx⟩, hι ⟨x, hx⟩⟩
    have hge := hL.2 (fReal_fieldRange ιF) hle
    have hsurj : Function.Surjective (algebraMap L K) := fun k ↦ by
      have hk : ι k ∈ L := hge ⟨k, rfl⟩
      exact ⟨⟨ι k, hk⟩, ι.toRingHom.injective (hι ⟨ι k, hk⟩)⟩
    let e : L ≃ₐ[L] K :=
      AlgEquiv.ofBijective (Algebra.ofId L K) ⟨(algebraMap L K).injective, hsurj⟩
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]
  exact { toIsRealClosed := hrc, toIsOrderedModule := hoF,
          toIsAlgebraic := IntermediateField.isAlgebraic_tower_bot (K := F) (L := C) }

end AIAttempt
