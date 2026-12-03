/-
AI attempt at Section 3 (Real Closures): Lemma 40.

Orderings are represented as positive cones (`Subsemiring.IsOrdering`), as elsewhere in the
repository, and converted to linear orders with `Field.isOrderingOrderedAlgebraEquiv`.
-/
import RealClosedField.AIAttempt.Uniqueness

open Polynomial

namespace AIAttempt

variable (F K : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Field K] [Algebra F K]

/-- Orderings (positive cones) on `K` making `K / F` an ordered extension. -/
abbrev OrderingsOver : Type _ :=
  {O : Subsemiring K // O.IsOrdering ∧ (Subsemiring.nonneg F).map (algebraMap F K) ≤ O}

variable {F K}

/-- In the linear order attached to an ordering `O`, the non-negative elements are exactly
the elements of `O`. -/
theorem OrderingsOver.nonneg_iff (O : OrderingsOver F K) (x : K) :
    letI := (Field.isOrderingOrderedAlgebraEquiv F K O).1
    0 ≤ x ↔ x ∈ O.1 := by
  have h := congrArg Subtype.val ((Field.isOrderingOrderedAlgebraEquiv F K).symm_apply_apply O)
  set l := Field.isOrderingOrderedAlgebraEquiv F K O with hl
  obtain ⟨l, hl1, hl2⟩ := l
  rw [← h]
  simp [Field.isOrderingOrderedAlgebraEquiv_symm_apply_coe,
    Ring.isPointedLinearOrderEquiv_symm_apply]

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
    [IsRealClosure F R]

theorem isOrdering_nonneg : (Subsemiring.nonneg R).IsOrdering :=
  .of_isSpanning_of_isPointed (Subsemiring.nonneg.isSpanning R) (Subsemiring.nonneg.isPointed R)

/-- The ordering on `K` obtained by restricting the ordering of `R` along `φ`. -/
def restrictOrdering (φ : K →ₐ[F] R) : OrderingsOver F K :=
  ⟨(Subsemiring.nonneg R).comap φ.toRingHom, isOrdering_nonneg.comap _, by
    rintro _ ⟨c, hc, rfl⟩
    simpa using algebraMap_nonneg R hc⟩

theorem mem_restrictOrdering (φ : K →ₐ[F] R) (x : K) :
    x ∈ (restrictOrdering φ).1 ↔ 0 ≤ φ x := Iff.rfl

variable [Algebra.IsAlgebraic F K]

theorem restrictOrdering_injective :
    Function.Injective (restrictOrdering : (K →ₐ[F] R) → OrderingsOver F K) := by
  intro φ ψ h
  letI := (Field.isOrderingOrderedAlgebraEquiv F K (restrictOrdering φ)).1
  haveI := (Field.isOrderingOrderedAlgebraEquiv F K (restrictOrdering φ)).2.1
  haveI := (Field.isOrderingOrderedAlgebraEquiv F K (restrictOrdering φ)).2.2
  have key := OrderingsOver.nonneg_iff (restrictOrdering φ)
  have hφ : Monotone φ := fun a b hab ↦ by
    have := (key (b - a)).mp (sub_nonneg.mpr hab)
    rw [mem_restrictOrdering, map_sub] at this
    exact sub_nonneg.mp this
  have hψ : Monotone ψ := fun a b hab ↦ by
    have := (key (b - a)).mp (sub_nonneg.mpr hab)
    rw [h, mem_restrictOrdering, map_sub] at this
    exact sub_nonneg.mp this
  exact monotone_algHom_unique φ ψ hφ hψ

theorem restrictOrdering_surjective :
    Function.Surjective (restrictOrdering : (K →ₐ[F] R) → OrderingsOver F K) := by
  intro O
  letI := (Field.isOrderingOrderedAlgebraEquiv F K O).1
  haveI := (Field.isOrderingOrderedAlgebraEquiv F K O).2.1
  haveI := (Field.isOrderingOrderedAlgebraEquiv F K O).2.2
  have key := OrderingsOver.nonneg_iff O
  obtain ⟨φ, hφ⟩ := exists_monotone_algHom (F := F) (K := K) (R := R)
  refine ⟨φ, Subtype.ext <| SetLike.ext fun x ↦ ?_⟩
  change 0 ≤ φ x ↔ x ∈ O.1
  rw [← key]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa using hφ hx⟩
  by_contra hneg
  have hlt : x < 0 := lt_of_not_ge hneg
  have h0 : φ x = 0 := le_antisymm (by simpa using hφ hlt.le) hx
  exact hneg (by simp [φ.toRingHom.injective (h0.trans (map_zero φ).symm)])

/-- **Lemma 40**: for an algebraic extension `K / F` and a real closure `R` of `F`,
restricting the ordering of `R` gives a bijection between `F`-homomorphisms `K → R` and
orderings of `K` making `K / F` ordered. -/
noncomputable def algHomEquivOrderings : (K →ₐ[F] R) ≃ OrderingsOver F K :=
  Equiv.ofBijective restrictOrdering ⟨restrictOrdering_injective, restrictOrdering_surjective⟩

theorem algHomEquivOrderings_apply (φ : K →ₐ[F] R) :
    (algHomEquivOrderings φ).1 = (Subsemiring.nonneg R).comap φ.toRingHom := rfl

end AIAttempt
