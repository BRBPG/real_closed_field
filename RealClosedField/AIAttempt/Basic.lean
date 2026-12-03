/-
AI attempt at Section 3 (Real Closures) of the blueprint.

Basic facts used throughout: Definition 33 and some general lemmas about real closed fields
and ordered extensions.
-/
import RealClosedField.RealClosedField

open Polynomial

namespace AIAttempt

/-! ## Definition 33

A real closure of an ordered field `F` is a real closed ordered algebraic extension of `F`.
We use the class `IsRealClosure F R` already present in the repository
(`RealClosedField/RealClosedField.lean`), which bundles exactly these three conditions:
`IsRealClosed R`, `IsOrderedModule F R` (the extension is ordered) and
`Algebra.IsAlgebraic F R`. -/

/-- Definition 33 (unfolded). -/
theorem isRealClosure_iff (F R : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R] :
    IsRealClosure F R ↔
      IsRealClosed R ∧ IsOrderedModule F R ∧ Algebra.IsAlgebraic F R :=
  ⟨fun h ↦ ⟨h.toIsRealClosed, h.toIsOrderedModule, h.toIsAlgebraic⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ { toIsRealClosed := h₁, toIsOrderedModule := h₂, toIsAlgebraic := h₃ }⟩

section RealClosed

variable {R S : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

/-- In a real closed field, any ring homomorphism to an ordered ring is monotone,
since the non-negative elements are exactly the squares. -/
theorem monotone_ringHom [CommRing S] [LinearOrder S] [IsOrderedRing S] (φ : R →+* S) :
    Monotone φ := by
  intro x y hxy
  obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.mp (sub_nonneg.mpr hxy)
  have : φ y - φ x = φ r * φ r := by rw [← map_sub, hr, map_mul]
  exact sub_nonneg.mp (this ▸ mul_self_nonneg _)

theorem strictMono_ringHom [Field S] [LinearOrder S] [IsStrictOrderedRing S] (φ : R →+* S) :
    StrictMono φ :=
  (monotone_ringHom φ).strictMono_of_injective φ.injective

end RealClosed

section Ordered

variable {F K : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K]

theorem algebraMap_monotone [IsOrderedModule F K] : Monotone (algebraMap F K) :=
  algebraMap_mono K

theorem algebraMap_strictMono [IsOrderedModule F K] : StrictMono (algebraMap F K) :=
  (algebraMap_monotone (F := F) (K := K)).strictMono_of_injective (algebraMap F K).injective

/-- An ordered extension of an ordered extension is an ordered extension. -/
theorem isOrderedModule_trans (L : Type*) [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    [IsOrderedModule F K] [IsOrderedModule K L] : IsOrderedModule F L := by
  rw [isOrderedModule_iff_algebraMap_mono, IsScalarTower.algebraMap_eq F K L]
  exact (algebraMap_monotone (F := K) (K := L)).comp (algebraMap_monotone (F := F) (K := K))

end Ordered

end AIAttempt
