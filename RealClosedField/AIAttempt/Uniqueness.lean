/-
AI attempt at Section 3 (Real Closures): Lemma 36, Lemma 37, Theorem 38, Corollary 39.

Proof strategy (differs from the blueprint in places):
* Lemma 36 (in the more general form for algebraic `K`): by Theorem 35 every minimal
  polynomial of an element of `K` has a root in `R`, because it has one in a real closure of
  `K`, which is also a real closure of `F`. Mathlib's `Field.nonempty_algHom_of_exists_root`
  then gives an `F`-homomorphism `K → R`.
* Any ring homomorphism out of a real closed field is order-preserving
  (non-negatives are squares). Any `F`-homomorphism between real closures of `F` is
  surjective (the target is real and algebraic over the real closed image).
* Theorem 38: existence from Lemma 36 applied to `K = R₁`; uniqueness since an
  `F`-homomorphism `R₁ → R₂` restricts to an order isomorphism between the (finite) root sets
  of each minimal polynomial, and order isomorphisms of finite linear orders are unique.
* Lemma 37: compose an inclusion into a real closure of `K` with Theorem 38. Uniqueness:
  each order-preserving `φ : K → R` makes `R` a real closure of `K`, hence extends to a
  `K`-homomorphism from a fixed real closure of `K`; these extensions agree by Theorem 38.
-/
import RealClosedField.AIAttempt.Existence
import RealClosedField.AIAttempt.SturmCount
import Mathlib.FieldTheory.Isaacs

open Polynomial

namespace AIAttempt

section Trans

variable {F K R : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R] [Algebra F R]
    [IsScalarTower F K R]

/-- A real closure of an ordered algebraic extension `K / F` is a real closure of `F`. -/
theorem IsRealClosure.trans [IsOrderedModule F K] [Algebra.IsAlgebraic F K]
    [IsRealClosure K R] : IsRealClosure F R where
  __ := (inferInstance : IsRealClosed R)
  __ := isOrderedModule_trans (K := K) R
  __ := Algebra.IsAlgebraic.trans F K R

end Trans

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

section Hom

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
    [IsRealClosure F R]

/-- Lemma 36, general form: an ordered algebraic extension `K / F` admits an
`F`-homomorphism into any real closure of `F`. -/
theorem nonempty_algHom_of_isAlgebraic (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Algebra F K] [IsOrderedModule F K] [Algebra.IsAlgebraic F K] :
    Nonempty (K →ₐ[F] R) := by
  obtain ⟨R', _, _, _, _, _⟩ := exists_isRealClosure (F := K)
  letI : Algebra F R' := ((algebraMap K R').comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsRealClosure F R' := IsRealClosure.trans (K := K)
  refine Field.nonempty_algHom_of_exists_root fun x ↦ ?_
  have hp : minpoly F x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hroot : algebraMap K R' x ∈ ((minpoly F x).map (algebraMap F R')).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots_map hp, ← aeval_def, aeval_algebraMap_apply,
      minpoly.aeval, map_zero]
  have hcard := card_roots_eq_of_isRealClosure (R₁ := R') (R₂ := R) (minpoly F x)
  obtain ⟨y, hy⟩ : ((minpoly F x).map (algebraMap F R)).roots.toFinset.Nonempty := by
    rw [← Finset.card_pos, ← hcard, Finset.card_pos]
    exact ⟨_, hroot⟩
  rw [Multiset.mem_toFinset, mem_roots_map hp] at hy
  exact ⟨y, by rwa [aeval_def]⟩

/-- **Lemma 36**: a finite ordered extension `K / F` admits an `F`-homomorphism into any
real closure `R` of `F`. -/
theorem nonempty_algHom_of_finite (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Algebra F K] [IsOrderedModule F K] [FiniteDimensional F K] :
    Nonempty (K →ₐ[F] R) :=
  nonempty_algHom_of_isAlgebraic K

end Hom

section Closures

variable {R₁ R₂ : Type*}
    [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [Algebra F R₁] [IsRealClosure F R₁]
    [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [Algebra F R₂] [IsRealClosure F R₂]

/-- Any `F`-homomorphism between real closures of `F` is surjective. -/
theorem surjective_of_isRealClosure (σ : R₁ →ₐ[F] R₂) : Function.Surjective σ := by
  letI : Algebra R₁ R₂ := σ.toRingHom.toAlgebra
  haveI : IsScalarTower F R₁ R₂ := IsScalarTower.of_algebraMap_eq fun x ↦ (σ.commutes x).symm
  haveI : Algebra.IsAlgebraic R₁ R₂ := Algebra.IsAlgebraic.tower_top (K := F) R₁
  have h := IsRealClosed.maximal_isSemireal R₁ R₂
  have htop : (⊥ : Subalgebra R₁ R₂) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  intro y
  have : y ∈ (⊥ : Subalgebra R₁ R₂) := htop ▸ Algebra.mem_top
  obtain ⟨x, hx⟩ := Algebra.mem_bot.mp this
  exact ⟨x, hx⟩

/-- Uniqueness part of Theorem 38: there is at most one `F`-homomorphism between two real
closures of `F`. -/
theorem algHom_ext_of_isRealClosure (σ τ : R₁ →ₐ[F] R₂) : σ = τ := by
  classical
  ext x
  set p := minpoly F x
  have hp : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  let A := (p.map (algebraMap F R₁)).roots.toFinset
  let B := (p.map (algebraMap F R₂)).roots.toFinset
  have memA : ∀ y, y ∈ A ↔ aeval y p = 0 := fun y ↦ by
    simp [A, mem_roots_map hp, aeval_def]
  have memB : ∀ y, y ∈ B ↔ aeval y p = 0 := fun y ↦ by
    simp [B, mem_roots_map hp, aeval_def]
  have hmap (ρ : R₁ →ₐ[F] R₂) (y : R₁) (hy : y ∈ A) : ρ y ∈ B := by
    rw [memB, aeval_algHom_apply, (memA y).mp hy, map_zero]
  let f (ρ : R₁ →ₐ[F] R₂) : A → B := fun y ↦ ⟨ρ y, hmap ρ y y.2⟩
  have mono (ρ : R₁ →ₐ[F] R₂) : StrictMono (f ρ) := fun a b h ↦
    strictMono_ringHom (S := R₂) ρ.toRingHom h
  have surj (ρ : R₁ →ₐ[F] R₂) : Function.Surjective (f ρ) := fun b ↦ by
    obtain ⟨y, hy⟩ := surjective_of_isRealClosure ρ b
    refine ⟨⟨y, (memA y).mpr ?_⟩, Subtype.ext hy⟩
    apply ρ.toRingHom.injective
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero]
    rw [← aeval_algHom_apply, hy]
    exact (memB b).mp b.2
  have hx : x ∈ A := (memA x).mpr (minpoly.aeval F x)
  have := Subsingleton.elim ((mono σ).orderIsoOfSurjective _ (surj σ))
    ((mono τ).orderIsoOfSurjective _ (surj τ))
  exact congrArg Subtype.val (DFunLike.congr_fun this ⟨x, hx⟩)

/-- Existence part of Theorem 38. -/
theorem nonempty_algEquiv_of_isRealClosure : Nonempty (R₁ ≃ₐ[F] R₂) := by
  obtain ⟨σ⟩ := nonempty_algHom_of_isAlgebraic (F := F) (R := R₂) R₁
  exact ⟨AlgEquiv.ofBijective σ ⟨σ.toRingHom.injective, surjective_of_isRealClosure σ⟩⟩

/-- **Theorem 38**: the real closure of `F` is unique up to unique `F`-isomorphism. -/
noncomputable def uniqueAlgEquiv : Unique (R₁ ≃ₐ[F] R₂) where
  default := Classical.choice nonempty_algEquiv_of_isRealClosure
  uniq e := AlgEquiv.coe_algHom_injective (algHom_ext_of_isRealClosure _ _)

/-- **Theorem 38**, as an `∃!` statement. -/
theorem existsUnique_algEquiv : ∃! _ : R₁ ≃ₐ[F] R₂, True :=
  let := uniqueAlgEquiv (F := F) (R₁ := R₁) (R₂ := R₂)
  ⟨default, trivial, fun e _ ↦ Unique.eq_default e⟩

/-- The unique `F`-isomorphism between real closures is an order isomorphism. -/
theorem strictMono_algEquiv (e : R₁ ≃ₐ[F] R₂) : StrictMono e :=
  strictMono_ringHom (S := R₂) e.toRingEquiv.toRingHom

end Closures

section Lemma37

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R]
    [IsRealClosure F R]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K]
    [IsOrderedModule F K]

/-- An order-preserving `F`-homomorphism `K → R` extends along any real closure of `K`. -/
theorem exists_extension_of_monotone [Algebra.IsAlgebraic F K] {R' : Type*} [Field R']
    [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R'] [IsRealClosure K R']
    [Algebra F R'] [IsScalarTower F K R']
    (φ : K →ₐ[F] R) (hφ : Monotone φ) :
    ∃ e : R' →ₐ[F] R, ∀ k, e (algebraMap K R' k) = φ k := by
  letI : Algebra K R := φ.toRingHom.toAlgebra
  haveI : IsScalarTower F K R := IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  haveI : IsOrderedModule K R := by
    rw [isOrderedModule_iff_algebraMap_mono]
    exact hφ
  haveI : Algebra.IsAlgebraic K R := Algebra.IsAlgebraic.tower_top (K := F) K
  haveI : IsRealClosure K R :=
    { toIsRealClosed := inferInstance, toIsOrderedModule := inferInstance,
      toIsAlgebraic := inferInstance }
  obtain ⟨e⟩ := nonempty_algHom_of_isAlgebraic (F := K) (R := R) R'
  exact ⟨e.restrictScalars F, fun k ↦ e.commutes k⟩

/-- Existence of an order-preserving `F`-homomorphism, for algebraic ordered `K / F`. -/
theorem exists_monotone_algHom [Algebra.IsAlgebraic F K] :
    ∃ φ : K →ₐ[F] R, Monotone φ := by
  obtain ⟨R', _, _, _, _, _⟩ := exists_isRealClosure (F := K)
  letI : Algebra F R' := ((algebraMap K R').comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsRealClosure F R' := IsRealClosure.trans (K := K)
  obtain ⟨ψ⟩ := nonempty_algHom_of_isAlgebraic (F := F) (R := R) R'
  refine ⟨ψ.comp (IsScalarTower.toAlgHom F K R'), ?_⟩
  exact (monotone_ringHom (S := R) ψ.toRingHom).comp (algebraMap_monotone (F := K) (K := R'))

/-- Uniqueness of order-preserving `F`-homomorphisms, for algebraic ordered `K / F`. -/
theorem monotone_algHom_unique [Algebra.IsAlgebraic F K] (φ ψ : K →ₐ[F] R)
    (hφ : Monotone φ) (hψ : Monotone ψ) : φ = ψ := by
  obtain ⟨R', _, _, _, _, _⟩ := exists_isRealClosure (F := K)
  letI : Algebra F R' := ((algebraMap K R').comp (algebraMap F K)).toAlgebra
  haveI : IsScalarTower F K R' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : IsRealClosure F R' := IsRealClosure.trans (K := K)
  obtain ⟨e₁, he₁⟩ := exists_extension_of_monotone (R' := R') φ hφ
  obtain ⟨e₂, he₂⟩ := exists_extension_of_monotone (R' := R') ψ hψ
  have := algHom_ext_of_isRealClosure e₁ e₂
  ext k
  rw [← he₁, ← he₂, this]

/-- **Lemma 37**: a finite ordered extension `K / F` has a unique order-preserving
`F`-homomorphism into a real closure `R` of `F`. -/
theorem existsUnique_monotone_algHom [FiniteDimensional F K] :
    ∃! φ : K →ₐ[F] R, Monotone φ := by
  obtain ⟨φ, hφ⟩ := exists_monotone_algHom (F := F) (K := K) (R := R)
  exact ⟨φ, hφ, fun ψ hψ ↦ monotone_algHom_unique ψ φ hψ hφ⟩

/-- Remark after Lemma 37: the order embedding of `F` into its real closure is unique. -/
theorem existsUnique_monotone_algHom_self : ∃! φ : F →ₐ[F] R, Monotone φ :=
  existsUnique_monotone_algHom (K := F)

end Lemma37

section Cor39

/-- **Corollary 39**, as stated in the blueprint.

This statement is false in general, so it is left unproved. A counterexample is the
real closure `R` of `ℚ(t)` ordered with `t` positive and infinitesimal: the
`ℚ`-automorphism `t ↦ 2t` of `ℚ(t)` preserves this ordering, so by Theorem 38 it extends
to a non-trivial automorphism of `R`. The blueprint's argument only shows that automorphisms
fixing a subfield over which `R` is algebraic are trivial; see
`algEquiv_eq_refl_of_isRealClosure` and `ringEquiv_eq_refl_of_isAlgebraic_rat` below. -/
theorem ringEquiv_eq_refl_of_isRealClosed {R : Type*} [Field R] [IsRealClosed R]
    (σ : R ≃+* R) : σ = RingEquiv.refl R := by
  sorry

/-- Corrected Corollary 39: a real closure of `F` has no non-trivial `F`-automorphisms. -/
theorem algEquiv_eq_refl_of_isRealClosure {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Algebra F R] [IsRealClosure F R] (σ : R ≃ₐ[F] R) :
    σ = AlgEquiv.refl :=
  AlgEquiv.coe_algHom_injective (algHom_ext_of_isRealClosure _ _)

/-- Corrected Corollary 39: a real closed field algebraic over `ℚ` (e.g. the real algebraic
numbers) has no non-trivial field automorphisms. -/
theorem ringEquiv_eq_refl_of_isAlgebraic_rat {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [Algebra.IsAlgebraic ℚ R] (σ : R ≃+* R) :
    σ = RingEquiv.refl R := by
  haveI : IsOrderedModule ℚ R := by
    rw [isOrderedModule_iff_algebraMap_mono]
    exact fun a b h ↦ by simpa using (Rat.cast_le (K := R)).mpr h
  haveI : IsRealClosure ℚ R :=
    { toIsRealClosed := inferInstance, toIsOrderedModule := inferInstance,
      toIsAlgebraic := inferInstance }
  have := algEquiv_eq_refl_of_isRealClosure (F := ℚ) (AlgEquiv.ofRingEquiv (f := σ)
    fun q ↦ map_ratCast σ q)
  ext x
  exact DFunLike.congr_fun this x

end Cor39

end AIAttempt
