module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnitsCentre
public import SymPlGH.Literature.CompactOpeningRegularRepresentation
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Idempotents
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The literal central idempotents of a vacuum (Lemma 15.17)

See Lemma 15.17.

For a vacuum on the range of the projection `1` (`RangeCentre` with `e = 1`) in a monoidal linear dagger category:

* a **literal map** (`IsLiteral`) is an endomorphism `f` of the host that is the left and the right multiplication by
  the state `η f`, and that the self-passage passes literally on both legs; the literal maps whose adjoints are literal
  form a commutative subalgebra `literalAlg` of the endomorphisms (`isLiteral_comp`, `isLiteral_comm`; the product of
  two states commutes when one of them is central, `comp_stateRMul_eq`);
* with a faithful positive state on the host (`RowState`) the algebra is reduced (`literalAlg_isReduced`: a literal
  map of square zero vanishes, as `f f^*` then has zero adjoint square);
* a reduced finite-dimensional commutative algebra over `ℂ` has complete orthogonal nonzero idempotents, each
  spanning its ideal (`exists_minimal_idempotents`, from the product of the residue fields, each `ℂ`);
* **the literal units** (`RangeCentre.LiteralUnits`, `RangeCentre.literalUnits`): the states `p_i = η P_i` of these
  idempotents. They are orthogonal idempotents for the product summing to the unit, central, with self-adjoint left
  multiplications passed literally by the self-passage on both legs, and minimal: every literal map with literal
  adjoint acts on `p_i` by a scalar (`LiteralUnits.minimal`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Minimal idempotents of a reduced finite-dimensional commutative algebra -/

namespace SymPlGH.Evaluation.Odd.Structure

/-- **A reduced finite-dimensional commutative algebra over `ℂ` has complete orthogonal nonzero idempotents, each
spanning its ideal**: the preimages of the units of the residue fields at the maximal ideals, which are `ℂ`. -/
theorem exists_minimal_idempotents (A : Type*) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    [IsReduced A] : ∃ (n : ℕ) (P : Fin n → A), CompleteOrthogonalIdempotents P ∧ (∀ i, P i ≠ 0) ∧
      ∀ i a, ∃ c : ℂ, P i * a = c • P i := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  have : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let φ := (IsArtinianRing.equivPi A).toRingEquiv
  let Q : MaximalSpectrum A → A := fun I => φ.symm (Pi.single I 1)
  have hQ : CompleteOrthogonalIdempotents Q :=
    (CompleteOrthogonalIdempotents.single (fun I : MaximalSpectrum A => A ⧸ I.asIdeal)).map φ.symm.toRingHom
  let eqv := Fintype.equivFin (MaximalSpectrum A)
  refine ⟨Fintype.card (MaximalSpectrum A), fun i => Q (eqv.symm i),
    (CompleteOrthogonalIdempotents.equiv eqv.symm).2 hQ, ?_, ?_⟩
  · intro i h
    have h1 : (Pi.single (eqv.symm i) (1 : A ⧸ (eqv.symm i).asIdeal) :
        ∀ I : MaximalSpectrum A, A ⧸ I.asIdeal) = 0 := by
      have := congrArg φ h
      simp [Q] at this
    have h2 := congrFun h1 (eqv.symm i)
    simp at h2
  · intro i a
    set I := eqv.symm i
    have : Algebra.IsIntegral ℂ (A ⧸ I.asIdeal) := Algebra.IsIntegral.of_finite ℂ _
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ I.asIdeal)).2
      (Ideal.Quotient.mk I.asIdeal a)
    refine ⟨c, φ.injective ?_⟩
    funext J
    rw [Algebra.smul_def, map_mul, map_mul]
    by_cases hJ : J = I
    · subst hJ
      simp only [Q, I, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same, one_mul, mul_one]
      exact hc.symm
    · simp only [Q, I, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_of_ne hJ, zero_mul, mul_zero]

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair (lact ract lact_natural lact_unit lact_tensor whiskerLeft_lact)
open SymPlGH.Evaluation.Symmetric (sepMorW)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### The right multiplication by a state -/

section StateRMul

variable {H : C} {mul : H ⊗ H ⟶ H}

/-- **A composite of right multiplications is the right multiplication by the product of the states.** -/
theorem stateRMul_comp (assoc : (mul ▷ H) ≫ mul = (α_ H H H).hom ≫ (H ◁ mul) ≫ mul) (x y : 𝟙_ C ⟶ H) :
    stateRMul mul x ≫ stateRMul mul y = stateRMul mul (x ≫ stateRMul mul y) := by
  conv_rhs => rw [stateRMul, MonoidalCategory.whiskerLeft_comp, Category.assoc, stateRMul_mul_right assoc y]
  simp only [stateRMul, Category.assoc]

/-- Right multiplication by states is homogeneous. -/
theorem stateRMul_smul (c : ℂ) (x : 𝟙_ C ⟶ H) : stateRMul mul (c • x) = c • stateRMul mul x := by
  rw [stateRMul, stateRMul, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- **The two products of two states agree**: `x ≫ (a ↦ m(a ⊗ y)) = y ≫ (a ↦ m(x ⊗ a)) = m(x ⊗ y)`. -/
theorem comp_stateRMul_eq (x y : 𝟙_ C ⟶ H) : x ≫ stateRMul mul y = y ≫ stateLMul mul x := by
  unfold stateRMul stateLMul
  rw [rightUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, unitors_inv_equal,
    whisker_exchange_assoc]

end StateRMul

/-! ### Literal maps of a vacuum -/

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-- **A literal map of the vacuum**: the left and the right multiplication by the state `η f`, passed literally by
the self-passage on both legs. -/
structure IsLiteral (f : H ⟶ H) : Prop where
  lmul : stateLMul B.mul (B.unit ≫ f) = f
  rmul : stateRMul B.mul (B.unit ≫ f) = f
  self_left : (f ▷ H) ≫ B.self = B.self ≫ (H ◁ f)
  self_right : (H ◁ f) ≫ B.self = B.self ≫ (f ▷ H)

variable {B}

/-- Literal maps are closed under composition. -/
theorem isLiteral_comp {f g : H ⟶ H} (hf : B.IsLiteral f) (hg : B.IsLiteral g) : B.IsLiteral (f ≫ g) where
  lmul := by
    have e : B.unit ≫ f ≫ g = (B.unit ≫ f) ≫ stateLMul B.mul (B.unit ≫ g) := by
      rw [hg.lmul, Category.assoc]
    rw [e, ← stateLMul_comp B.mul_assoc, hf.lmul, hg.lmul]
  rmul := by
    have e : B.unit ≫ f ≫ g = (B.unit ≫ f) ≫ stateRMul B.mul (B.unit ≫ g) := by
      rw [hg.rmul, Category.assoc]
    rw [e, ← stateRMul_comp B.mul_assoc, hf.rmul, hg.rmul]
  self_left := by
    rw [comp_whiskerRight, Category.assoc, hg.self_left, ← Category.assoc, hf.self_left, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  self_right := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg.self_right, ← Category.assoc, hf.self_right,
      Category.assoc, comp_whiskerRight]

/-- If the unit projection is the identity, the identity is literal. -/
theorem isLiteral_id (he : B.e = 𝟙 H) : B.IsLiteral (𝟙 H) where
  lmul := by rw [Category.comp_id, stateLMul, B.unit_mul, he]
  rmul := by rw [Category.comp_id, stateRMul, B.mul_unit, he]
  self_left := by simp
  self_right := by simp

/-- Literal maps are closed under sums. -/
theorem isLiteral_add {f g : H ⟶ H} (hf : B.IsLiteral f) (hg : B.IsLiteral g) : B.IsLiteral (f + g) where
  lmul := by rw [Preadditive.comp_add, stateLMul_add, hf.lmul, hg.lmul]
  rmul := by rw [Preadditive.comp_add, stateRMul_add, hf.rmul, hg.rmul]
  self_left := by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf.self_left, hg.self_left,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  self_right := by
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, hf.self_right, hg.self_right,
      MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]

/-- Literal maps are closed under scalar multiples. -/
theorem isLiteral_smul (c : ℂ) {f : H ⟶ H} (hf : B.IsLiteral f) : B.IsLiteral (c • f) where
  lmul := by rw [Linear.comp_smul, stateLMul_smul, hf.lmul]
  rmul := by rw [Linear.comp_smul, stateRMul_smul, hf.rmul]
  self_left := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf.self_left, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul]
  self_right := by
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf.self_right, MonoidalLinear.smul_whiskerRight,
      Linear.comp_smul]

/-- **Literal maps commute**: `f g = L_x L_y = L_(x L_y)` and `x L_y = x R_y = y L_x`. -/
theorem isLiteral_comm {f g : H ⟶ H} (hf : B.IsLiteral f) (hg : B.IsLiteral g) : f ≫ g = g ≫ f := by
  have h1 : f ≫ g = stateLMul B.mul ((B.unit ≫ f) ≫ stateLMul B.mul (B.unit ≫ g)) := by
    rw [← stateLMul_comp B.mul_assoc, hf.lmul, hg.lmul]
  have h2 : g ≫ f = stateLMul B.mul ((B.unit ≫ g) ≫ stateLMul B.mul (B.unit ≫ f)) := by
    rw [← stateLMul_comp B.mul_assoc, hf.lmul, hg.lmul]
  rw [h1, h2]
  congr 1
  conv_lhs => rw [hg.lmul, ← hg.rmul]
  rw [comp_stateRMul_eq, hf.lmul]

/-! ### The algebra of literal maps with literal adjoints -/

variable (B)

/-- **The algebra of the literal maps with literal adjoints** in the endomorphisms of the host. -/
def literalAlg (he : B.e = 𝟙 H) : Subalgebra ℂ (End H) where
  carrier := {a | B.IsLiteral a.asHom ∧ B.IsLiteral (D.adjoint a.asHom)}
  mul_mem' {a b} ha hb := by
    refine ⟨isLiteral_comp hb.1 ha.1, ?_⟩
    show B.IsLiteral (D.adjoint (b.asHom ≫ a.asHom))
    rw [D.adjoint_comp]
    exact isLiteral_comp ha.2 hb.2
  add_mem' {a b} ha hb := by
    refine ⟨isLiteral_add ha.1 hb.1, ?_⟩
    show B.IsLiteral (D.adjoint (a.asHom + b.asHom))
    rw [map_add]
    exact isLiteral_add ha.2 hb.2
  algebraMap_mem' c := by
    have e : (algebraMap ℂ (End H) c).asHom = c • 𝟙 H := by
      rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom]
      rfl
    refine ⟨?_, ?_⟩
    · show B.IsLiteral (algebraMap ℂ (End H) c).asHom
      rw [e]
      exact isLiteral_smul c (isLiteral_id he)
    · show B.IsLiteral (D.adjoint (algebraMap ℂ (End H) c).asHom)
      rw [e, map_smulₛₗ, D.adjoint_id]
      exact isLiteral_smul _ (isLiteral_id he)

variable {B}

variable (B) in
/-- **The algebra of literal maps is commutative.** -/
instance literalAlg_commRing (he : B.e = 𝟙 H) : CommRing (B.literalAlg he) :=
  { (inferInstance : Ring (B.literalAlg he)) with
    mul_comm := fun a b => Subtype.ext (End.ext (isLiteral_comm b.2.1 a.2.1)) }

/-! ### Reducedness from a faithful positive state -/

variable (B) in
/-- **The algebra of literal maps is reduced** with a faithful positive state on the host: for a literal `T` of
square zero, `b = T T^*` has `b b^* = T T T^* T^* = 0` (literal maps commute), so `b = 0` and then `T = 0`. -/
theorem literalAlg_isReduced (he : B.e = 𝟙 H) (rows : D.toComplexDagger.RowState H) :
    IsReduced (B.literalAlg he) := by
  refine (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun a ha => ?_
  have hT : a.1.asHom ≫ a.1.asHom = 0 := by
    have h := congrArg (fun x : B.literalAlg he => x.1.asHom) ha
    simpa [pow_two] using h
  have hc : a.1.asHom ≫ D.adjoint a.1.asHom = D.adjoint a.1.asHom ≫ a.1.asHom := isLiteral_comm a.2.1 a.2.2
  have hb : (a.1.asHom ≫ D.adjoint a.1.asHom) ≫ D.adjoint (a.1.asHom ≫ D.adjoint a.1.asHom) = 0 := by
    rw [D.adjoint_comp, D.adjoint_adjoint]
    calc (a.1.asHom ≫ D.adjoint a.1.asHom) ≫ a.1.asHom ≫ D.adjoint a.1.asHom
        = a.1.asHom ≫ (D.adjoint a.1.asHom ≫ a.1.asHom) ≫ D.adjoint a.1.asHom := by
          simp only [Category.assoc]
      _ = (a.1.asHom ≫ a.1.asHom) ≫ D.adjoint a.1.asHom ≫ D.adjoint a.1.asHom := by
          rw [← hc]; simp only [Category.assoc]
      _ = 0 := by rw [hT, Limits.zero_comp]
  have h0 : a.1.asHom ≫ D.adjoint a.1.asHom = 0 := rows.faithful H _ (by rw [hb, map_zero])
  have h1 : a.1.asHom = 0 := rows.faithful H _ (by rw [h0, map_zero])
  exact Subtype.ext (End.ext h1)

variable (B) in
/-- The literal algebra is finite dimensional. -/
theorem literalAlg_finiteDimensional (he : B.e = 𝟙 H) [fin : FiniteDimensional ℂ (H ⟶ H)] :
    FiniteDimensional ℂ (B.literalAlg he) := by
  have : FiniteDimensional ℂ (End H) := Module.Finite.equiv (End.linearEquiv (R := ℂ)).symm
  exact FiniteDimensional.finiteDimensional_submodule (Subalgebra.toSubmodule (B.literalAlg he))

/-! ### The literal units -/

variable (B) in
/-- **The literal units of a vacuum on the projection `1`** (Lemma 15.17): nonzero states, orthogonal idempotents
for the product summing to the unit, whose left multiplications are literal, self-adjoint and minimal: every literal
map with literal adjoint acts on each of them by a scalar. -/
structure LiteralUnits (n : ℕ) where
  p : Fin n → (𝟙_ C ⟶ H)
  prod : ∀ i j, p j ≫ stateLMul B.mul (p i) = if i = j then p i else 0
  sum : ∑ i, p i = B.unit
  ne_zero : ∀ i, p i ≠ 0
  literal : ∀ i, B.IsLiteral (stateLMul B.mul (p i))
  adj : ∀ i, D.adjoint (stateLMul B.mul (p i)) = stateLMul B.mul (p i)
  minimal : ∀ i (f : H ⟶ H), B.IsLiteral f → B.IsLiteral (D.adjoint f) →
    ∃ c : ℂ, f ≫ stateLMul B.mul (p i) = c • stateLMul B.mul (p i)

/-- A nonzero literal idempotent with literal adjoint on which every literal map with literal adjoint acts by a
scalar is self-adjoint: `T^* T = c T` with `c ≠ 0` by positivity, `T^* T = c̄ T^*` by taking adjoints, so
`c T = T T^* T = c̄ c T`, `c = 1` and `T = T^*`. -/
theorem adjoint_eq_of_minimal (rows : D.toComplexDagger.RowState H) {T : H ⟶ H} (hT : B.IsLiteral T)
    (hT' : B.IsLiteral (D.adjoint T)) (hidem : T ≫ T = T) (hne : T ≠ 0) {c : ℂ}
    (hc : D.adjoint T ≫ T = c • T) : D.adjoint T = T := by
  have hc' : D.adjoint T ≫ T = (starRingEnd ℂ) c • D.adjoint T := by
    have h := congrArg D.adjoint hc
    rw [D.adjoint_comp, D.adjoint_adjoint, map_smulₛₗ] at h
    exact h
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    have hS : D.adjoint T = 0 := rows.faithful H _ (by rw [D.adjoint_adjoint, hc, map_zero])
    exact hne (by rw [← D.adjoint_adjoint T, hS, map_zero])
  have hcomm : T ≫ D.adjoint T = D.adjoint T ≫ T := isLiteral_comm hT hT'
  have key : c • T = ((starRingEnd ℂ) c * c) • T := by
    calc c • T = T ≫ D.adjoint T ≫ T := by
          rw [← Category.assoc, hcomm, Category.assoc, hidem, hc]
      _ = T ≫ ((starRingEnd ℂ) c • D.adjoint T) := by rw [hc']
      _ = ((starRingEnd ℂ) c * c) • T := by
          rw [Linear.comp_smul, hcomm, hc, smul_smul]
  have hconj : (starRingEnd ℂ) c = 1 := by
    have h2 : (c - (starRingEnd ℂ) c * c) • T = 0 := by rw [sub_smul, key, sub_self]
    have h3 : c - (starRingEnd ℂ) c * c = 0 := (smul_eq_zero.mp h2).resolve_right hne
    have h4 : c * (1 - (starRingEnd ℂ) c) = 0 := by rw [← h3]; ring
    have h5 := (mul_eq_zero.mp h4).resolve_left hc0
    exact (sub_eq_zero.mp h5).symm
  have hc1 : c = 1 := by
    have h := congrArg (starRingEnd ℂ) hconj
    rwa [Complex.conj_conj, map_one] at h
  rw [hc1, one_smul] at hc
  rw [hconj, one_smul] at hc'
  rw [← hc', hc]

variable (B) in
/-- **The literal units exist** with a faithful positive state on the host and finite-dimensional endomorphisms: the
minimal idempotents of the literal algebra (`exists_minimal_idempotents`), read at the unit. -/
theorem exists_literalUnits (he : B.e = 𝟙 H) (rows : D.toComplexDagger.RowState H)
    [fin : FiniteDimensional ℂ (H ⟶ H)] : ∃ n, Nonempty (B.LiteralUnits n) := by
  classical
  have := literalAlg_isReduced B he rows
  have := literalAlg_finiteDimensional B he
  obtain ⟨n, P, hP, hne, hmin⟩ := exists_minimal_idempotents (B.literalAlg he)
  let T : Fin n → (H ⟶ H) := fun i => (P i).1.asHom
  have hlit : ∀ i, B.IsLiteral (T i) := fun i => (P i).2.1
  have hL : ∀ i, stateLMul B.mul (B.unit ≫ T i) = T i := fun i => (hlit i).lmul
  have hmul : ∀ i j, T j ≫ T i = (P i * P j).1.asHom := fun i j => rfl
  have hTne : ∀ i, T i ≠ 0 := fun i h => hne i (Subtype.ext (End.ext h))
  have hidem : ∀ i, T i ≫ T i = T i := fun i => by
    rw [hmul, (hP.idem i).eq]
  have hmin' : ∀ i (f : H ⟶ H), B.IsLiteral f → B.IsLiteral (D.adjoint f) → ∃ c : ℂ, f ≫ T i = c • T i := by
    intro i f hf hf'
    obtain ⟨c, hc⟩ := hmin i ⟨End.of f, hf, hf'⟩
    refine ⟨c, ?_⟩
    have h := congrArg (fun x : B.literalAlg he => x.1.asHom) hc
    simpa [End.smul_asHom] using h
  refine ⟨n, ⟨⟨fun i => B.unit ≫ T i, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i j
    simp only [hL, Category.assoc, hmul]
    split_ifs with h
    · subst h
      rw [(hP.idem i).eq]
    · rw [hP.ortho h, show ((0 : B.literalAlg he) : End H).asHom = 0 from rfl, Limits.comp_zero]
  · have hs : ∑ i, T i = 𝟙 H := by
      have h := congrArg (fun x : B.literalAlg he => x.1.asHom) hP.complete
      simp only [AddSubmonoidClass.coe_finsetSum, End.sum_asHom] at h
      exact h
    rw [← Preadditive.comp_sum, hs, Category.comp_id]
  · intro i h
    apply hTne i
    rw [← hL i, h, stateLMul_zero]
  · intro i
    rw [hL]
    exact hlit i
  · intro i
    rw [hL]
    obtain ⟨c, hc⟩ := hmin' i (D.adjoint (T i)) (P i).2.2 (by rw [D.adjoint_adjoint]; exact hlit i)
    exact adjoint_eq_of_minimal rows (hlit i) (P i).2.2 (hidem i) (hTne i) hc
  · intro i f hf hf'
    rw [hL]
    exact hmin' i f hf hf'

variable (B) in
/-- **A choice of the number of literal units.** -/
def literalCount (he : B.e = 𝟙 H) (rows : D.toComplexDagger.RowState H) [fin : FiniteDimensional ℂ (H ⟶ H)] : ℕ :=
  (exists_literalUnits B he rows).choose

variable (B) in
/-- **A choice of the literal units.** -/
def literalUnits (he : B.e = 𝟙 H) (rows : D.toComplexDagger.RowState H) [fin : FiniteDimensional ℂ (H ⟶ H)] :
    B.LiteralUnits (B.literalCount he rows) :=
  Classical.choice (exists_literalUnits B he rows).choose_spec

/-! ### Literal units on the components of the unit, and their labelled sums -/

/-- The action of a self-adjoint arrow of the unit is self-adjoint. -/
theorem adjoint_lact_self {o : 𝟙_ C ⟶ 𝟙_ C} (hs : D.adjoint o = o) (X : C) : D.adjoint (lact o X) = lact o X := by
  have h1 : D.adjoint (λ_ X).inv = (λ_ X).hom := by rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  simp only [lact, D.adjoint_comp, D.adjoint_leftUnitor, D.adjoint_whiskerRight, hs, h1, Category.assoc]

namespace LiteralUnits

variable {he : B.e = 𝟙 H} {n : ℕ} (U : B.LiteralUnits n)

include he in
/-- The unit followed by the left multiplication by a state of the host is the state. -/
theorem unit_lmul_state (x : 𝟙_ C ⟶ H) : B.unit ≫ stateLMul B.mul x = x := by
  rw [unit_stateLMul, B.mul_unit, he, Category.comp_id]

include he in
/-- **A literal unit is central**: its left and its right multiplications agree. -/
theorem central (i : Fin n) : stateLMul B.mul (U.p i) = stateRMul B.mul (U.p i) := by
  have h := (U.literal i).rmul
  rw [unit_lmul_state (he := he)] at h
  exact h.symm

include he in
/-- **A literal unit lies on one component of the unit**: for a self-adjoint idempotent `o` of the unit whose left
multiplication on the host is literal, `o p_i` is `0` or `p_i` (minimality). -/
theorem comp_eq_or (i : Fin n) {o : 𝟙_ C ⟶ 𝟙_ C} (ho : o ≫ o = o) (hs : D.adjoint o = o)
    (hlit : B.IsLiteral (lact o H)) : o ≫ U.p i = 0 ∨ o ≫ U.p i = U.p i := by
  have hlit' : B.IsLiteral (D.adjoint (lact o H)) := by
    rwa [adjoint_lact_self hs]
  obtain ⟨c, hc⟩ := U.minimal i _ hlit hlit'
  have hop : o ≫ U.p i = c • U.p i := by
    have h := congrArg (fun f => B.unit ≫ f) hc
    simp only [Linear.comp_smul] at h
    have e1 : B.unit ≫ lact o H = o ≫ B.unit := by rw [← lact_natural, lact_unit]
    rw [unit_lmul_state (he := he), ← Category.assoc, e1, Category.assoc, unit_lmul_state (he := he)] at h
    exact h
  have hcc : c * c = c := by
    have h2 : (c * c - c) • U.p i = 0 := by
      rw [sub_smul, ← smul_smul, ← hop, ← Linear.comp_smul, ← hop, ← Category.assoc, ho, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (U.ne_zero i))
  have hc01 : c = 0 ∨ c = 1 := by
    have h3 : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with h0 | h1
  · left; rw [hop, h0, zero_smul]
  · right; rw [hop, h1, one_smul]

end LiteralUnits

/-- **The left multiplication by a projection of the unit acting equally on both sides of the host is literal.** -/
theorem isLiteral_lact (he : B.e = 𝟙 H) {o : 𝟙_ C ⟶ 𝟙_ C} (hlr : lact o H = ract o H) :
    B.IsLiteral (lact o H) where
  lmul := by
    have e1 : B.unit ≫ lact o H = o ≫ B.unit := by rw [← lact_natural, lact_unit]
    have e2 : (λ_ H).inv ≫ (o ▷ H) = lact o H ≫ (λ_ H).inv := by simp [lact]
    rw [e1, stateLMul, comp_whiskerRight]
    simp only [Category.assoc]
    rw [reassoc_of% e2, B.unit_mul, he, Category.comp_id]
  rmul := by
    have e1 : B.unit ≫ lact o H = o ≫ B.unit := by rw [← lact_natural, lact_unit]
    have e2 : (ρ_ H).inv ≫ (H ◁ o) = ract o H ≫ (ρ_ H).inv := by simp [ract]
    rw [e1, stateRMul, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [reassoc_of% e2, B.mul_unit, he, Category.comp_id, hlr]
  self_left := by
    rw [← lact_tensor, lact_natural, lact_tensor, whiskerLeft_lact, ← hlr]
  self_right := by
    rw [whiskerLeft_lact, ← hlr, ← lact_tensor, lact_natural, lact_tensor]

variable (B) in
/-- **The components of the unit with the block facts of the literal units on them** (Lemma 15.17: the block units of
squared norm `d_B` on each common unit component): self-adjoint orthogonal idempotents `o_j` of the unit summing to
`1`, each nonzero, the literal units lying on the components `o_(c i)` with `p_i η^* = d_B o_(c i)` and
`Z L_(p_i) = d_B⁻¹ p_i^* p_i`, and the unit of Gram `g · 1`. -/
structure ComponentData {n : ℕ} (k : ℕ) (U : B.LiteralUnits n) where
  o : Fin k → (𝟙_ C ⟶ 𝟙_ C)
  o_idem : ∀ j, o j ≫ o j = o j
  o_adj : ∀ j, D.adjoint (o j) = o j
  o_orth : ∀ j j', j ≠ j' → o j ≫ o j' = 0
  o_sum : ∑ j, o j = 𝟙 _
  o_ne : ∀ j, o j ≠ 0
  comp : Fin n → Fin k
  comp_p : ∀ i, o (comp i) ≫ U.p i = U.p i
  norm : ∀ i, U.p i ≫ D.adjoint B.unit = (B.dB : ℂ) • o (comp i)
  centre : ∀ i, sepMorW D B.mul B.unit B.self ≫ stateLMul B.mul (U.p i) =
    ((B.dB : ℂ))⁻¹ • (D.adjoint (U.p i) ≫ U.p i)
  gram : ℂ
  unit_gram : B.unit ≫ D.adjoint B.unit = gram • 𝟙 _

namespace ComponentData

variable {he : B.e = 𝟙 H} {n k : ℕ} {U : B.LiteralUnits n} (K : ComponentData B k U)

/-- A component kills the units on the other components. -/
theorem o_p (j : Fin k) (i : Fin n) : K.o j ≫ U.p i = if K.comp i = j then U.p i else 0 := by
  conv_lhs => rw [← K.comp_p i, ← Category.assoc]
  split_ifs with h
  · rw [h, K.o_idem, ← h, K.comp_p]
  · rw [K.o_orth j _ (Ne.symm h), Limits.zero_comp]

/-- The unit cut by a component is the sum of the units on it. -/
theorem o_unit (j : Fin k) : K.o j ≫ B.unit = ∑ i ∈ Finset.univ.filter (fun i => K.comp i = j), U.p i := by
  rw [← U.sum, Preadditive.comp_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => K.o_p j i

/-- **Every component carries `g / d_B` units**: `d_B n_j o_j = o_j η η^* = g o_j`. -/
theorem count (j : Fin k) :
    ((Finset.univ.filter (fun i => K.comp i = j)).card : ℂ) * (B.dB : ℂ) = K.gram := by
  have h1 : (K.o j ≫ B.unit) ≫ D.adjoint B.unit = K.gram • K.o j := by
    rw [Category.assoc, K.unit_gram, Linear.comp_smul, Category.comp_id]
  rw [K.o_unit j, Preadditive.sum_comp,
    Finset.sum_congr rfl (fun i hi => by rw [K.norm i, (Finset.mem_filter.mp hi).2]), Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at h1
  have h2 : (((Finset.univ.filter (fun i => K.comp i = j)).card : ℂ) * (B.dB : ℂ) - K.gram) • K.o j = 0 := by
    rw [sub_smul, h1, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (K.o_ne j))

/-- **The components carry equally many units.** -/
theorem card_eq (j j' : Fin k) :
    Fintype.card {i // K.comp i = j} = Fintype.card {i // K.comp i = j'} := by
  have hdB : (B.dB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.dB_pos.ne'
  have h := (K.count j).trans (K.count j').symm
  rw [Fintype.card_subtype, Fintype.card_subtype]
  exact_mod_cast mul_right_cancel₀ hdB h

/-! ### The labelled sums -/

section Labelled

/-- The number of units on every component (`0` when there is no component). -/
def blockCount : ℕ := if h : 0 < k then Fintype.card {i // K.comp i = ⟨0, h⟩} else 0

/-- Each component has exactly `blockCount` indices. -/
theorem card_eq_blockCount (j : Fin k) : Fintype.card {i // K.comp i = j} = K.blockCount := by
  unfold blockCount
  split
  · exact K.card_eq j _
  · exact absurd j.pos ‹_›

/-- **A labelling of the units on a component.** -/
def label (j : Fin k) : Fin K.blockCount ≃ {i // K.comp i = j} :=
  (Fintype.equivFinOfCardEq (K.card_eq_blockCount j)).symm

/-- **The labelled sum of the units**: `q_a = Σ_j p_(σ_j a)`, one unit on every component. -/
def labelled (a : Fin K.blockCount) : 𝟙_ C ⟶ H := ∑ j, U.p (K.label j a).1

end Labelled

end ComponentData

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
