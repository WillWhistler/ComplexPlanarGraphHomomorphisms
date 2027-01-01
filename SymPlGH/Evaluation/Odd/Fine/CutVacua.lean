module

public import SymPlGH.Evaluation.Odd.Fine.CutCrossings

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacua of the two strands of a cut (Lemmas 15.16 and 15.17)

Lemma 15.16 (the vacuum reader and its rows; `D_0` and `A_0` are special dagger Frobenius subalgebras, with the
products `s_R^(1/2) μ` and `s_L^(1/2) μ` restricted), Lemma 15.17 (the vacuum `C_0 = D_0 ⊗_τ A_0` and the
symmetric family of the total-zero words).

The vacuum of a cut uses of each strand only its vacuum projection and the rows of Lemma 15.16 at the vacuum:

* `VacuumStrand`: a special dagger Frobenius algebra `A` with a nonzero self-adjoint idempotent `P` (the vacuum
  reader), the unit in its range, the exposed row `μ (P ⊗ 1) μ^* = s⁻¹`, the vacuum row `μ (P ⊗ P) μ^* = s⁻¹ P`,
  the vacuum closed under the product with the vacuum on the left, and `P` symmetric under the cup `η μ^*`;
  `StrandComponent.toVacuum` is the vacuum of an opened strand component, the closure being the fusion of its
  positions (`StrandComponent.vac_closed`);
* `CutVacua`: the vacua of the two strands, `strand true` giving the first factor of the host and `strand false`
  the second, with a unitary passage `τ` of the second strand through the first keeping the two vacuum projections;
  `CutStrands.toVacua`;
* `VacuumCrossings`: the passages of the two strands through every object (`VacuumDetectors`) with the laws of
  `CutCrossings` in which only the vacuum projections enter: the twist and its adjoint, the naturality in the
  passed slot for the products, the units, the vacuum projections and the passages of both strands, in the passing
  slot the unit flip, the product law and the covariance of the vacuum projection, the trivial monodromy of each
  vacuum with its own strand, and the closed arrows natural for both strands scalars; `CutCrossings.toVacuum`, on
  the passages `CutCrossingsCore.toVacuumDetectors`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

attribute [local instance] StrandComponent.positionGroup

/-- **The vacuum of a strand** (Lemma 15.16): a special dagger Frobenius algebra with its vacuum reader `P`,
the unit in the vacuum, the exposed row and the vacuum row at the vacuum, the vacuum closed under the
product with the vacuum on the left, and `P` its own mate under the cup. -/
structure VacuumStrand (D : MonoidalDagger C) where
  A : FrobeniusAlgebra D
  P : A.obj ⟶ A.obj
  s : ℕ
  s_pos : 0 < s
  adj : D.adjoint P = P
  idem : P ≫ P = P
  ne_zero : P ≠ 0
  unit_vac : A.unit ≫ P = A.unit
  exposed : D.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = ((s : ℂ))⁻¹ • 𝟙 A.obj
  vacuum : D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = ((s : ℂ))⁻¹ • P
  closed : (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul
  cupVacuum : (A.unit ≫ D.adjoint A.mul) ≫ (P ▷ A.obj) = (A.unit ≫ D.adjoint A.mul) ≫ (A.obj ◁ P)

section Rows

variable (rows : ∀ X : C, D.toComplexDagger.RowState X)

include rows in
/-- An arrow whose composite with its adjoint vanishes is zero (the faithful states). -/
private theorem eq_zero_of_comp_adjoint {X Y : C} {f : X ⟶ Y} (h : f ≫ D.adjoint f = 0) : f = 0 :=
  (rows X).faithful Y f (by rw [h, map_zero])

include rows in
private theorem eq_zero_of_adjoint_comp {X Y : C} {f : X ⟶ Y} (h : D.adjoint f ≫ f = 0) : f = 0 := by
  have h' : D.adjoint f ≫ D.adjoint (D.adjoint f) = 0 := by rw [D.adjoint_adjoint]; exact h
  rw [← D.adjoint_adjoint f, eq_zero_of_comp_adjoint rows h', map_zero]

variable (A : FrobeniusAlgebra D) {P : A.obj ⟶ A.obj} {c : ℂ} (adj : D.adjoint P = P) (idem : P ≫ P = P)
include adj idem

/-- The complement of a self-adjoint idempotent. -/
private theorem compl_laws :
    D.adjoint (𝟙 A.obj - P) = 𝟙 A.obj - P ∧ (𝟙 A.obj - P) ≫ (𝟙 A.obj - P) = 𝟙 A.obj - P ∧
      (𝟙 A.obj - P) ≫ P = 0 ∧ P ≫ (𝟙 A.obj - P) = 0 := by
  refine ⟨by rw [map_sub, D.adjoint_id, adj], ?_, ?_, ?_⟩
  · rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id, idem, sub_self, sub_zero]
  · rw [Preadditive.sub_comp, Category.id_comp, idem, sub_self]
  · rw [Preadditive.comp_sub, Category.comp_id, idem, sub_self]

include rows in
/-- **The vacuum is closed under the product with the vacuum on the left**, from the exposed row
`μ (P ⊗ 1) μ^* = c` and the vacuum row `μ (P ⊗ P) μ^* = c P`: the two cross terms have vanishing squares. -/
theorem VacuumStrand.closed_of_exposed (exposed : D.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = c • 𝟙 A.obj)
    (vacuum : D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = c • P) :
    (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul := by
  obtain ⟨hQadj, hQQ, hQP, hPQ'⟩ := compl_laws A adj idem
  set Q : A.obj ⟶ A.obj := 𝟙 A.obj - P with hQ
  have hten : P ⊗ₘ Q = P ⊗ₘ 𝟙 A.obj - P ⊗ₘ P := by
    rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.tensor_add, hQ, sub_add_cancel]
  have row : D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul = c • Q := by
    rw [hten, Preadditive.sub_comp, Preadditive.comp_sub, tensorHom_id, exposed, vacuum, hQ, smul_sub]
  have hT : (P ⊗ₘ Q) ≫ A.mul ≫ P = 0 := by
    apply eq_zero_of_adjoint_comp rows
    rw [D.adjoint_comp, D.adjoint_comp, adj, adjoint_tensorHom', adj, hQadj]
    have e1 : (P ⊗ₘ Q) ≫ (P ⊗ₘ Q) = P ⊗ₘ Q := by rw [tensorHom_comp_tensorHom, idem, hQQ]
    simp only [Category.assoc]
    rw [reassoc_of% e1, show D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul ≫ P =
      (D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul) ≫ P by simp only [Category.assoc], row, Linear.smul_comp, hQP,
      smul_zero, Limits.comp_zero]
  have hT' : (P ⊗ₘ P) ≫ A.mul ≫ Q = 0 := by
    apply eq_zero_of_adjoint_comp rows
    rw [D.adjoint_comp, D.adjoint_comp, hQadj, adjoint_tensorHom', adj]
    have e1 : (P ⊗ₘ P) ≫ (P ⊗ₘ P) = P ⊗ₘ P := by rw [tensorHom_comp_tensorHom, idem]
    simp only [Category.assoc]
    rw [reassoc_of% e1, show D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul ≫ Q =
      (D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul) ≫ Q by simp only [Category.assoc], vacuum, Linear.smul_comp, hPQ',
      smul_zero, Limits.comp_zero]
  have h1 : P ⊗ₘ 𝟙 A.obj = P ⊗ₘ P + P ⊗ₘ Q := by rw [hten]; abel
  calc (P ⊗ₘ 𝟙 A.obj) ≫ A.mul ≫ P = (P ⊗ₘ P) ≫ A.mul ≫ P := by rw [h1, Preadditive.add_comp, hT, add_zero]
    _ = (P ⊗ₘ P) ≫ A.mul ≫ (P + Q) := by rw [Preadditive.comp_add, Preadditive.comp_add, hT', add_zero]
    _ = (P ⊗ₘ P) ≫ A.mul := by rw [hQ, add_sub_cancel, Category.comp_id]

include rows in
/-- **The vacuum reader is symmetric under the cup**, from the exposed rows on both sides, the vacuum row and the
unit in the vacuum: the cup cut by `P` on one leg and by its complement on the other has vanishing norm. -/
theorem VacuumStrand.cupVacuum_of_exposed (unit_vac : A.unit ≫ P = A.unit)
    (exposed : D.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = c • 𝟙 A.obj)
    (exposedRight : D.adjoint A.mul ≫ (A.obj ◁ P) ≫ A.mul = c • 𝟙 A.obj)
    (vacuum : D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = c • P) :
    (A.unit ≫ D.adjoint A.mul) ≫ (P ▷ A.obj) = (A.unit ≫ D.adjoint A.mul) ≫ (A.obj ◁ P) := by
  obtain ⟨hQadj, hQQ, hQP, hPQ'⟩ := compl_laws A adj idem
  set Q : A.obj ⟶ A.obj := 𝟙 A.obj - P with hQ
  have hten : P ⊗ₘ Q = P ⊗ₘ 𝟙 A.obj - P ⊗ₘ P := by
    rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.tensor_add, hQ, sub_add_cancel]
  have hten' : Q ⊗ₘ P = 𝟙 A.obj ⊗ₘ P - P ⊗ₘ P := by
    rw [eq_sub_iff_add_eq, ← MonoidalPreadditive.add_tensor, hQ, sub_add_cancel]
  have rowL : D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul = c • Q := by
    rw [hten, Preadditive.sub_comp, Preadditive.comp_sub, tensorHom_id, exposed, vacuum, hQ, smul_sub]
  have rowR : D.adjoint A.mul ≫ (Q ⊗ₘ P) ≫ A.mul = c • Q := by
    rw [hten', Preadditive.sub_comp, Preadditive.comp_sub, id_tensorHom, exposedRight, vacuum, hQ, smul_sub]
  have hunitQ : A.unit ≫ Q = 0 := by rw [hQ, Preadditive.comp_sub, Category.comp_id, unit_vac, sub_self]
  have cut : ∀ {X : A.obj ⟶ A.obj}, D.adjoint X = X → X ≫ X = X →
      D.adjoint A.mul ≫ (P ⊗ₘ X) ≫ A.mul = c • Q ∨ D.adjoint A.mul ≫ (X ⊗ₘ P) ≫ A.mul = c • Q → True :=
    fun _ _ _ => trivial
  clear cut
  have f1 : (A.unit ≫ D.adjoint A.mul) ≫ (P ⊗ₘ Q) = 0 := by
    apply eq_zero_of_comp_adjoint rows
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, adjoint_tensorHom', adj, hQadj]
    have e1 : (P ⊗ₘ Q) ≫ (P ⊗ₘ Q) = P ⊗ₘ Q := by rw [tensorHom_comp_tensorHom, idem, hQQ]
    simp only [Category.assoc]
    rw [reassoc_of% e1, show A.unit ≫ D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul ≫ D.adjoint A.unit =
      A.unit ≫ (D.adjoint A.mul ≫ (P ⊗ₘ Q) ≫ A.mul) ≫ D.adjoint A.unit by simp only [Category.assoc], rowL,
      Linear.smul_comp, Linear.comp_smul, ← Category.assoc, hunitQ, Limits.zero_comp, smul_zero]
  have f2 : (A.unit ≫ D.adjoint A.mul) ≫ (Q ⊗ₘ P) = 0 := by
    apply eq_zero_of_comp_adjoint rows
    rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, adjoint_tensorHom', adj, hQadj]
    have e1 : (Q ⊗ₘ P) ≫ (Q ⊗ₘ P) = Q ⊗ₘ P := by rw [tensorHom_comp_tensorHom, idem, hQQ]
    simp only [Category.assoc]
    rw [reassoc_of% e1, show A.unit ≫ D.adjoint A.mul ≫ (Q ⊗ₘ P) ≫ A.mul ≫ D.adjoint A.unit =
      A.unit ≫ (D.adjoint A.mul ≫ (Q ⊗ₘ P) ≫ A.mul) ≫ D.adjoint A.unit by simp only [Category.assoc], rowR,
      Linear.smul_comp, Linear.comp_smul, ← Category.assoc, hunitQ, Limits.zero_comp, smul_zero]
  have hL : P ▷ A.obj = P ⊗ₘ P + P ⊗ₘ Q := by rw [hten, ← tensorHom_id]; abel
  have hR : A.obj ◁ P = P ⊗ₘ P + Q ⊗ₘ P := by rw [hten', ← id_tensorHom]; abel
  rw [hL, hR, Preadditive.comp_add, Preadditive.comp_add, f1, f2]

end Rows

/-- **The vacuum is closed under the product with the vacuum on the left** (Lemma 15.16):
`(Π_0 ⊗ 1) m Π_0 = (Π_0 ⊗ Π_0) m`. -/
theorem StrandComponent.vac_closed {R : PositiveRead D} (K : StrandComponent R) :
    (K.proj K.vac ⊗ₘ 𝟙 K.A.obj) ≫ K.A.mul ≫ K.proj K.vac = (K.proj K.vac ⊗ₘ K.proj K.vac) ≫ K.A.mul := by
  obtain ⟨h0, -, -⟩ := K.positionGroup_spec
  rw [← h0]
  have term : ∀ g, (K.proj 0 ⊗ₘ K.proj g) ≫ K.A.mul ≫ K.proj 0 =
      if g = 0 then (K.proj 0 ⊗ₘ K.proj 0) ≫ K.A.mul else 0 := by
    intro g
    have e := K.fusion_mul 0 g
    rw [zero_add] at e
    calc (K.proj 0 ⊗ₘ K.proj g) ≫ K.A.mul ≫ K.proj 0
        = ((K.proj 0 ⊗ₘ K.proj g) ≫ K.A.mul ≫ K.proj g) ≫ K.proj 0 := by
          rw [e]; simp only [Category.assoc]
      _ = (K.proj 0 ⊗ₘ K.proj g) ≫ K.A.mul ≫ (K.proj g ≫ K.proj 0) := by simp only [Category.assoc]
      _ = if g = 0 then (K.proj 0 ⊗ₘ K.proj 0) ≫ K.A.mul else 0 := by
          rw [K.mul]
          by_cases hg : g = 0
          · subst hg
            rw [ite_eq_left rfl, ite_eq_left rfl, ← e]
          · rw [ite_eq_right hg, ite_eq_right hg, Limits.comp_zero, Limits.comp_zero]
  calc (K.proj 0 ⊗ₘ 𝟙 K.A.obj) ≫ K.A.mul ≫ K.proj 0
      = ∑ g, (K.proj 0 ⊗ₘ K.proj g) ≫ K.A.mul ≫ K.proj 0 := by
        rw [← K.sum, CategoryTheory.tensor_sum, Preadditive.sum_comp]
    _ = (K.proj 0 ⊗ₘ K.proj 0) ≫ K.A.mul := by
        simp only [term]
        rw [Finset.sum_ite_eq' Finset.univ (0 : K.ι), ite_eq_left (Finset.mem_univ _)]

/-- **The vacuum of an opened strand component**: its vacuum reader with the rows of Lemma 15.16 at the vacuum. -/
def StrandComponent.toVacuum {R : PositiveRead D} (K : StrandComponent R) : VacuumStrand D where
  A := K.A
  P := K.proj K.vac
  s := K.s
  s_pos := K.s_pos
  adj := K.adj K.vac
  idem := (K.mul K.vac K.vac).trans (ite_eq_left rfl)
  ne_zero := K.proj_ne_zero K.vac
  unit_vac := K.unit_vac
  exposed := K.exposed K.vac
  vacuum := K.vacuum K.vac
  closed := K.vac_closed
  cupVacuum := K.cupVacuum

/-- **The vacuum of a strand from its rows** (Lemma 15.16): a special dagger Frobenius algebra with a nonzero
self-adjoint idempotent `P`, the unit in its range, the exposed rows `μ (P ⊗ 1) μ^* = μ (1 ⊗ P) μ^* = s⁻¹` and the
vacuum row `μ (P ⊗ P) μ^* = s⁻¹ P`; the closure of the vacuum and the symmetry of `P` under the cup follow by the
faithful states. -/
def VacuumStrand.ofRows (rows : ∀ X : C, D.toComplexDagger.RowState X) (A : FrobeniusAlgebra D)
    (P : A.obj ⟶ A.obj) (s : ℕ) (s_pos : 0 < s) (adj : D.adjoint P = P) (idem : P ≫ P = P) (ne_zero : P ≠ 0)
    (unit_vac : A.unit ≫ P = A.unit)
    (exposed : D.adjoint A.mul ≫ (P ▷ A.obj) ≫ A.mul = ((s : ℂ))⁻¹ • 𝟙 A.obj)
    (exposedRight : D.adjoint A.mul ≫ (A.obj ◁ P) ≫ A.mul = ((s : ℂ))⁻¹ • 𝟙 A.obj)
    (vacuum : D.adjoint A.mul ≫ (P ⊗ₘ P) ≫ A.mul = ((s : ℂ))⁻¹ • P) : VacuumStrand D where
  A := A
  P := P
  s := s
  s_pos := s_pos
  adj := adj
  idem := idem
  ne_zero := ne_zero
  unit_vac := unit_vac
  exposed := exposed
  vacuum := vacuum
  closed := VacuumStrand.closed_of_exposed rows A adj idem exposed vacuum
  cupVacuum := VacuumStrand.cupVacuum_of_exposed rows A adj idem unit_vac exposed exposedRight vacuum

/-- **The vacua of the two strands of a cut** (Lemma 15.16, Lemma 15.17): the vacuum of each strand (`strand true`
giving the first factor of the host, `strand false` the second) and a unitary passage `τ` of the second strand
through the first keeping the two vacuum projections. -/
structure CutVacua (D : MonoidalDagger C) where
  strand : Bool → VacuumStrand D
  τ : (strand false).A.obj ⊗ (strand true).A.obj ⟶ (strand true).A.obj ⊗ (strand false).A.obj
  τ_unitary : D.adjoint τ ≫ τ = 𝟙 _
  τ_cov : ((strand false).P ⊗ₘ (strand true).P) ≫ τ = τ ≫ ((strand true).P ⊗ₘ (strand false).P)

namespace CutVacua

variable (K : CutVacua D)

/-- The vacuum of the first strand. -/
abbrev KR : VacuumStrand D := K.strand true

/-- The vacuum of the second strand. -/
abbrev KL : VacuumStrand D := K.strand false

/-- The host: the first strand tensored with the second. -/
abbrev hostObj : C := K.KR.A.obj ⊗ K.KL.A.obj

/-- The product of the host, through the passage `τ`. -/
def hostMul : K.hostObj ⊗ K.hostObj ⟶ K.hostObj :=
  twist K.KR.A.obj K.KL.A.obj K.τ ≫ (K.KR.A.mul ⊗ₘ K.KL.A.mul)

end CutVacua

/-- **The vacua of the two strands of a cut**: the vacuum readers of the two opened strand components, with the
passage `τ`. -/
def CutStrands.toVacua {R : PositiveRead D} (K : CutStrands R) : CutVacua D where
  strand p := (K.strand p).toVacuum
  τ := K.τ
  τ_unitary := K.τ_unitary
  τ_cov := K.τ_cov K.KR.vac K.KL.vac

/-- **The passages of the vacua of a cut through every object**: the passages of the two strands, cabled over tensor
products, trivial on the unit, unitary. -/
structure VacuumDetectors (K : CutVacua D) where
  pass : ∀ (p : Bool) (T : C), (K.strand p).A.obj ⊗ T ⟶ T ⊗ (K.strand p).A.obj
  tensor : ∀ p T T', pass p (T ⊗ T') =
    (α_ _ _ _).inv ≫ pass p T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass p T' ≫ (α_ _ _ _).inv
  unit : ∀ p, pass p (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  unitary : ∀ p T, D.adjoint (pass p T) ≫ pass p T = 𝟙 _
  unitary' : ∀ p T, pass p T ≫ D.adjoint (pass p T) = 𝟙 _

/-- The detector of the strand `p`. -/
def VacuumDetectors.X {K : CutVacua D} (P : VacuumDetectors K) (p : Bool) : DetectorPassage D where
  obj := (K.strand p).A.obj
  pass := P.pass p
  tensor := P.tensor p
  unit := P.unit p
  unitary := P.unitary p
  unitary' := P.unitary' p

/-- **The crossings of the vacua of a cut** (Lemmas 15.16 and 15.17): the passages of
the two strands through every object, the passage of the second strand through the first being the twist `τ` and
that of the first through the second its adjoint; natural in the passed slot for the products, units and vacuum
projections of both strands and for each other (the braid relations); in the passing slot flipping the unit, natural
for the product and keeping the vacuum projection of the passing strand; the vacuum of each strand of trivial
monodromy with that strand; and the closed arrows natural for both strands scalars. -/
structure VacuumCrossings (K : CutVacua D) extends VacuumDetectors K where
  twist : pass false (K.strand true).A.obj = K.τ
  twistBack : pass true (K.strand false).A.obj = D.adjoint K.τ
  natMul : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').A.mul
  natUnit : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').A.unit
  natProj : ∀ p p', (toVacuumDetectors.X p).Natural (K.strand p').P
  braid : ∀ p p' (T : C), (toVacuumDetectors.X p).Natural (pass p' T)
  flipUnit : ∀ p (T : C), (toVacuumDetectors.X p).UnitFlip (K.strand p).A.unit T
  flipMul : ∀ p (T : C), (toVacuumDetectors.X p).MulFlip (K.strand p).A.mul T
  flipVac : ∀ p (T : C), (toVacuumDetectors.X p).EndoFlip (K.strand p).P T
  vacuumLeft : ∀ p, ((K.strand p).P ▷ (K.strand p).A.obj) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj = (K.strand p).P ▷ (K.strand p).A.obj
  vacuumRight : ∀ p, ((K.strand p).A.obj ◁ (K.strand p).P) ≫
      pass p (K.strand p).A.obj ≫ pass p (K.strand p).A.obj = (K.strand p).A.obj ◁ (K.strand p).P
  scalar : ∀ z : 𝟙_ C ⟶ 𝟙_ C, (∀ p, (toVacuumDetectors.X p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _

/-- **The passages of the two strands of a cut through every object, on its vacua.** -/
def CutCrossingsCore.toVacuumDetectors {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossingsCore K) :
    VacuumDetectors K.toVacua where
  pass := Cr.pass
  tensor := Cr.tensor
  unit := Cr.unit
  unitary := Cr.unitary
  unitary' := Cr.unitary'

/-- **The crossings of a cut restricted to its vacua**: the passages of the two strands with the laws in which only
the vacuum projections enter. -/
def CutCrossings.toVacuum {R : PositiveRead D} {K : CutStrands R} (Cr : CutCrossings K) :
    VacuumCrossings K.toVacua where
  toVacuumDetectors := Cr.toVacuumDetectors
  twist := Cr.twist
  twistBack := Cr.twistBack
  natMul := Cr.natMul
  natUnit := Cr.natUnit
  natProj p p' := Cr.natProj p p' _
  braid := Cr.braid
  flipUnit := Cr.flipUnit
  flipMul := Cr.flipMul
  flipVac := Cr.flipVac
  vacuumLeft := Cr.vacuumLeft
  vacuumRight := Cr.vacuumRight
  scalar := Cr.scalar

end SymPlGH.Evaluation.Odd.Fine
