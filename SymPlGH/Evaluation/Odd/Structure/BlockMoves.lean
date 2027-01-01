module

public import SymPlGH.Evaluation.Odd.Structure.BlockUnits
public import SymPlGH.Evaluation.Odd.Structure.CrossedLoopsRangeBimodules
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftVacua
public import SymPlGH.Evaluation.Symmetric.SeparabilityLiftSteps
public import SymPlGH.Evaluation.Odd.Chains.MateCable
public import SymPlGH.Evaluation.Odd.Chains.ChainR

/-!
# The block moves of a passage of a vacuum (Lemma 15.17)

The unitary passage `c` of the vacuum `B` through a carrier is natural for the
unit and the product and braided with the self-passage; positions move under grades: the block units of
the vacuum are carried to block units, `σ_g σ_h = σ_(g+h)`; on an opened copy the matrix on centre points is a scalar
magic matrix, hence a permutation, and the product and unit squares carry the block at `i` to the block at that
permuted index; the passage of the block units is a magic array, and the passages act on the centre by a quantum
permutation (Lemma 15.17).

Let `B` be a vacuum on the range of a projection `e` of `H` (`RangeCentre`) with block units `p_i` that are orthogonal
idempotents for the product and sum to the unit (`BlockUnits.Complete`), and let `P : H ⊗ X ⟶ X ⊗ H` be a passage of
`B` through a carrier `X`: supported on `e`, unitary on the range, natural for the product and the unit, and braided
with the self-passage of `B` (`RangeCentre.PassageLaws`). The block move of `P` from the block `i` to the block `j` is
the endomorphism of the carrier
`M_ij = d_B⁻¹ (p_i ⊗ 1) P (1 ⊗ p_j^*)` (`BlockUnits.blockMove`).

* **The moved block unit** (`BlockUnits.passage_blockUnit`): `P (p_i ⊗ x) = Σ_j M_ij x ⊗ p_j`. The passage is natural
  for the centre projection `Z` of `B` (`PassageLaws.centre`, from the naturality for the product, its adjoint, the
  unit and the self-passage), and `Z = Σ_j d_B⁻¹ p_j^* p_j`.
* **The block moves form a magic unitary** (`blockMove_row_sum`, `blockMove_col_sum`, `blockMove_mul`,
  `blockMove_mul_col`, `blockMove_adjoint`): rows and columns sum to `1`, the entries of a row and of a column are
  orthogonal idempotents, and every entry is self-adjoint.
* **Composition along words** (`blockMove_cable`): the block moves of the cable of two passages are the products of
  the block moves, summed over the intermediate block.
* **The mate law** (`blockMove_mate`): the block move of the genuine mate from `j` to `i` is the mate of the block
  move from `i` to `j`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric (sepMorW IntertwinesW liftCablePass liftUnitPass sepMorW_intertwines)
open SymPlGH.Evaluation.Odd.Detectors.LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Scalars acting on a carrier -/

section Scalars

end Scalars

/-! ### The genuine mate of an endomorphism of a carrier -/

section EndMate

variable {X Xd : C}

end EndMate

/-! ### Coherence of states and costates through cabled passages -/

section Coherence

variable {H X : C}

end Coherence


namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} (B : RangeCentre D H)

/-! ### Passages of a vacuum through a carrier -/

/-- **The laws of a passage of a vacuum through a carrier** (Lemmas 15.17 and 15.16): a map
`P : H ⊗ X ⟶ X ⊗ H` supported on the projection `e` of the vacuum, unitary on the range, natural for the product and
the unit, and braided with the self-passage `s` of the vacuum: `(s ⊗ 1) P^(2) = P^(2) (1 ⊗ s)` for the passage `P^(2)`
of `H ⊗ H` cabled from `P`. These are the laws of `RangeVacua.Letter` at one vacuum. -/
structure PassageLaws {X : C} (P : H ⊗ X ⟶ X ⊗ H) : Prop where
  supp : (B.e ▷ X) ≫ P ≫ (X ◁ B.e) = P
  unitary : P ≫ D.adjoint P = B.e ▷ X
  unitary' : D.adjoint P ≫ P = X ◁ B.e
  mul : (B.mul ▷ X) ≫ P =
    (α_ H H X).hom ≫ (H ◁ P) ≫ (α_ H X H).inv ≫ (P ▷ H) ≫ (α_ X H H).hom ≫ (X ◁ B.mul)
  unit : (B.unit ▷ X) ≫ P = (λ_ X).hom ≫ (ρ_ X).inv ≫ (X ◁ B.unit)
  braid : (B.self ▷ X) ≫ ((α_ H H X).hom ≫ (H ◁ P) ≫ (α_ H X H).inv ≫ (P ▷ H) ≫ (α_ X H H).hom) =
    ((α_ H H X).hom ≫ (H ◁ P) ≫ (α_ H X H).inv ≫ (P ▷ H) ≫ (α_ X H H).hom) ≫ (X ◁ B.self)

variable {B}

/-- The counit absorbs the unit projection. -/
theorem proj_adjoint_unit : B.e ≫ D.adjoint B.unit = D.adjoint B.unit := by
  rw [← B.e_adj, ← D.adjoint_comp, B.unit_supp]

/-- The block dimension is nonzero. -/
theorem dB_ne_zero : ((B.dB : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr B.dB_pos.ne'

namespace PassageLaws

variable {X : C} {P : H ⊗ X ⟶ X ⊗ H}

/-- A lawful passage is supported on the vacuum on the left. -/
theorem supp_left (hP : B.PassageLaws P) : (B.e ▷ X) ≫ P = P := by
  conv_lhs => rw [← hP.supp]
  rw [← comp_whiskerRight_assoc, B.e_idem, hP.supp]

/-- A lawful passage is supported on the vacuum on the right. -/
theorem supp_right (hP : B.PassageLaws P) : P ≫ (X ◁ B.e) = P := by
  conv_lhs => rw [← hP.supp]
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, B.e_idem, hP.supp]

/-- The product law with the cabled passage `P^(2)`. -/
theorem mul_cable (hP : B.PassageLaws P) : (B.mul ▷ X) ≫ P = liftCablePass P P ≫ (X ◁ B.mul) := by
  simp only [liftCablePass, Category.assoc]
  exact hP.mul

/-- The braid law with the cabled passage `P^(2)`. -/
theorem braid_cable (hP : B.PassageLaws P) :
    (B.self ▷ X) ≫ liftCablePass P P = liftCablePass P P ≫ (X ◁ B.self) :=
  hP.braid

end PassageLaws

/-- **The counit passes literally** (from the unit law and the unitarity on the range): `P (1 ⊗ η^*) = η^* ⊗ 1`. -/
theorem passage_counit {X : C} {P : H ⊗ X ⟶ X ⊗ H}
    (hunit : (B.unit ▷ X) ≫ P = (λ_ X).hom ≫ (ρ_ X).inv ≫ (X ◁ B.unit))
    (hunitary : P ≫ D.adjoint P = B.e ▷ X) :
    P ≫ (X ◁ D.adjoint B.unit) = (D.adjoint B.unit ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := congrArg D.adjoint hunit
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft', adjoint_leftUnitor_hom,
    adjoint_rightUnitor_inv, Category.assoc] at h
  have h2 : (D.adjoint B.unit ▷ X) = P ≫ (X ◁ D.adjoint B.unit) ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [← h, ← Category.assoc, hunitary, ← comp_whiskerRight, proj_adjoint_unit]
  rw [h2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

namespace PassageLaws

variable {X : C} {P : H ⊗ X ⟶ X ⊗ H}

/-- A lawful passage carries the counit across. -/
theorem counit (hP : B.PassageLaws P) :
    P ≫ (X ◁ D.adjoint B.unit) = (D.adjoint B.unit ▷ X) ≫ (λ_ X).hom ≫ (ρ_ X).inv :=
  passage_counit hP.unit hP.unitary

/-- The cabled passage is a coisometry onto the range: `P^(2)* P^(2) = 1 ⊗ (e ⊗ e)`. -/
theorem cable_adjoint_cable (hP : B.PassageLaws P) :
    D.adjoint (liftCablePass P P) ≫ liftCablePass P P = X ◁ (B.e ⊗ₘ B.e) := by
  simp only [liftCablePass, adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
    adjoint_associator_inv, Category.assoc]
  rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hP.unitary',
    associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← comp_whiskerRight_assoc, hP.unitary', associator_naturality_right, associator_naturality_middle_assoc,
    Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.tensorHom_def]

/-- **The passage is natural for the coproduct** (from the product law and the unitarity on the range). -/
theorem comul (hP : B.PassageLaws P) :
    (D.adjoint B.mul ▷ X) ≫ liftCablePass P P = P ≫ (X ◁ D.adjoint B.mul) := by
  have hadj : D.adjoint P ≫ (D.adjoint B.mul ▷ X) =
      (X ◁ D.adjoint B.mul) ≫ D.adjoint (liftCablePass P P) := by
    have h := congrArg D.adjoint hP.mul_cable
    rwa [D.adjoint_comp, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft] at h
  calc (D.adjoint B.mul ▷ X) ≫ liftCablePass P P
      = ((B.e ≫ D.adjoint B.mul) ▷ X) ≫ liftCablePass P P := by rw [B.proj_adjoint_mul]
    _ = P ≫ D.adjoint P ≫ (D.adjoint B.mul ▷ X) ≫ liftCablePass P P := by
        rw [comp_whiskerRight, ← hP.unitary]
        simp only [Category.assoc]
    _ = P ≫ (X ◁ D.adjoint B.mul) ≫ D.adjoint (liftCablePass P P) ≫ liftCablePass P P := by
        rw [reassoc_of% hadj]
    _ = P ≫ (X ◁ D.adjoint B.mul) := by
        rw [hP.cable_adjoint_cable, ← MonoidalCategory.whiskerLeft_comp, B.adjoint_mul_tensor]

/-- **The passage is natural for the centre projection** `Z` of the vacuum (Lemma 15.16: every structural map lifts
naturally): `Z` is formed from the product, its adjoint, the unit and the self-passage, and the passage is natural for
each of them. -/
theorem centre (hP : B.PassageLaws P) :
    (sepMorW D B.mul B.unit B.self ▷ X) ≫ P = P ≫ (X ◁ sepMorW D B.mul B.unit B.self) := by
  have hm : IntertwinesW (liftCablePass P P) P B.mul B.mul := hP.mul_cable
  have hη : IntertwinesW (liftUnitPass X) P B.unit B.unit := by
    show (B.unit ▷ X) ≫ P = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (X ◁ B.unit)
    rw [hP.unit, Category.assoc]
  have hc : IntertwinesW (liftCablePass P P) (liftCablePass P P) B.self B.self := hP.braid_cable
  exact sepMorW_intertwines D P hm hP.comul hη hc

end PassageLaws

end RangeCentre

/-- **The passages of a family of range vacua through a carrier satisfy the passage laws at each vacuum**: the braid
with the self-passage is the braid with the crossing of the vacuum with itself. -/
theorem RangeVacua.Letter.passageLaws {D : MonoidalDagger C} {V : Type} {R : RangeVacua D V} {T : C}
    (Lt : R.Letter T) (v : V) : (R.vac v).PassageLaws (Lt.pass v) where
  supp := Lt.supp v
  unitary := Lt.unitary v
  unitary' := Lt.unitary' v
  mul := Lt.mul v
  unit := Lt.unit v
  braid := by
    have h := Lt.braid v v
    rwa [R.cross_self v] at h

namespace RangeCentre

variable {D : MonoidalDagger C} {H : C} {B : RangeCentre D H}

namespace BlockUnits

/-! ### The block moves -/

section Moves

variable {ι : Type} {z : 𝟙_ C ⟶ 𝟙_ C} (U : B.BlockUnits ι z) {X : C} (P : H ⊗ X ⟶ X ⊗ H)

/-- **The block move of a passage from the block `i` to the block `j`** (Lemma 15.17): the
endomorphism `M_ij = d_B⁻¹ (p_i ⊗ 1) P (1 ⊗ p_j^*)` of the carrier. -/
def blockMove (i j : ι) : X ⟶ X :=
  ((B.dB : ℂ))⁻¹ • ((λ_ X).inv ≫ (U.p i ▷ X) ≫ P ≫ (X ◁ D.adjoint (U.p j)) ≫ (ρ_ X).hom)

/-- A block move followed by the inverse right unitor is `1 / dB` times the inverse left unitor,
    then the block point `p i` on the left, the passage `P`, and the adjoint of `p j` on the right. -/
theorem blockMove_comp_rightUnitor_inv (i j : ι) :
    U.blockMove P i j ≫ (ρ_ X).inv =
      ((B.dB : ℂ))⁻¹ • ((λ_ X).inv ≫ (U.p i ▷ X) ≫ P ≫ (X ◁ D.adjoint (U.p j))) := by
  rw [blockMove, Linear.smul_comp]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The sandwich of the passage by two block units: `(p_i ⊗ 1) P (1 ⊗ p_j^*) = d_B λ M_ij ρ⁻¹`. -/
theorem sandwich_eq (i j : ι) :
    (U.p i ▷ X) ≫ P ≫ (X ◁ D.adjoint (U.p j)) =
      ((B.dB : ℂ)) • ((λ_ X).hom ≫ U.blockMove P i j ≫ (ρ_ X).inv) := by
  rw [blockMove_comp_rightUnitor_inv, Linear.comp_smul, Iso.hom_inv_id_assoc, smul_smul,
    mul_inv_cancel₀ dB_ne_zero, one_smul]

end Moves

/-! ### Complete block units -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Complete orthogonal block units** (Lemma 15.17: the block units of the vacuum are orthogonal central idempotents
whose sum is the unit): `p_j p_i = δ_ij p_i` for the product of the vacuum, and `Σ_i p_i = η`. -/
structure Complete {z : 𝟙_ C ⟶ 𝟙_ C} (U : B.BlockUnits ι z) : Prop where
  orth : ∀ i j, U.p j ≫ U.Q i = if i = j then U.p i else 0
  sum : ∑ i, U.p i = B.unit

/-- `η p_j^* = d_B` for block units of norm `d_B`. -/
theorem unit_adjoint (U : B.BlockUnits ι (𝟙 (𝟙_ C))) (j : ι) :
    B.unit ≫ D.adjoint (U.p j) = ((B.dB : ℂ)) • 𝟙 (𝟙_ C) := by
  have h := congrArg D.adjoint (U.norm j)
  rw [D.adjoint_comp, D.adjoint_adjoint, map_smulₛₗ, D.adjoint_id, Complex.conj_ofReal] at h
  exact h

namespace Complete

variable {U : B.BlockUnits ι (𝟙 (𝟙_ C))}

/-- The block units are orthogonal of squared norm `d_B`: `p_i p_j^* = δ_ij d_B`. -/
theorem p_adjoint (hU : U.Complete) (i j : ι) :
    U.p i ≫ D.adjoint (U.p j) = if i = j then ((B.dB : ℂ)) • 𝟙 (𝟙_ C) else 0 := by
  rw [← U.unit_Q j, D.adjoint_comp, U.Q_adj, ← Category.assoc, hU.orth j i]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, U.norm]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, Limits.zero_comp]

/-- The block cuts sum to the projection of the vacuum. -/
theorem sum_Q (hU : U.Complete) : ∑ i, U.Q i = B.e := by
  simp only [Q_eq]
  rw [← stateLMul_sum, hU.sum]
  exact B.unit_mul

/-- **The centre projection on the orthonormal points of the code of the centre** (Lemma 15.17):
`Z = Σ_j d_B⁻¹ p_j^* p_j`. -/
theorem centre_eq (hU : U.Complete) :
    sepMorW D B.mul B.unit B.self = ∑ j, ((B.dB : ℂ))⁻¹ • (D.adjoint (U.p j) ≫ U.p j) := by
  rw [← B.sepMorW_proj, ← hU.sum_Q, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => U.centre j

/-- The product of two block units: `m (p_a ⊗ p_b) = δ_ab p_a`. -/
theorem tensor_mul (hU : U.Complete) (a b : ι) :
    (λ_ (𝟙_ C)).inv ≫ (U.p a ⊗ₘ U.p b) ≫ B.mul = if a = b then U.p a else 0 := by
  rw [← hU.orth a b, Q_eq, stateLMul, MonoidalCategory.tensorHom_def', ← Category.assoc, ← Category.assoc,
    ← leftUnitor_inv_naturality, Category.assoc, Category.assoc]

end Complete

/-! ### The moved block unit -/

section Laws

variable {U : B.BlockUnits ι (𝟙 (𝟙_ C))} {X : C} {P : H ⊗ X ⟶ X ⊗ H}

private theorem smul_cancel {f g : X ⟶ X} (h : ((B.dB : ℂ)) • f = ((B.dB : ℂ)) • g) : f = g := by
  have h' := congrArg (fun t => ((B.dB : ℂ))⁻¹ • t) h
  simp only [smul_smul, inv_mul_cancel₀ dB_ne_zero, one_smul] at h'
  exact h'

/-! ### The rows and the columns sum to the identity -/

/-! ### Orthogonality -/

/-! ### Unitarity and self-adjointness -/

/-! ### Composition along words and the mate law -/

end Laws

end BlockUnits

end RangeCentre

end SymPlGH.Evaluation.Odd.Structure
