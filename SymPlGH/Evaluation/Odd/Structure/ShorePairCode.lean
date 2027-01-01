module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairHost
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict
public import SymPlGH.Evaluation.Odd.Chains.ShorePackages
public import SymPlGH.Evaluation.Odd.Detectors.PairCodeWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coordinates of the two letters of the probe of a side spanned by `1` and `P_DD` (Lemma 15.16)

Lemma 15.16 (`P_B` passes the S-host and the seed cables, so in the chosen representative it induces a projection
by acting on the probe in the middle), Section 44, Lemma 43.6 (the detector of the total-zero summand of `D D` and its
Gram identity), at either shore (a side of the shore matrices).

* `Fine.carrierHom_add`, `Fine.pairCut_add`, `Fine.pairCut_smul`: the cut of a carrier map of two letters is linear;
  `FrobeniusProbe.hostComm₂_lin`: maps of the two letters passing the S-host form a linear space;
* `ShoreSide.PDD`: **the total-zero pair of a side**: the projection `P_DD` on the pair of the fine strand,
  natural for the codes, passing the cables of the self-passage and of the host passage of the side (Lemma 13.3),
  fixing the tensor of the units, its own reversed transpose, with COPY sandwich `s⁻¹`; `ShoreMatrices.leftPDD` at
  the left shore;
* `ShoreSide.SpanPDD`: the matrices `a 1 + b P_DD`, closed under products, adjoints, scalars, the transpose with the
  two letters exchanged and the COPY sandwich;
* `ShoreSide.pairCodePDD`: **coordinates of the two letters of the probe of a side** (`PairCode`) on the span of `1` and
  `P_DD`, the map of `a 1 + b P_DD` being the cut `a 1 + b P̂` of its opening, given the three identities of the cut
  `P̂` of `P_DD`: it fixes the tensor of the units, it is its own mate under the nested cup of `D D`, and its sandwich
  by the product of `D` is `s⁻¹`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Linear

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The opening of a sum of natural maps is the sum of the openings. -/
theorem carrierHom_add {P : F.Carrier X} {Q : F.Carrier Y} {f g : Matrix Y X ℂ} (hf : CodeFamily.Carrier.Hom P Q f)
    (hg : CodeFamily.Carrier.Hom P Q g) (hfg : CodeFamily.Carrier.Hom P Q (f + g)) (pP : CPass R V P)
    (pQ : CPass R V Q) :
    carrierHom R hV hp hfg pP pQ = carrierHom R hV hp hf pP pQ + carrierHom R hV hp hg pP pQ := by
  apply BimCat.mat_injective
  rw [BimCat.mat_add, mat_carrierHom, mat_carrierHom, mat_carrierHom]
  exact kronecker_add _ _ _

variable (P : F.Carrier Y) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))
  {D : BimCat (cornerRefFrobenius hV)} (ι : D ⟶ FO R hV hp P pP)

/-- The cut of a sum of carrier maps of two letters is the sum of the cuts. -/
theorem pairCut_add {A B : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (hB : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) B)
    (hAB : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) (A + B)) :
    pairCut R hV hp P pP pPP ι hAB = pairCut R hV hp P pP pPP ι hA + pairCut R hV hp P pP pPP ι hB := by
  simp only [pairCut, pairMap, carrierHom_add R hV hp hA hB hAB, Preadditive.add_comp, Preadditive.comp_add]

/-- The cut of a scaled carrier map of two letters is the scaled cut. -/
theorem pairCut_smul {A : Matrix (Y × Y) (Y × Y) ℂ} (hA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) A)
    (c : ℂ) (hcA : CodeFamily.Carrier.Hom (P.tensor P) (P.tensor P) (c • A)) :
    pairCut R hV hp P pP pPP ι hcA = c • pairCut R hV hp P pP pPP ι hA := by
  simp only [pairCut, pairMap, carrierHom_smul R hV hp hA c hcA, Linear.smul_comp, Linear.comp_smul]

end Linear

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A combination `a 1 + b g` with `a + b = 1` fixes what `g` fixes. -/
theorem comp_lin_fix {X Y Z : C} (x : X ⟶ Y) (y : Y ⟶ Z) (g : Z ⟶ Z) (hx : x ≫ y ≫ g = x ≫ y) {a b : ℂ}
    (hab : a + b = 1) : x ≫ y ≫ (a • 𝟙 Z + b • g) = x ≫ y := by
  rw [Preadditive.comp_add, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, hx, ← add_smul, hab, one_smul]

/-- A combination `a 1 + b g` is its own mate under a cup under which `g` is. -/
theorem cup_lin {Z : C} (κ : 𝟙_ C ⟶ Z ⊗ Z) (g : Z ⟶ Z) (h : κ ≫ (g ▷ Z) = κ ≫ (Z ◁ g)) (a b : ℂ) :
    κ ≫ ((a • 𝟙 Z + b • g) ▷ Z) = κ ≫ (Z ◁ (a • 𝟙 Z + b • g)) := by
  rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalCategory.id_whiskerRight, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, h,
    MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul]

/-- The sandwich of a combination `a 1 + b g` by a special product, when the sandwich of `g` is `t 1`. -/
theorem sandwich_lin {Z : C} (n : Z ⟶ Z ⊗ Z) (m : Z ⊗ Z ⟶ Z) (hs : n ≫ m = 𝟙 Z) (g : Z ⊗ Z ⟶ Z ⊗ Z) (t : ℂ)
    (h : (Z ◁ n) ≫ (α_ Z Z Z).inv ≫ (g ▷ Z) ≫ (α_ Z Z Z).hom ≫ (Z ◁ m) = t • 𝟙 _) (a b : ℂ) :
    (Z ◁ n) ≫ (α_ Z Z Z).inv ≫ ((a • 𝟙 (Z ⊗ Z) + b • g) ▷ Z) ≫ (α_ Z Z Z).hom ≫ (Z ◁ m) =
      (a + b * t) • 𝟙 _ + (0 : ℂ) • g := by
  calc (Z ◁ n) ≫ (α_ Z Z Z).inv ≫ ((a • 𝟙 (Z ⊗ Z) + b • g) ▷ Z) ≫ (α_ Z Z Z).hom ≫ (Z ◁ m)
      = a • ((Z ◁ n) ≫ (Z ◁ m)) + b • ((Z ◁ n) ≫ (α_ Z Z Z).inv ≫ (g ▷ Z) ≫ (α_ Z Z Z).hom ≫ (Z ◁ m)) := by
        simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
          MonoidalCategory.id_whiskerRight, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
          Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc]
    _ = a • 𝟙 _ + b • (t • 𝟙 _) := by rw [← MonoidalCategory.whiskerLeft_comp, hs, MonoidalCategory.whiskerLeft_id, h]
    _ = _ := by rw [zero_smul, add_zero, smul_smul, add_smul]

/-- **Maps of the two letters passing the S-host form a linear space.** -/
theorem hostComm₂_lin {f g : X.DF.obj ⊗ X.DF.obj ⟶ X.DF.obj ⊗ X.DF.obj} (hf : X.HostComm₂ f) (hg : X.HostComm₂ g)
    (a b : ℂ) : X.HostComm₂ (a • f + b • g) := by
  unfold HostComm₂ at *
  rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.whiskerLeft_smul,
    Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, hf, hg, MonoidalPreadditive.add_whiskerRight,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_add, Linear.comp_smul,
    Linear.comp_smul]

end SymPlGH.Evaluation.Odd.Chains.EndAlgebra.FrobeniusProbe

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted
open scoped Kronecker

/-! ### Matrices of two letters -/

section TwoLetters

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Taking a submatrix is additive. -/
theorem submatrix_add_apply' {m n l o : Type} (A B : Matrix m n ℂ) (r : l → m) (c : o → n) :
    (A + B).submatrix r c = A.submatrix r c + B.submatrix r c := by
  ext; simp

/-- Taking a submatrix commutes with scalar multiplication. -/
theorem submatrix_smul_apply' {m n l o : Type} (x : ℂ) (A : Matrix m n ℂ) (r : l → m) (c : o → n) :
    (x • A).submatrix r c = x • A.submatrix r c := by
  ext; simp

/-- The transpose of the identity, reindexed by swapping factors, is the identity. -/
theorem transpose_prodComm_one :
    ((1 : Matrix (L × L) (L × L) ℂ)ᵀ).submatrix (Equiv.prodComm L L) (Equiv.prodComm L L) = 1 := by
  rw [transpose_one, submatrix_one_equiv]

/-- The copy sandwich is additive. -/
theorem copySandwich_add (Q R : Matrix (L × L) (L × L) ℂ) :
    copySandwich (Q + R) = copySandwich Q + copySandwich R := by
  simp only [copySandwich, add_kronecker, submatrix_add_apply', Matrix.mul_add, Matrix.add_mul]

/-- The copy sandwich commutes with scalar multiplication. -/
theorem copySandwich_smul (c : ℂ) (Q : Matrix (L × L) (L × L) ℂ) : copySandwich (c • Q) = c • copySandwich Q := by
  simp only [copySandwich, smul_kronecker, submatrix_smul_apply', Matrix.mul_smul, Matrix.smul_mul]

/-- The copy sandwich of the identity is the identity. -/
theorem copySandwich_one : copySandwich (1 : Matrix (L × L) (L × L) ℂ) = 1 := by
  unfold copySandwich
  rw [one_kronecker_one, submatrix_one_equiv, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul,
    coordinateCopy_isometry, one_kronecker_one]

end TwoLetters

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q)

/-- **The total-zero pair of a side** (Lemmas 15.16 and 43.6): the projection `P_DD` on the pair of the fine
strand of the side, natural for the codes, passing the cables of the self-passage `r` of the fine strand and of
its passage `sm` through the host factor (Lemma 13.3), fixing the tensor of the units, its own reversed transpose
(closed
under the reversal of grades), with COPY sandwich `s⁻¹`. -/
structure PDD where
  P : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ
  s : ℕ
  s_pos : 0 < s
  hom : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) P
  idem : P * P = P
  conjTranspose : Pᴴ = P
  reversedTranspose : (Pᵀ).submatrix (Equiv.prodComm σ.S σ.S) (Equiv.prodComm σ.S σ.S) = P
  fix : P *ᵥ (fun _ => 1) = fun _ => 1
  copy : copySandwich P = ((s : ℂ))⁻¹ • 1
  cableR : pairCableMat σ.r * (P ⊗ₖ (1 : Matrix σ.S σ.S ℂ)) = ((1 : Matrix σ.S σ.S ℂ) ⊗ₖ P) * pairCableMat σ.r
  cableS : pairCableMat σ.sm * (P ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
    ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P) * pairCableMat σ.sm

variable {σ} (Pd : σ.PDD)

/-- **The span of `1` and `P_DD`** on the pair of the fine strand of a side. -/
def SpanPDD (Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ) : Prop :=
  ∃ a b : ℂ, Q = a • 1 + b • Pd.P

variable {Pd}

/-- A matrix in the span of `1` and `P_DD` is a carrier map of `D ⊗ D`. -/
theorem spanPDD_hom {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (h : SpanPDD Pd Q) :
    Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) Q := by
  obtain ⟨a, b, rfl⟩ := h
  exact ((Carrier.Hom.id _).smul a).add (Pd.hom.smul b)

/-- The span of `1` and `P_DD` is closed under products. -/
theorem spanPDD_mul {Q R : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd Q) (hR : SpanPDD Pd R) :
    SpanPDD Pd (Q * R) := by
  obtain ⟨a, b, rfl⟩ := hQ
  obtain ⟨c, e, rfl⟩ := hR
  refine ⟨a * c, a * e + b * c + b * e, ?_⟩
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Pd.idem, add_smul]
  module

/-- The span of `1` and `P_DD` is closed under adjoints. -/
theorem spanPDD_adjoint {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd Q) : SpanPDD Pd Qᴴ := by
  obtain ⟨a, b, rfl⟩ := hQ
  refine ⟨star a, star b, ?_⟩
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Pd.conjTranspose]

/-- The span of `1` and `P_DD` is closed under scalar multiples. -/
theorem spanPDD_smul (c : ℂ) {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd Q) : SpanPDD Pd (c • Q) := by
  obtain ⟨a, b, rfl⟩ := hQ
  exact ⟨c * a, c * b, by rw [smul_add, smul_smul, smul_smul]⟩

/-- A matrix whose nonzero multiple lies in the span of `1` and `P_DD` lies in that span. -/
theorem spanPDD_of_smul {c : ℂ} (hc : c ≠ 0) {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd (c • Q)) :
    SpanPDD Pd Q := by
  have e : Q = c⁻¹ • (c • Q) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact spanPDD_smul c⁻¹ hQ

/-- The identity lies in the span of `1` and `P_DD`. -/
theorem spanPDD_one : SpanPDD Pd 1 := ⟨1, 0, by rw [one_smul, zero_smul, add_zero]⟩

/-- A combination of `1` and `P_DD` is fixed by transposing and swapping factors. -/
theorem transpose_prodComm_spanPDD {a b : ℂ} :
    (((a • 1 + b • Pd.P : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ))ᵀ).submatrix (Equiv.prodComm σ.S σ.S)
      (Equiv.prodComm σ.S σ.S) = a • 1 + b • Pd.P := by
  rw [transpose_add, transpose_smul, transpose_smul, submatrix_add_apply', submatrix_smul_apply',
    submatrix_smul_apply', transpose_prodComm_one, Pd.reversedTranspose]

/-- The span of `1` and `P_DD` is closed under transposing and swapping factors. -/
theorem spanPDD_transpose {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd Q) :
    SpanPDD Pd ((Qᵀ).submatrix (Equiv.prodComm σ.S σ.S) (Equiv.prodComm σ.S σ.S)) := by
  obtain ⟨a, b, rfl⟩ := hQ
  exact ⟨a, b, transpose_prodComm_spanPDD⟩

/-- The span of `1` and `P_DD` is closed under the copy sandwich. -/
theorem spanPDD_copy {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : SpanPDD Pd Q) : SpanPDD Pd (copySandwich Q) := by
  obtain ⟨a, b, rfl⟩ := hQ
  refine ⟨a + b * ((Pd.s : ℂ))⁻¹, 0, ?_⟩
  rw [copySandwich_add, copySandwich_smul, copySandwich_smul, copySandwich_one, Pd.copy, smul_smul,
    zero_smul, add_zero, add_smul]

/-- The copy sandwich of `a 1 + b P_DD` is `(a + b / s) 1`. -/
theorem copySandwich_spanPDD {a b : ℂ} :
    copySandwich (L := σ.S) (a • 1 + b • Pd.P) = (a + b * ((Pd.s : ℂ))⁻¹) • 1 + (0 : ℂ) • Pd.P := by
  rw [copySandwich_add, copySandwich_smul, copySandwich_smul, copySandwich_one, Pd.copy, smul_smul,
    zero_smul, add_zero, add_smul]

/-- If `a 1 + b P_DD` fixes the all-ones vector then `a + b = 1`. -/
theorem sum_eq_one_of_fix {a b : ℂ} (fix : (a • 1 + b • Pd.P) *ᵥ (fun _ => 1) = (fun _ => 1)) : a + b = 1 := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pd.fix] at fix
  obtain ⟨y⟩ := (inferInstance : Nonempty σ.S)
  have := congrFun fix (y, y)
  simpa [add_mul] using this

variable (σ Pd) (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (hi : O.sort i = e σ.s)

/-- The cut of a carrier map of `D D` on the two letters of `p calA`, the letters of the probe of the side. -/
abbrev cutPair {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) Q) :
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ⊗ (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ⟶
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ⊗ (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj :=
  pairCut O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) hQ

/-- The cut of a combination `a 1 + b P_DD` is the same combination of the identity and the cut of
    `P_DD`. -/
theorem cutPair_span {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (hQ : Carrier.Hom (σ.D.tensor σ.D) (σ.D.tensor σ.D) Q)
    {a b : ℂ} (e : Q = a • 1 + b • Pd.P) :
    σ.cutPair O hV hp i pD pA pW pWv hi hQ = a • 𝟙 _ + b • σ.cutPair O hV hp i pD pA pW pWv hi Pd.hom := by
  subst e
  have hid := Carrier.Hom.id (σ.D.tensor σ.D)
  have h1 := pairCut_add O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (hid.smul a) (Pd.hom.smul b) hQ
  have h2 := pairCut_smul O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) hid a (hid.smul a)
  have h3 := pairCut_smul O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) Pd.hom b (Pd.hom.smul b)
  have h4 := pairCut_id O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (BimCat.cutι_iso _ _ _ _ _)
  rw [h2, h3, h4] at h1
  exact h1

/-- The cut of a map spanned by `1` and `P_DD` commutes with the host on two letters. -/
theorem hostComm₂_cutPair {Q : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ} (h : SpanPDD Pd Q) :
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).HostComm₂ (σ.cutPair O hV hp i pD pA pW pWv hi (spanPDD_hom h)) := by
  obtain ⟨a, b, e⟩ := h
  rw [σ.cutPair_span Pd O hV hp i pD pA pW pWv hi _ e]
  exact (σ.shoreProbe O hV hp i pD pA pW pWv hi).hostComm₂_lin
    (σ.shoreProbe O hV hp i pD pA pW pWv hi).hostComm₂_id
    (σ.shoreProbe_hostComm₂ O hV hp i pD pA pW pWv hi Pd.hom Pd.cableR Pd.cableS) a b

/-- **The cut of `P_DD` fixes the tensor of the units of `D`** (Lemma 15.16). -/
def PDDUnit : Prop :=
  (λ_ (𝟙_ _)).inv ≫ ((σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit ⊗ₘ
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit) ≫ σ.cutPair O hV hp i pD pA pW pWv hi Pd.hom =
    (λ_ (𝟙_ _)).inv ≫ ((σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit ⊗ₘ
      (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.unit)

/-- **The cut of `P_DD` is its own mate under the nested Frobenius cup of `D D`** (Lemma 15.16: the total-zero
projection is closed under the reversal of grades). -/
def PDDCup : Prop :=
  nestCup (σ.shoreProbe O hV hp i pD pA pW pWv hi).cupD (σ.shoreProbe O hV hp i pD pA pW pWv hi).cupD ≫
      (σ.cutPair O hV hp i pD pA pW pWv hi Pd.hom ▷ _) =
    nestCup (σ.shoreProbe O hV hp i pD pA pW pWv hi).cupD (σ.shoreProbe O hV hp i pD pA pW pWv hi).cupD ≫
      (_ ◁ σ.cutPair O hV hp i pD pA pW pWv hi Pd.hom)

/-- **The sandwich of the cut of `P_DD` by the product of `D` is `s⁻¹`** (Lemma 43.6, on the cut). -/
def PDDProduct : Prop :=
  ((σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ◁
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.mul) ≫
      (α_ _ _ _).inv ≫ (σ.cutPair O hV hp i pD pA pW pWv hi Pd.hom ▷ _) ≫ (α_ _ _ _).hom ≫
      ((σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.obj ◁ (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.mul) =
    ((Pd.s : ℂ))⁻¹ • 𝟙 _

/-- **Coordinates of the two letters of the probe of a side on the span of `1` and `P_DD`** (Lemma 15.16): the map of
`a 1 + b P_DD` is the cut `a 1 + b P̂` of its opening, given the unit, cup and
product identities of the cut `P̂` of `P_DD`, with any bank. -/
def pairCodePDD (bank : Matrix (σ.S × σ.S) (σ.S × σ.S) ℂ → Prop)
    (hU : σ.PDDUnit Pd O hV hp i pD pA pW pWv hi) (hCup : σ.PDDCup Pd O hV hp i pD pA pW pWv hi)
    (hProd : σ.PDDProduct Pd O hV hp i pD pA pW pWv hi) :
    PairCode (σ.shoreProbe O hV hp i pD pA pW pWv hi) BimCat.allMaps σ.S where
  natural := SpanPDD Pd
  bank := bank
  map Q h := σ.cutPair O hV hp i pD pA pW pWv hi (spanPDD_hom h)
  host Q h := σ.hostComm₂_cutPair Pd O hV hp i pD pA pW pWv hi h
  natural_mul Q R hQ hR := spanPDD_mul hQ hR
  map_mul Q R hQ hR :=
    (pairCut_comp O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
      (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i)) (BimCat.cutι_iso _ _ _ _ _) (BimCat.cutι_range _ _ _ _ _)
      (σ.pos_calA O hV hp i pD) (spanPDD_hom hR) (spanPDD_hom hQ)).symm
  natural_adjoint Q h := spanPDD_adjoint h
  map_adjoint Q h := (adj_pairCut O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
      (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i)) (spanPDD_hom h)).symm
  map_actual _ _ _ := BimCat.allMaps_mem _
  map_unit Q h fix := by
    have ⟨a, b, e⟩ := h
    have hab : a + b = 1 := by
      rw [e] at fix
      exact sum_eq_one_of_fix fix
    rw [σ.cutPair_span Pd O hV hp i pD pA pW pWv hi _ e]
    exact EndAlgebra.FrobeniusProbe.comp_lin_fix _ _ _ hU hab
  natural_transpose Q h := spanPDD_transpose h
  map_cup Q h := by
    have ⟨a, b, e⟩ := h
    have e' : (Qᵀ).submatrix (Equiv.prodComm σ.S σ.S) (Equiv.prodComm σ.S σ.S) = a • 1 + b • Pd.P := by
      rw [e]; exact transpose_prodComm_spanPDD
    have h1 := σ.cutPair_span Pd O hV hp i pD pA pW pWv hi (spanPDD_hom h) e
    have h2 := σ.cutPair_span Pd O hV hp i pD pA pW pWv hi (spanPDD_hom (spanPDD_transpose h)) e'
    have c := EndAlgebra.FrobeniusProbe.cup_lin _ _ hCup a b
    exact (congrArg (fun t => nestCup _ _ ≫ (t ▷ _)) h1).trans
      (c.trans (congrArg (fun t => nestCup _ _ ≫ (_ ◁ t)) h2.symm))
  natural_one := spanPDD_one
  map_one := pairCut_id O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (BimCat.cutι_iso _ _ _ _ _)
  smul_natural c Q h := spanPDD_smul c h
  natural_of_smul c Q hc h := spanPDD_of_smul hc h
  map_smul c Q h := pairCut_smul O.res hV hp σ.D pD (passesCarrier_tensor O.res hV hp _ _ pD pD)
    (BimCat.cutι (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.D hV hp pD).letter
      (σ.pos_idem O hV i) (σ.pos_star O hV i)) (spanPDD_hom h) c _
  natural_copy Q h := spanPDD_copy h
  map_copy Q h := by
    have ⟨a, b, e⟩ := h
    have e' : copySandwich (L := σ.S) Q = (a + b * ((Pd.s : ℂ))⁻¹) • 1 + (0 : ℂ) • Pd.P := by
      rw [e]; exact copySandwich_spanPDD
    have h1 := σ.cutPair_span Pd O hV hp i pD pA pW pWv hi (spanPDD_hom h) e
    have h2 := σ.cutPair_span Pd O hV hp i pD pA pW pWv hi (spanPDD_hom (spanPDD_copy h)) e'
    have c := EndAlgebra.FrobeniusProbe.sandwich_lin _ _ (σ.shoreProbe O hV hp i pD pA pW pWv hi).DF.special _ _
      hProd a b
    exact (congrArg (fun t => (_ ◁ _) ≫ (α_ _ _ _).inv ≫ (t ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ _)) h1).trans
      (c.trans h2.symm)

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}

/-- **The COPY sandwich of `P_DD` is `s⁻¹`** (Lemma 43.6, the Gram identity), on either fine strand. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.FineCodeData.copySandwich_totalZeroPair {H : Matrix (Fin q) (Fin q) ℂ}
    {S T : Finset (Fin q)} {X : SupportFinePalette H S T} {CR : MaskedHadamardClassNumbering H S}
    {CL : MaskedHadamardClassNumbering Hᵀ T} (d : FineCodeData X CR CL) (i : Bool) :
    copySandwich (d.totalZeroPair i) = ((d.s i : ℂ))⁻¹ • 1 := by
  obtain ⟨-, pos, -⟩ := d.flatAtoms i
  have hs : ((d.s i : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have g := d.totalZeroPair_gram i
  have e : copySandwich (d.totalZeroPair i) =
      ((d.s i : ℂ))⁻¹ • ((d.s i : ℂ) • copySandwich (d.totalZeroPair i)) := by
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [e]
  congr 1

/-! ### The left shore -/

variable [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)
  {CL : MaskedHadamardClassNumbering (core D.presentation)ᵀ pair.leftSupport}
  (d : FineCodeData M.X charts.right CL)

/-- **The total-zero pair of the left shore** (Lemmas 15.16 and 43.6): the total-zero pair `P_DD` of a `FineCodeData`
at the fine palette of the shore matrices and the right chart. -/
def leftPDD : M.leftSide.PDD where
  P := d.totalZeroPair false
  s := d.s false
  s_pos := by
    obtain ⟨-, pos, -⟩ := d.flatAtoms false
    exact pos
  hom := M.totalZeroPair_outerHom d
  idem := d.totalZeroPair_idem false
  conjTranspose := d.totalZeroPair_conjTranspose false
  reversedTranspose := d.totalZeroPair_reversedTranspose false
  fix := d.totalZeroPair_fix false
  copy := d.copySandwich_totalZeroPair false
  cableR := M.totalZeroPair_cableRL d
  cableS := M.totalZeroPair_cableS d

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
