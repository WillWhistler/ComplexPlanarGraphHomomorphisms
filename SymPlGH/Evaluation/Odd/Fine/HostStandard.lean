module

public import SymPlGH.Evaluation.Odd.Fine.FineHostChart
public import SymPlGH.Evaluation.Odd.Fine.LetterFree
public import SymPlGH.Evaluation.Odd.Fine.LetterSeed

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fine host is standard (Section 15)

Lemma 15.17 (`D_0` and `A_0` are special, their twisted tensor product `B` with
`μ` is special, and the squared norm of its unit is its dimension, as these identities
multiply; the standardness lemma; the coevaluation out of the reference unit has squared norm
`dim R dim V = dim F_R(V)`).

For the host `R ⊗ L` of two strands of the balanced word category over the reference `K`, with the
unit `η_R ⊗ η_L`:

* `leftUnitor_inv_tensorHom_hom`, `twistedUnit_comp_adjoint`: in every monoidal dagger category the
  unit of the host followed by its adjoint is `(η_R η_R^*) (η_L η_L^*)`, so the identities of the two
  units multiply;
* `refOne_normSq`: the vector of `1 ∈ K` has squared norm `τ(1)`; `unitColumns_gram`: the unit columns
  `b_j ε` of a vector whose counit `ε^* x ε` is `c τ(x)` are orthogonal of squared length `c`;
* `CutStrands.flatStandard`: if the units of the two strands have the Gram `c_R` and `c_L` times the
  identity, the strand `R` has dimension `c_R τ(1)` and the left action of `K` on `L` has the trace
  `c_L τ`, the flat unit of the host has squared norm `c_R c_L τ(1)`, the dimension of `R ⊗ L`: the
  host is standard;
* at an opened letter with the unit of ones: the left action of the corner has the trace `|Y| τ`
  (`OpenedLetterData.trace_letter_left`), the opened unit is the seed of the vector of ones
  (`OpenedLetterData.unit_eq_seedCol`), its counit is `|Y| τ` (`OpenedLetterData.seedVec_trace_mul`),
  and the unit of the opened Frobenius algebra, whose matrix is made of the unit columns of the
  opened unit, has the Gram `|Y|` times the identity (`OpenedLetterData.unit_gram_ones`);
* `FineCodeData.cutStrands_flatStandard`: the host of the two opened fine strands at a component is
  standard, the input `hstd` of `FineCodeData.cutComponent`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.CopyPartition SymPlGH.Algebra.SuperStar SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Symmetric
open scoped Kronecker

attribute [local instance] StrandComponent.positionGroup

/-! ### The unit of the host in a monoidal dagger category -/

section UnitNorm

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- Two endomorphisms of the unit object tensor to their composite. -/
theorem leftUnitor_inv_tensorHom_hom (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = f ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.leftUnitor_naturality,
    unitors_inv_equal, unitors_equal, MonoidalCategory.rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- **The unit of the twisted host followed by its adjoint** is the composite of the two units, each
followed by its adjoint. -/
theorem twistedUnit_comp_adjoint {X Y : C} (eR : 𝟙_ C ⟶ X) (eL : 𝟙_ C ⟶ Y) :
    ((λ_ (𝟙_ C)).inv ≫ (eR ⊗ₘ eL)) ≫ D.adjoint ((λ_ (𝟙_ C)).inv ≫ (eR ⊗ₘ eL)) =
      (eR ≫ D.adjoint eR) ≫ (eL ≫ D.adjoint eL) := by
  rw [D.adjoint_comp, adjoint_tensorHom', adjoint_leftUnitor_inv', Category.assoc,
    ← Category.assoc (eR ⊗ₘ eL), MonoidalCategory.tensorHom_comp_tensorHom,
    leftUnitor_inv_tensorHom_hom]

end UnitNorm

/-! ### Standard hosts of the balanced word category -/

section Bal

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L : Type}
  {A : L → BimCat F}

/-- **The vector of `1 ∈ K` has squared norm `τ(1)`.** -/
theorem refOne_normSq : ((refOne F)ᴴ * refOne F) () () = F.τ 1 := by
  have hreal : ∀ i, star (F.τ (F.b i)) = F.τ (F.b i) := fun i => by rw [← F.trace_star, F.sa]
  have e : F.τ 1 = ∑ i, F.τ (F.b i) * F.τ (F.b i) := by
    conv_lhs => rw [← F.expand 1]
    simp only [map_sum, map_smul, smul_eq_mul, mul_one]
  rw [e]
  simp only [Matrix.mul_apply, conjTranspose_apply, refOne, Matrix.of_apply, hreal]

/-- **The Gram of the unit columns**: if the counit `ε^* x ε` of a vector is `c τ(x)`, its unit
columns `b_j ε` are orthogonal of squared length `c`. -/
theorem unitColumns_gram (M : RefBimodule K) (ε : Matrix M.ι Unit ℂ) (c : ℂ)
    (h : ∀ x : K, (εᴴ * M.left x * ε) () () = c * F.τ x) :
    (unitColumns F M ε)ᴴ * unitColumns F M ε = c • (1 : Matrix (Fin F.k) (Fin F.k) ℂ) := by
  ext i j
  have e0 : ((unitColumns F M ε)ᴴ * unitColumns F M ε) i j =
      ((M.left (F.b i) * ε)ᴴ * (M.left (F.b j) * ε)) () () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitColumns, Matrix.of_apply]
  have e : ((unitColumns F M ε)ᴴ * unitColumns F M ε) i j = (εᴴ * M.left (F.b i * F.b j) * ε) () () := by
    rw [e0, conjTranspose_mul, ← M.left_star, F.sa i, map_mul]
    simp only [Matrix.mul_assoc]
  rw [e, h, F.orthonormal, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

/-- The matrix of a composite of maps of the balanced word category. -/
theorem bal_mat_comp {X Y Z : BalObj A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mat (BalObj.hom (f ≫ g)) = mat (BalObj.hom g) * mat (BalObj.hom f) :=
  BimCat.mat_comp (M := X.bo) (N := Y.bo) (P := Z.bo) f g

/-- The matrix of the adjoint of a map of the balanced word category. -/
theorem bal_mat_adjoint {X Y : BalObj A} (f : X ⟶ Y) :
    mat (BalObj.hom ((BalObj.monoidalDagger A).adjoint f)) = (mat (BalObj.hom f))ᴴ := rfl

/-- **The host of two strands is standard** (Lemma 15.17): if the units of the strands have
the Gram `c_R` and `c_L` times the identity, the strand `R` has dimension `c_R τ(1)` and the left
action of `K` on the strand `L` has the trace `c_L τ`, the flat unit of the host has squared norm
`c_R c_L τ(1)`, the dimension of `R ⊗ L`. -/
theorem CutStrands.flatStandard {R : PositiveRead (BalObj.monoidalDagger A)} (Ks : CutStrands R)
    (cR cL : ℂ)
    (unitR : (mat (BalObj.hom Ks.KR.A.unit))ᴴ * mat (BalObj.hom Ks.KR.A.unit) = cR • 1)
    (unitL : (mat (BalObj.hom Ks.KL.A.unit))ᴴ * mat (BalObj.hom Ks.KL.A.unit) = cL • 1)
    (dimR : (Fintype.card Ks.KR.A.obj.bo.bim.ι : ℂ) = cR * F.τ 1)
    (freeL : ∀ x, (Ks.KL.A.obj.bo.bim.left x).trace = cL * F.τ x) :
    Ks.host.FlatStandard := by
  have hu : (mat (BalObj.hom Ks.host.unit))ᴴ * mat (BalObj.hom Ks.host.unit) = (cL * cR) • 1 := by
    have e := congrArg (fun f => mat (BalObj.hom f))
      (twistedUnit_comp_adjoint (D := BalObj.monoidalDagger A) Ks.KR.A.unit Ks.KL.A.unit)
    simp only [bal_mat_comp, bal_mat_adjoint] at e
    change (mat (BalObj.hom Ks.host.unit))ᴴ * mat (BalObj.hom Ks.host.unit) =
      (mat (BalObj.hom Ks.KL.A.unit))ᴴ * mat (BalObj.hom Ks.KL.A.unit) *
        ((mat (BalObj.hom Ks.KR.A.unit))ᴴ * mat (BalObj.hom Ks.KR.A.unit)) at e
    rw [e, unitR, unitL, smul_mul_smul_comm, Matrix.one_mul]
  unfold GradedHost.FlatStandard SymPlGH.Evaluation.Odd.Fine.FlatStandard
  have lhs : ((mat (BalObj.hom Ks.host.unit) * refOne F)ᴴ * (mat (BalObj.hom Ks.host.unit) * refOne F)) () () =
      cL * cR * F.τ 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mat (BalObj.hom Ks.host.unit))ᴴ, hu,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, refOne_normSq, smul_eq_mul]
  rw [lhs]
  change _ = ((Fintype.card (BimCat.tensorObj Ks.KR.A.obj.bo Ks.KL.A.obj.bo).bim.ι : ℕ) : ℂ)
  rw [card_tensorObj, RefBimodule.trace_balancing_of_free_left _ _ F cL freeL, dimR]
  ring

end Bal

/-! ### The opened letters with the unit of ones -/

section Opened

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedLetterData

variable (D : OpenedLetterData laws std hV hp)

/-- **The opened letter is free of rank `|Y|` on the left**: the left action of `x` has the trace
`|Y| τ(x)` (the proof of Lemma 15.16). -/
theorem trace_letter_left (x : cornerAlg hV) :
    (D.letter.bim.left x).trace = Fintype.card D.Y * (cornerRefFrobenius hV).τ x := by
  have hx : (x : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * (Supported.pre x : Matrix X X ℂ) * V := by
    rw [← cornerHom_apply hV, Supported.pre_spec]
  rw [letter_left, ← hx]
  exact (by rw [trace_kronecker, trace_one, cornerTau_eq_trace (laws := laws) (hp := hp)]; ring :
    (((x : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ).trace =
      Fintype.card D.Y * (cornerRefFrobenius hV).τ x)

/-- **The dimension of the opened letter** is `|Y| τ(1)`. -/
theorem card_letter :
    (Fintype.card D.letter.bim.ι : ℂ) = Fintype.card D.Y * (cornerRefFrobenius hV).τ 1 := by
  rw [← D.trace_letter_left 1, map_one, Matrix.trace_one]

/-- **The opened unit of ones is the seed of the vector of ones.** -/
theorem unit_eq_seedCol (hu : D.u = columnTensor η (onesCol D.Y)) :
    D.Wᴴ * D.u = D.seedCol (onesCol D.Y) := by
  rw [hu, W_adj, kronecker_mul_columnTensor, Matrix.one_mul]
  ext ⟨i, y⟩ t
  rfl

/-- **The counit of a seed** is the trace of the corner times the squared length of its vector. -/
theorem seedVec_trace_mul (w : Matrix D.Y Unit ℂ) (x : cornerAlg hV) :
    ((D.seedVec w)ᴴ * D.letter.bim.left x * D.seedVec w) () () =
      (cornerRefFrobenius hV).τ x * (wᴴ * w) () () := by
  have key : ∀ w' : Matrix D.Y Unit ℂ, ((D.seedVec w')ᴴ * D.letter.bim.left x * D.seedVec w') () () =
      ((Vᴴ * η)ᴴ * (Vᴴ * (Supported.pre x : Matrix X X ℂ) * η)) () () * (w'ᴴ * w') () () := by
    intro w'
    rw [letter_left]
    change ((D.seedCol w')ᴴ * ((Vᴴ * (Supported.pre x : Matrix X X ℂ) * V) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) *
      D.seedCol w') () () = _
    rw [Matrix.mul_assoc, mul_seedCol, leftW_seed (D := D) w' (Supported.pre x).2, seedCol_inner]
  rcases isEmpty_or_nonempty D.Y with hY | ⟨⟨y₀⟩⟩
  · have h0 : (wᴴ * w) () () = 0 := by simp [Matrix.mul_apply]
    rw [key, h0, mul_zero, mul_zero]
  · let e : Matrix D.Y Unit ℂ := Matrix.of fun y _ => if y = y₀ then 1 else 0
    have he : (eᴴ * e) () () = 1 := by
      simp [e, Matrix.mul_apply, conjTranspose_apply]
    have h1 := seedVec_trace (D := D) he x
    rw [key, he, mul_one] at h1
    rw [key, h1]

/-- **The counit of the opened unit of ones** is `|Y| τ`. -/
theorem unit_counit_ones (hu : D.u = columnTensor η (onesCol D.Y)) (x : cornerAlg hV) :
    ((show Matrix D.letter.bim.ι Unit ℂ from D.Wᴴ * D.u)ᴴ * D.letter.bim.left x *
      (show Matrix D.letter.bim.ι Unit ℂ from D.Wᴴ * D.u)) () () =
      Fintype.card D.Y * (cornerRefFrobenius hV).τ x := by
  have e : (show Matrix D.letter.bim.ι Unit ℂ from D.Wᴴ * D.u) = D.seedVec (onesCol D.Y) :=
    D.unit_eq_seedCol hu
  rw [e]
  have h := D.seedVec_trace_mul (onesCol D.Y) x
  have hones : ((onesCol D.Y)ᴴ * onesCol D.Y) () () = Fintype.card D.Y := by
    simp [onesCol, Matrix.mul_apply, conjTranspose_apply]
  rw [hones, mul_comm] at h
  exact h

end OpenedLetterData

variable {L : Type} (Ds : L → OpenedLetterData laws std hV hp)

/-- **The unit of an opened letter with the unit of ones has the Gram `|Y|` times the identity.** -/
theorem OpenedLetterData.unit_gram_ones (a : L) (hu : (Ds a).u = columnTensor η (onesCol (Ds a).Y)) :
    (mat (BalObj.hom (openedFrobeniusAlgebra Ds a).unit))ᴴ *
      mat (BalObj.hom (openedFrobeniusAlgebra Ds a).unit) = (Fintype.card (Ds a).Y : ℂ) • 1 := by
  have e : mat (BalObj.hom (openedFrobeniusAlgebra Ds a).unit) =
      unitColumns (cornerRefFrobenius hV) (Ds a).letter.bim ((Ds a).Wᴴ * (Ds a).u) := by
    rw [BalObj.mat_eq_bflat]
    erw [FlatFrobeniusData.bflat_frobeniusAlgebra_unit]
    dsimp only [openedFrobeniusAlgebra, FlatFrobeniusData.frobeniusAlgebra, letterObj, balTree,
      MonoidalCategoryStruct.tensorUnit, BalObj.bQ, BimTree.Q]
    simp only [conjTranspose_one]
    erw [Matrix.one_mul, Matrix.mul_one]
    rfl
  rw [e]
  exact unitColumns_gram _ _ _ ((Ds a).unit_counit_ones hu)

end Opened

/-! ### The fine host at a component -/

section Fine

open SymPlGH SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) {n : ℕ} {sort : Fin (n + 2) → Bool} {k : ℕ}
  (R : d.codeFamily.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  (pass : ∀ p : Bool, PassesCarrier (d.codeFamily.compMulOf sort R.ι) R.unitCol
      (d.codeFamily.compPass (d.strandCarrier p) sort R.ι) (V * Vᴴ))
  (hk : 0 < (cornerRefFrobenius hV).k)
  (full : ∀ s, d.codeFamily.slotCount sort s = Fintype.card (d.codeFamily.X s))

/-- **The host of the two opened fine strands at a component is standard** (Lemma 15.17):
its flat unit has squared norm `|Y_R| |Y_L| τ(1)`, the dimension of the host. -/
theorem cutStrands_flatStandard (vacR : Fin (d.codeFamily.slotCount sort true))
    (vacL : Fin (d.codeFamily.slotCount sort false))
    (hzR : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R true vacR (d.root true)) = Vᴴ)
    (hzL : Vᴴ * rightMulM (d.codeFamily.compMulOf sort R.ι) (slotIdem R false vacL (d.root false)) = Vᴴ)
    (hmin : ∀ z, PassingProj (d.codeFamily.compMulOf sort R.ι) R.unitCol R.specialDaggerFrobenius
      (d.strandPassages R) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin).host.FlatStandard := by
  have hR := OpenedLetterData.unit_gram_ones (d.codeLetters R hV hp pass) (.inl true) rfl
  have hL := OpenedLetterData.unit_gram_ones (d.codeLetters R hV hp pass) (.inl false) rfl
  have dR := (d.codeLetters R hV hp pass (.inl true)).card_letter
  have fL := (d.codeLetters R hV hp pass (.inl false)).trace_letter_left
  exact CutStrands.flatStandard (d.cutStrands R hV hp pass hk full vacR vacL hzR hzL hmin) _ _ hR hL dR fL

end FineCodeData

end Fine

end SymPlGH.Evaluation.Odd.Fine
