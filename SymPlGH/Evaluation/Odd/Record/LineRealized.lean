module

public import SymPlGH.Evaluation.Odd.Record.RealizedActual
public import SymPlGH.Decision.Spaces.Pair.TwistLines
public import SymPlGH.Evaluation.Odd.Detectors.ProjLetters
public import SymPlGH.Evaluation.Odd.Fine.CornerSlotUnit
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The record matrices of the expressions on the twisted lines (Sections 13, 43 and 44)

Section 43 (the leaves, joins and bends of the expressions on the lines `L_g`), Section 44 (every expression on the
full powers is a single actual supported map up to scale; in particular `u u^*`, for the normalization of Section 43,
is the restriction of an actual bimodule projection on the whole output word), Section 13.

* `Fine.OpenedCarrierData.isBimMat_uncompress`: a map of opened carriers is the compression of the bimodule matrix
  `W₂ f W₁ᴴ`;
* `ReadWords.extBase`, `ReadWords.exists_actual_of_extBase`: a map into a word with projection letters read on a base
  word (the isometry `extJ` of the word into its base word); **the projection of the map is actual up to scale when the
  projection of its reading is**;
* `openedRegCoord`, `regCoord`: **the regular coordinates of a map from a line into a word of the record**: the
  coordinates in the opened carrier of the word of its values at the points of the basis columns (`BimCat.lineCoord`
  at `Fine.cornerPoint`), read in the regular coordinates of the record; `regCoord_dictionary`: the transport to the
  opened carrier of the column projection of the map is the compression of the product of its regular coordinates
  with their adjoint.

At a chain datum on the words in the range letters of shores over the opened words of a frame bank, with twisted
lines over it, a record placement matched with the bank and the letters of the chain read as letters of the record:

* `exprBase`: **an expression read on the base word of its word**: its map, then the isometry of its word into the base
  word, the word of letters of its record word (`baseWord_ext`);
* `recM`: **the record matrix of an expression**, the regular coordinates of `exprBase`;
* `realProj_of_realized` (Section 44): **the column projections are actual up to scale** (`TwistLines.RealProj`) when
  the record matrices of the expressions are realized by members with no leg.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {D₁ D₂ : OpenedCarrierData laws std hV hp}

/-- A matrix between opened carriers intertwining the left actions and the right actions of the corner, read
through the coordinates `W`, is a bimodule matrix. -/
theorem isBimMat_W_mul_Wadj (M₀ : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ)
    (hl : ∀ A ∈ regularAlg m laws, M₀ * ((Vᴴ * A * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) =
      ((Vᴴ * A * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * M₀)
    (hr : ∀ T ∈ regularAlg m laws, M₀ * D₁.rightW T = D₂.rightW T * M₀) :
    IsBimMat D₁ D₂ (D₂.W * M₀ * D₁.Wᴴ) := by
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · calc D₂.W * M₀ * D₁.Wᴴ * (A ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))
        = D₂.W * (M₀ * ((Vᴴ * A * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ))) * D₁.Wᴴ := by
          rw [Matrix.mul_assoc (D₂.W * M₀), ← D₁.left_Wadj hA]
          simp only [Matrix.mul_assoc]
      _ = (A ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * (D₂.W * M₀ * D₁.Wᴴ) := by
          rw [hl A hA, ← Matrix.mul_assoc, D₂.W_left hA]
          simp only [Matrix.mul_assoc]
  · have e₁ : D₁.Wᴴ * openedRight m η D₁.c T = D₁.rightW T * D₁.Wᴴ := by
      calc D₁.Wᴴ * openedRight m η D₁.c T = D₁.Wᴴ * D₁.W * D₁.Wᴴ * openedRight m η D₁.c T := by
            rw [D₁.W_iso, Matrix.one_mul]
        _ = D₁.Wᴴ * (D₁.W * D₁.Wᴴ * openedRight m η D₁.c T) := by simp only [Matrix.mul_assoc]
        _ = D₁.rightW T * D₁.Wᴴ := by
            rw [D₁.proj_openedRight]
            simp only [OpenedCarrierData.rightW, Matrix.mul_assoc]
    calc D₂.W * M₀ * D₁.Wᴴ * openedRight m η D₁.c T
        = D₂.W * (M₀ * D₁.rightW T) * D₁.Wᴴ := by
          rw [Matrix.mul_assoc (D₂.W * M₀), e₁]
          simp only [Matrix.mul_assoc]
      _ = openedRight m η D₂.c T * (D₂.W * M₀ * D₁.Wᴴ) := by
          rw [hr T hT, ← Matrix.mul_assoc, D₂.W_right]
          simp only [Matrix.mul_assoc]

/-- The matrix of a map of opened carriers, in the coordinates of the openings. -/
abbrev openedMat (f : D₁.letter ⟶ D₂.letter) : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ := BimCat.mat f

/-- **A map of opened carriers is the compression of a bimodule matrix**: `W₂ f W₁ᴴ` commutes with the left
multiplications and with the right actions through the passages. -/
theorem isBimMat_uncompress (f : D₁.letter ⟶ D₂.letter) : IsBimMat D₁ D₂ (D₂.W * openedMat f * D₁.Wᴴ) := by
  refine isBimMat_W_mul_Wadj _ (fun A hA => ?_) (fun T hT => ?_)
  · have hl := f.left_comm (⟨cornerHom hV ⟨A, hA⟩, ⟨A, hA⟩, rfl⟩ : cornerAlg hV)
    have h₁ : D₁.letter.bim.left (⟨cornerHom hV ⟨A, hA⟩, ⟨A, hA⟩, rfl⟩ : cornerAlg hV) =
        (Vᴴ * A * V) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ) := Supported.cornerLeft_mk D₁.supported ⟨A, hA⟩
    have h₂ : D₂.letter.bim.left (⟨cornerHom hV ⟨A, hA⟩, ⟨A, hA⟩, rfl⟩ : cornerAlg hV) =
        (Vᴴ * A * V) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ) := Supported.cornerLeft_mk D₂.supported ⟨A, hA⟩
    change BimCat.mat f * D₁.letter.bim.left _ = D₂.letter.bim.left _ * BimCat.mat f at hl
    rw [h₁, h₂] at hl
    exact hl
  · have hr := f.right_comm (op (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV))
    have h₁ : D₁.letter.bim.right (op (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV)) = D₁.rightW T := by
      rw [show D₁.letter.bim.right (op (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV)) =
        D₁.bim.right (op ⟨T, hT⟩) from Supported.cornerRight_mk D₁.supported ⟨T, hT⟩]
      change (Vᴴ ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * openedRight m η D₁.c T * (V ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) = _
      rw [OpenedCarrierData.rightW, W_adj]
      rfl
    have h₂ : D₂.letter.bim.right (op (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV)) = D₂.rightW T := by
      rw [show D₂.letter.bim.right (op (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV)) =
        D₂.bim.right (op ⟨T, hT⟩) from Supported.cornerRight_mk D₂.supported ⟨T, hT⟩]
      change (Vᴴ ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * openedRight m η D₂.c T * (V ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) = _
      rw [OpenedCarrierData.rightW, W_adj]
      rfl
    change BimCat.mat f * D₁.letter.bim.right _ = D₂.letter.bim.right _ * BimCat.mat f at hr
    rw [h₁, h₂] at hr
    exact hr

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F} {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  {L : Type} {B : L → BimCat F} {β : L → Word L₀}

/-- **A map into a word with projection letters, read on a base word**: the map, the isometry of the word into its
base word (`extJ`), and the identification of that base word with the given word. -/
def extBase (j : ∀ a, B a ⟶ Words.real read₀ (β a)) {Lo : BimCat F} {y : Word (L ⊕ ProjLetter act₀)}
    {w : Word L₀} (hw : baseWord (Sum.elim β ProjLetter.base) y = w) (u : Lo ⟶ Words.real (extRead act₀ B) y) :
    Lo ⟶ Words.real read₀ w :=
  u ≫ extJ j y ≫ eqToHom (congrArg (Words.real read₀) hw)

/-- **The projection of a map into a word with projection letters is actual up to scale when the projection of its
reading on the base word is** (Section 44): the actual maps of the words with projection letters are the actual maps of
their base words conjugated by the isometries into the base words, and the projection of the map is the projection of
its reading, conjugated by the isometry. -/
theorem exists_actual_of_extBase {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
    (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (j a) ≫ j a) :
      @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈ act₀.actual)
    {Lo : BimCat F} {y : Word (L ⊕ ProjLetter act₀)} {w : Word L₀}
    (hw : baseWord (Sum.elim β ProjLetter.base) y = w) (u : Lo ⟶ Words.real (extRead act₀ B) y)
    (h : (InducedCategory.homMk (BimCat.adj (extBase j hw u) ≫ extBase j hw u) :
        @Quiver.Hom (Words read₀) _ w w) = 0 ∨
      ∃ c : ℂ, c ≠ 0 ∧ c • (InducedCategory.homMk (BimCat.adj (extBase j hw u) ≫ extBase j hw u) :
        @Quiver.Hom (Words read₀) _ w w) ∈ act₀.actual) :
    ∃ (A : @Quiver.Hom (Words (extRead act₀ B)) _ y y) (c : ℂ), A ∈ (extAct B β j hj hp).actual ∧
      BimCat.adj u ≫ u = c • A.hom := by
  subst hw
  have hU : extBase j rfl u = u ≫ extJ j y := by
    rw [extBase, eqToHom_refl, Category.comp_id]
  have hJ : extJ j y ≫ BimCat.adj (extJ j y) = 𝟙 _ := extJ_iso hj y
  have key : BimCat.adj u ≫ u =
      extJ j y ≫ (BimCat.adj (u ≫ extJ j y) ≫ u ≫ extJ j y) ≫ BimCat.adj (extJ j y) := by
    rw [Pair.BimWordRealization.adj_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hJ, hJ, Category.comp_id]
  rw [hU] at h
  rcases h with h0 | ⟨c, hc, hcf⟩
  · refine ⟨𝟙 _, 0, (extAct B β j hj hp).id_mem _, ?_⟩
    have h0' : BimCat.adj (u ≫ extJ j y) ≫ u ≫ extJ j y = 0 := congrArg InducedCategory.Hom.hom h0
    rw [zero_smul, key, h0', Limits.zero_comp, Limits.comp_zero]
  · refine ⟨InducedCategory.homMk (extJ j y ≫ (c • (BimCat.adj (u ≫ extJ j y) ≫ u ≫ extJ j y)) ≫
      BimCat.adj (extJ j y)), c⁻¹, ⟨_, hcf, rfl⟩, ?_⟩
    change BimCat.adj u ≫ u = c⁻¹ • (extJ j y ≫ (c • (BimCat.adj (u ≫ extJ j y) ≫ u ≫ extJ j y)) ≫
      BimCat.adj (extJ j y))
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact key

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- Reading a matrix through equivalences keeps its product with its adjoint. -/
theorem reindex_mul_conjTranspose {m₁ n₁ m₂ n₂ : Type} [Fintype n₁] [Fintype n₂] (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂)
    (Z : Matrix m₁ n₁ ℂ) :
    Matrix.reindex e₁ e₂ Z * (Matrix.reindex e₁ e₂ Z)ᴴ = Matrix.reindex e₁ e₁ (Z * Zᴴ) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]

/-- Reading back a product read through equivalences, its product with its adjoint is the conjugate of the product of
the second factor with its adjoint. -/
theorem reindex_reindex_symm_mul_conjTranspose {m₁ n₁ m₂ n₂ k : Type} [Fintype n₁] [Fintype n₂] [Fintype k]
    (e₁ : m₁ ≃ m₂) (e₂ : n₁ ≃ n₂) (W : Matrix m₂ k ℂ) (C : Matrix k n₂ ℂ) :
    Matrix.reindex e₁ e₁ (Matrix.reindex e₁.symm e₂.symm (W * C) * (Matrix.reindex e₁.symm e₂.symm (W * C))ᴴ) =
      W * (C * Cᴴ) * Wᴴ := by
  rw [reindex_mul_conjTranspose, ← Matrix.reindex_symm, Equiv.apply_symm_apply, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)

section Coord

/-- The coordinates in the points of the basis columns of a map from a line into the opened carrier of a word, read
in the coordinates of the opening. -/
abbrev openedCoord (w : Word Lt) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (u : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass w) :
    Matrix (Fin r × (Fine.wordData R hV hp P pass w).Y) (Fin D.rdim) ℂ :=
  BimCat.lineCoord u fun i => Fine.cornerPoint R hV (Chains.basisCol i)

/-- **The regular coordinates of a map from a line into the opened carrier of a word of the record**: the coordinates
of its values at the points of the basis columns, in the regular coordinates of the record. -/
def openedRegCoord (w : List (Fin D.letters)) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w)) :
    Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) ℂ :=
  Matrix.reindex ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord w)).symm (Equiv.prodPUnit D.Reg).symm
    ((Fine.wordData R hV hp P pass (m.word w)).W * openedCoord (m.word w) U)

/-- **The column projection of a map from a line into the opened carrier of a word is the compression of the product
of its regular coordinates with their adjoint** (the points of the basis columns expand the corner in its trace
form). -/
theorem openedRegCoord_dictionary (h_vv : V * Vᴴ = 1) (w : List (Fin D.letters))
    {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w)) :
    ∃ hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w))
        (Fine.wordData R hV hp P pass (m.word w)) (m.reindex w w (openedRegCoord m w U * (openedRegCoord m w U)ᴴ)),
      BimCat.adj U ≫ U = Fine.OpenedCarrierData.cmpHom _ hb := by
  have hmat : Fine.OpenedCarrierData.openedMat (BimCat.adj U ≫ U) =
      openedCoord (m.word w) U * (openedCoord (m.word w) U)ᴴ :=
    BimCat.mat_adj_comp_lineCoord U _ (Fine.cornerPoint_span R hV h_vv)
  have hre : m.reindex w w (openedRegCoord m w U * (openedRegCoord m w U)ᴴ) =
      (Fine.wordData R hV hp P pass (m.word w)).W * Fine.OpenedCarrierData.openedMat (BimCat.adj U ≫ U) *
        (Fine.wordData R hV hp P pass (m.word w)).Wᴴ := by
    rw [hmat]
    exact reindex_reindex_symm_mul_conjTranspose (n₁ := D.Reg × WordIdx D.letterDim []) _ (Equiv.prodPUnit D.Reg) _ _
  have hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w))
      (Fine.wordData R hV hp P pass (m.word w)) (m.reindex w w (openedRegCoord m w U * (openedRegCoord m w U)ᴴ)) := by
    rw [hre]
    exact Fine.OpenedCarrierData.isBimMat_uncompress _
  refine ⟨hb, ?_⟩
  apply BimCat.mat_injective
  refine Eq.trans ?_ (Fine.OpenedCarrierData.mat_cmpHom _ hb).symm
  rw [hre, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Fine.OpenedCarrierData.W_iso, Matrix.one_mul, Matrix.mul_assoc,
    Fine.OpenedCarrierData.W_iso, Matrix.mul_one]

/-- **The regular coordinates of a map from a line into the reading of a word of the record**: those of the map read
in the opened carrier of the word. -/
abbrev regCoord (w : List (Fin D.letters)) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (u : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word w)) :
    Matrix (D.Reg × WordIdx D.letterDim w) (D.Reg × WordIdx D.letterDim []) ℂ :=
  openedRegCoord m w (u ≫ (Fine.wordIso R hV hp P pass (m.word w)).hom)

/-- **The transport to the opened carrier of the column projection of a map from a line into the reading of a word is
the compression of the product of its regular coordinates with their adjoint.** -/
theorem regCoord_dictionary (h_vv : V * Vᴴ = 1) (w : List (Fin D.letters))
    {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (u : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word w)) :
    ∃ hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (m.word w))
        (Fine.wordData R hV hp P pass (m.word w)) (m.reindex w w (regCoord m w u * (regCoord m w u)ᴴ)),
      Fine.wordTransport R hV hp P pass (BimCat.adj u ≫ u) = Fine.OpenedCarrierData.cmpHom _ hb := by
  obtain ⟨hb, h⟩ := openedRegCoord_dictionary m h_vv w (u ≫ (Fine.wordIso R hV hp P pass (m.word w)).hom)
  refine ⟨hb, ?_⟩
  rw [← h, Fine.wordTransport, Pair.BimWordRealization.adj_comp, Fine.adj_wordIso]
  simp only [Category.assoc]

end Coord

variable {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (Tl : Pair.TwistLines (Dc.ext rl h₀) (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))
  (recLetter : Bool → Fin D.letters)

/-- The letters of the record of a word of the chain. -/
abbrev recWord (w : List Bool) : List (Fin D.letters) := w.map recLetter

variable (rl h₀) in
/-- The words of the chain on the larger letters are the images of its words. -/
theorem ext_wordObj : ∀ w : List Bool, (Dc.ext rl h₀).wordObj w = ReadWords.inlWord (Dc.wordObj w)
  | [] => rfl
  | b :: w => by
    change Word.tensor ((Dc.ext rl h₀).letter b) ((Dc.ext rl h₀).wordObj w) =
      ReadWords.inlWord (Word.tensor (Dc.letter b) (Dc.wordObj w))
    rw [ext_wordObj w]
    cases b <;> rfl

/-- **The base word of a word of the chain is the word of letters of its record word**, when each letter of the
chain is a range letter on one letter of the record. -/
theorem baseWord_wordObj
    (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b))) :
    ∀ w : List Bool, ReadWords.baseWord (fun a => (rl a).base) (Dc.wordObj w) = m.word (recWord recLetter w)
  | [] => rfl
  | b :: w => by
    change Word.tensor (ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b))
        (ReadWords.baseWord (fun a => (rl a).base) (Dc.wordObj w)) =
      Word.tensor (.letter (m.letter (recLetter b))) (m.word (recWord recLetter w))
    rw [hletter b, baseWord_wordObj hletter w]

variable (rl h₀) in
/-- **The base word of a word of the chain on the larger letters is the word of letters of its record word.** -/
theorem baseWord_ext
    (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
    (w : List Bool) :
    ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base) ((Dc.ext rl h₀).wordObj w) =
      m.word (recWord recLetter w) := by
  rw [ext_wordObj rl h₀ w, ReadWords.baseWord_inl, baseWord_wordObj m recLetter hletter w]

variable (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

variable {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (lw i))}

/-- **An expression read on the base word of its word**: its map, then the isometry of its word into its base word,
the word of letters of its record word. -/
def exprBase {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut g) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (m.word (recWord recLetter e.wd)) :=
  ReadWords.extBase (fun a => (rl a).j) (baseWord_ext m rl h₀ recLetter hletter e.wd) e.ev

/-- **The record matrix of an expression**: the regular coordinates of the expression read on the base word of its
word. -/
def recM {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter e.wd)) (D.Reg × WordIdx D.letterDim []) ℂ :=
  regCoord m (recWord recLetter e.wd) (exprBase m Tl recLetter hletter e)

/-- **The column projections are actual up to scale when the record matrices of the expressions are realized**
(Section 44: every expression on the full powers is a single actual supported map up to scale): the hypothesis
`RealProj` of the table, from the realization of `recM` with no leg, the bridge to the actual maps of the frame bank
(`PlacementMatch.actual_of_realized`), and the isometries of the words into their base words. -/
theorem realProj_of_realized (h_vv : V * Vᴴ = 1) (hadj : Rp.AdjointClosed)
    (hR : ∀ (g : Tl.Gl) (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g),
      S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter e.wd)))
        (recM m Tl recLetter hletter e)) :
    Tl.RealProj (m := mm) (ll := ll) (lw := lw) (lst := lst) := by
  intro g e
  obtain ⟨hb, hdict⟩ := regCoord_dictionary m h_vv (recWord recLetter e.wd) (exprBase m Tl recLetter hletter e)
  exact ReadWords.exists_actual_of_extBase (fun a => (rl a).iso) (fun a => (rl a).proj)
    (baseWord_ext m rl h₀ recLetter hletter e.wd) e.ev
    (m.actual_of_realized R hV hp pass (((hR g e).adjoint sort S R hadj).comp sort S R (hR g e)) hb
      (InducedCategory.homMk (BimCat.adj (exprBase m Tl recLetter hletter e) ≫ exprBase m Tl recLetter hletter e))
      hdict)

end SymPlGH.Evaluation.Odd.Record
