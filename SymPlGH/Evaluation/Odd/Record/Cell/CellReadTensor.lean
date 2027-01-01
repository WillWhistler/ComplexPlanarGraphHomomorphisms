module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPointReads
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedTensor
public import SymPlGH.Evaluation.Frames.LeftTensorOneKron
public import SymPlGH.Core.MixedMatrixWord
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The tensor rule of the reading at the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (in its proof, the base change: the realisation of a lift `X` at the first pair of slots of `K`
is `X^1 := F_B(U X)`; (b): the bundle product of two lifts is the balanced product of their realisations at the two
pairs of slots), Lemma 13.19 (successive tensorators agree), Lemma 13.25 (the tensor rule: for `f (x) f'` on `YZ`
split by `delta`, the second branch is moved past `F(Y)` by `chi_Y`, and the two completions are applied in
parallel), Lemma 15.16 (the realized alphabets).

The base word of the word of a concatenation `T T'` of lists of the letters `W`, `Wᵛ` is, letter by letter, the product
of the base words of the words of `T` and `T'`, so its coordinates are the pairs of their coordinates
(`wireAppendEquiv`). The isometry of a word in the letters `W`, `Wᵛ` into its base word is unitary (`ExtCoiso`): the
letter `W` is its own base word, and the letter `Wᵛ` enters through the unitary comparison of the genuine dual of the
wire with the opening of the dual carrier. Hence at the cell the identity of such a word reads as `1`
(`cellRead_id_of_coiso`), and the comparison `T T' ≅ T ⊗ T'` of the chain, built from inverse left unitors, inverse
associators and left whiskerings, reads as the matrix of the bijection of coordinates (`cellRead_appendIso_hom`,
`cellRead_appendIso_inv`). With the realization of a tensor product of maps of words (`Realized.realize_tensor`) and
the tensor rule of the reading at the cell (`cellRead_tensorHom`):

* `cellLastRead_tensorHom`: **the reading at the cell of a tensor product of actual maps of words over the alphabet of
  the two vacuum lifts**, on the pairs of coordinates of the two base words, is the left tensor rule through the passage
  of the frame of the last two slots past the base word of the first target, after the right tensor rule;
* at the cell of a support pair (`RNatCell`): the coordinates `cellAppendEquiv` of the base word of a tensor product of
  words, the tensor rule on the tuples of the last two slots (`cellLastReadY_tensorHom`) and on the pairs of outer
  points (`pairReadAll_tensorHom`).
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

/-! ### Matrices of bijections of coordinates -/

section EquivMat

without_info_trees
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The adjoint of the left unitor matrix is the matrix of the bijection `y ↦ ((), y)`.** -/
theorem conjTranspose_leftUnitorMat (Y : Type) [Fintype Y] [DecidableEq Y] :
    (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = ofEquiv (Equiv.punitProd Y).symm := by
  ext ⟨⟨⟩, y⟩ y'
  simp only [conjTranspose_apply, CodeFamily.Carrier.leftUnitorMat, ofEquiv_apply, of_apply,
    Equiv.punitProd_symm_apply, Prod.mk.injEq, true_and]
  by_cases h : y = y' <;> simp [h]

/-- **The reassociation after the identity tensored with the matrix of a bijection** is the matrix of the bijection
followed by the reassociation of the coordinates. -/
theorem assocMat_mul_one_kronecker_ofEquiv {A P Q X : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X] (e : X ≃ P × Q) :
    CodeFamily.Carrier.assocMat A P Q * ((1 : Matrix A A ℂ) ⊗ₖ ofEquiv e) =
      ofEquiv (((Equiv.refl A).prodCongr e).trans (Equiv.prodAssoc A P Q).symm) := by
  ext ⟨⟨a, p⟩, q⟩ ⟨a', x⟩
  rw [CodeFamily.Carrier.assocMat_mul_apply]
  rcases hx : e x with ⟨p', q'⟩
  simp only [kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, Prod.map_apply, id, hx, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [ha, hp, hq]

/-- The adjoint of the identity tensored with the matrix of a bijection. -/
theorem conjTranspose_one_kronecker_ofEquiv {X : Type} [Fintype X] [DecidableEq X] (e : α ≃ β) :
    ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ ofEquiv e.symm := by
  rw [conjTranspose_kronecker, conjTranspose_one, ofEquiv_adj]

/-- The adjoint of the identity tensored with the left unitor matrix is the matrix of the bijection `y ↦ ((), y)`. -/
theorem conjTranspose_one_kronecker_leftUnitorMat {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] :
    ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Y)ᴴ =
      (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (Equiv.punitProd Y).symm := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_leftUnitorMat]

/-- **A matrix conjugated by the matrices of bijections of the coordinates, reindexed back by the bijections, is the
matrix.** -/
theorem one_kronecker_ofEquiv_conj_submatrix {X X₁ X₂ A₁ B₁ A₂ B₂ : Type} [Fintype X] [DecidableEq X]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂] [Fintype A₁] [DecidableEq A₁] [Fintype B₁]
    [DecidableEq B₁] [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂] (e₁ : X₁ ≃ A₁ × B₁)
    (e₂ : X₂ ≃ A₂ × B₂) (N : Matrix (X × (A₂ × B₂)) (X × (A₁ × B₁)) ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₂.symm * N * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₁)).submatrix
      (Prod.map id e₂.symm) (Prod.map id e₁.symm) = N := by
  rw [← ofEquiv_refl, ofEquiv_prod, ofEquiv_prod, mul_ofEquiv, ofEquiv_mul]
  ext ⟨t, a, b⟩ ⟨t', c, e⟩
  simp

end EquivMat

/-! ### The left and right tensor rule under a bijection of the coordinates of the reference -/

section Reindex

without_info_trees
variable {X X' Z Y Y' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Z] [DecidableEq Z]
  [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The passage matrix of a reindexed passage. -/
theorem passInMat_reindex (f : X' ≃ X) (c : Matrix (Z × X) (X × Z) ℂ) :
    passInMat (c.submatrix ((Equiv.refl Z).prodCongr f) (f.prodCongr (Equiv.refl Z))) Y =
      (passInMat c Y).submatrix ((Equiv.refl Z).prodCongr (f.prodCongr (Equiv.refl Y)))
        (f.prodCongr (Equiv.refl (Z × Y))) := by
  ext ⟨z, x, y⟩ ⟨x', z', y'⟩
  simp [passInMat]

/-- An identity tensored with a reindexed matrix. -/
theorem one_kronecker_reindex (f : X' ≃ X) (g : Matrix (X × Y') (X × Y) ℂ) :
    (1 : Matrix Z Z ℂ) ⊗ₖ g.submatrix (f.prodCongr (Equiv.refl Y')) (f.prodCongr (Equiv.refl Y)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ g).submatrix ((Equiv.refl Z).prodCongr (f.prodCongr (Equiv.refl Y')))
        ((Equiv.refl Z).prodCongr (f.prodCongr (Equiv.refl Y))) := by
  ext ⟨z, x, y'⟩ ⟨z', x', y⟩
  simp [kroneckerMap_apply]

/-- **The left tensor rule is natural for a bijection of the coordinates of the reference** (Lemma 13.25). -/
theorem ltensorMat_reindex (f : X' ≃ X) (c : Matrix (Z × X) (X × Z) ℂ) (g : Matrix (X × Y') (X × Y) ℂ) :
    ltensorMat (c.submatrix ((Equiv.refl Z).prodCongr f) (f.prodCongr (Equiv.refl Z)))
        (g.submatrix (f.prodCongr (Equiv.refl Y')) (f.prodCongr (Equiv.refl Y))) =
      (ltensorMat c g).submatrix (f.prodCongr (Equiv.refl (Z × Y'))) (f.prodCongr (Equiv.refl (Z × Y))) := by
  unfold ltensorMat
  rw [passInMat_reindex, passInMat_reindex, one_kronecker_reindex, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]

/-- **The right tensor rule is natural for a bijection of the coordinates of the reference** (Lemma 13.25). -/
theorem rtensorMat_reindex (f : X' ≃ X) (g : Matrix (X × Y') (X × Y) ℂ) :
    rtensorMat (g.submatrix (f.prodCongr (Equiv.refl Y')) (f.prodCongr (Equiv.refl Y))) Z =
      (rtensorMat g Z).submatrix (f.prodCongr (Equiv.refl (Y' × Z))) (f.prodCongr (Equiv.refl (Y × Z))) := by
  ext ⟨x, y', z⟩ ⟨x', y, z'⟩
  simp [rtensorMat]

/-- **The left tensor rule through a unitary passage of the matrix of a bijection, after the inverse
reassociation**: the matrix of the bijection followed by the reassociation of the coordinates. -/
theorem assoc_ltensorMat_ofEquiv {A P Q X'' : Type} [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
    [Fintype Q] [DecidableEq Q] [Fintype X''] [DecidableEq X''] (c : Matrix (A × X) (X × A) ℂ) (hc : cᴴ * c = 1)
    (e : X'' ≃ P × Q) :
    ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A P Q)ᴴ)ᴴ * ltensorMat c ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) =
      (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (((Equiv.refl A).prodCongr e).trans (Equiv.prodAssoc A P Q).symm) := by
  rw [Frames.ltensorMat_one_kron c hc, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    ← mul_kronecker_mul, Matrix.one_mul, assocMat_mul_one_kronecker_ofEquiv]

end Reindex

/-! ### Ranges with a unitary isometry -/

section RangeCoiso

universe u₁ v₁

without_info_trees
variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear ℂ C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] {d₁ : MonoidalDagger C₁} {L₁ : Type} {read₁ : L₁ → C₁}
  (act₁ : ActualClass (ReadWords.dagger read₁ d₁))

/-- **A tensor product of actual maps is actual.** -/
alias actual_tensorHom_mem := SymPlGH.Evaluation.Odd.Detectors.Alpha.actual_tensorHom

/-- **The identity is a unitary.** -/
theorem adjoint_id_comp_id (X : C₁) : d₁.adjoint (𝟙 X) ≫ 𝟙 X = 𝟙 X := by
  rw [d₁.adjoint_id, Category.comp_id]

/-- **A unitary followed by the identity is a unitary.** -/
theorem adjoint_comp_id_comp_comp_id {X Y : C₁} (ι : X ⟶ Y) (hι : d₁.adjoint ι ≫ ι = 𝟙 Y) :
    d₁.adjoint (ι ≫ 𝟙 Y) ≫ ι ≫ 𝟙 Y = 𝟙 Y := by
  rw [Category.comp_id, hι]

end RangeCoiso

/-! ### The coordinates of the base word of a concatenation of words in the wire -/

section WireWords

universe u v

without_info_trees
variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {Lx L₀ : Type} {read : Lx → C₀}
  {d : MonoidalDagger (ReadWords.Words read)} {act : ActualClass d} (D : ChainData d act)
  (Y : L₀ → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (β : Lx → Word L₀)

/-- **The coordinates of the base word of a concatenation of words in the wire** (Lemma 13.19: successive tensorators
agree): the base word of the word of `T T'` is, letter by letter, the product of the base words of the words of `T`
and `T'`, so its coordinates are the pairs of their coordinates. -/
def wireAppendEquiv : ∀ T T' : List Bool,
    Fine.wordTy Y (ReadWords.baseWord β (D.wordObj (T ++ T'))) ≃
      Fine.wordTy Y (ReadWords.baseWord β (D.wordObj T)) × Fine.wordTy Y (ReadWords.baseWord β (D.wordObj T'))
  | [], _ => (Equiv.punitProd _).symm
  | b :: T, T' => ((Equiv.refl (Fine.wordTy Y (ReadWords.baseWord β (D.letter b)))).prodCongr
      (wireAppendEquiv T T')).trans (Equiv.prodAssoc _ _ _).symm

end WireWords

/-! ### Words with a unitary isometry into their base words -/

section Coiso

without_info_trees
variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {L₀ : Type} {read₀ : L₀ → BimCat F}
  {act₀ : ActualClass (ReadWords.dagger read₀ (BimCat.bimMonoidalDagger (F := F)))} {L : Type} {B : L → BimCat F}
  {β : L → Word L₀} (j : ∀ a, B a ⟶ Words.real read₀ (β a))

/-- **The isometry of a word into its base word is unitary**: its range projection is the identity of the base
word. -/
def ExtCoiso (u : Word (L ⊕ ReadWords.ProjLetter act₀)) : Prop :=
  (BimCat.bimMonoidalDagger (F := F)).adjoint (ReadWords.extJ j u) ≫ ReadWords.extJ j u = 𝟙 _

/-- A letter of `L` has a unitary isometry into its base word when its isometry is unitary. -/
theorem extCoiso_letter_inl (a : L)
    (h : (BimCat.bimMonoidalDagger (F := F)).adjoint (j a) ≫ j a = 𝟙 _) :
    ExtCoiso j (act₀ := act₀) (.letter (Sum.inl a)) := by
  unfold ExtCoiso
  exact h

/-- The empty word is coisometric. -/
theorem extCoiso_empty : ExtCoiso j (act₀ := act₀) .empty := by
  unfold ExtCoiso
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
  rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_id, Category.comp_id]

/-- Coisometric words are closed under tensor products. -/
theorem ExtCoiso.tensor {u v : Word (L ⊕ ReadWords.ProjLetter act₀)} (hu : ExtCoiso j u) (hv : ExtCoiso j v) :
    ExtCoiso j (.tensor u v) := by
  unfold ExtCoiso at hu hv ⊢
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (ReadWords.extJ j u ⊗ₘ ReadWords.extJ j v) ≫
    (ReadWords.extJ j u ⊗ₘ ReadWords.extJ j v) = 𝟙 _
  rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom', tensorHom_comp_tensorHom, hu, hv]
  exact id_tensorHom_id _ _

/-- **The transport of the identity of a word with a unitary isometry into its base word is the identity.** -/
theorem extHom_id_of_coiso {u : ReadWords.Words (ReadWords.extRead act₀ B)} (h : ExtCoiso j u) :
    ReadWords.extHom j (𝟙 u) = 𝟙 _ := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := F)).adjoint (ReadWords.extJ j u) ≫ 𝟙 _ ≫ ReadWords.extJ j u = 𝟙 _
  rw [Category.id_comp]
  exact h

/-- **Every word in the letters of a chain whose letters have unitary isometries into their base words has a unitary
isometry.** -/
theorem extCoiso_wordObj
    {act : ActualClass (ReadWords.dagger (ReadWords.extRead act₀ B) (BimCat.bimMonoidalDagger (F := F)))}
    (D : ChainData (ReadWords.dagger (ReadWords.extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))) act)
    (hl : ∀ b, ExtCoiso j (D.letter b)) : ∀ T : List Bool, ExtCoiso j (D.wordObj T)
  | [] => extCoiso_empty j
  | b :: T => (hl b).tensor j (extCoiso_wordObj D hl T)

end Coiso

/-! ### The reading at the cell of the structural maps of the words in the wire -/

section Cell


without_info_trees
open scoped RNatCell.Notation.Rng

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EW_2

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
open scoped RNatCell.Notation.CR_2

without_info_trees
open scoped RNatCell.Notation.LObj_2

without_info_trees
open scoped RNatCell.Notation.Alph

without_info_trees
open scoped RNatCell.Notation.YB_3

without_info_trees
open scoped RNatCell.Notation.PB

without_info_trees
open scoped RNatCell.Notation.CBase

without_info_trees
open scoped RNatCell.Notation.CL_2

without_info_trees
open scoped RNatCell.Notation.BW

without_info_trees
open scoped RNatCell.Notation.TUP

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "WA" => wireAppendEquiv (ExtC) (YB) (Sum.elim (fun a => ((Rng) a).base)
  ReadWords.ProjLetter.base)

without_info_trees
open scoped RNatCell.Notation.JC

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- The reading at the cell of a map of words over the alphabet is the reading of its realization. -/
theorem cellLastRead_eq_cellRead {U W : Detectors.Alpha.AWords (LObj)} (g : U ⟶ W) :
    (CL) g = (CR) ((Alph).realize g.hom) :=
  rfl

/-- **The letters `W` and `Wᵛ` of the cell have unitary isometries into their base words**: `W` is its own base word,
and `Wᵛ` enters through the unitary comparison of the genuine dual of the wire with `F(Wᵛ)` (Lemma 13.19). -/
theorem cell_letter_coiso (b : Bool) : (JC) ((ExtC).letter b) := by
  cases b
  · have hW : (ExtC).letter false = Word.letter (Sum.inl ReadWords.ShoreLetter.W) := rfl
    rw [hW]
    exact extCoiso_letter_inl _ _ (adjoint_id_comp_id _)
  · have hW : (ExtC).letter true = Word.letter (Sum.inl ReadWords.ShoreLetter.Wd) := rfl
    have hι : BimCat.adj (sideDualW M.leftSide O hV hp pL1 pLv) ≫ sideDualW M.leftSide O hV hp pL1 pLv = 𝟙 _ :=
      dualCarrierHom_coiso _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hW]
    exact extCoiso_letter_inl _ _ (adjoint_comp_id_comp_comp_id _ hι)

/-- **The words in the letters `W` and `Wᵛ` of the cell have unitary isometries into their base words.** -/
theorem cell_wordObj_coiso (T : List Bool) : (JC) ((ExtC).wordObj T) :=
  extCoiso_wordObj _ (ExtC)
    (cell_letter_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) T

/-- **The identity of a word with a unitary isometry into its base word reads at the cell as `1`**, for a unitary
corner. -/
theorem cellRead_id_of_coiso (h_vv : V * Vᴴ = 1) {u : EW} (h : (JC) u) : (CR) (𝟙 u) = 1 := by
  unfold cellRead
  rw [extHom_id_of_coiso _ h]
  exact Fine.pairRead_id (fun s => (O.full s).le) (cell_lastTwo_ne M O l₀ hl₀ r₀ hr₀) h_vv _

/-- **The passage of the frame of the last two slots past a base word is unitary.** -/
theorem cellWordPass_unitary (w : Word (ShoreCharged ⊕ Bool)) :
    (S.outer.framePassage (wordCar (PB) w) (Fine.lastTwo O.sort))ᴴ *
      S.outer.framePassage (wordCar (PB) w) (Fine.lastTwo O.sort) = 1 :=
  (CodeFamily.cablePass_unitary _ fun i => (wordCar (PB) w).magic (Fine.lastTwo O.sort i)).2

/-- The inverse left unitor of a word with a unitary isometry reads as the adjoint of the left unitor matrix. -/
theorem cellRead_leftUnitor_inv_wire (h_vv : V * Vᴴ = 1) {u : EW} (hu : (JC) u) :
    (CR) (λ_ u).inv = ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ
      CodeFamily.Carrier.leftUnitorMat (Fine.wordTy (YB) ((BW) u)))ᴴ := by
  have h := cellRead_leftUnitor_inv_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw h_vv ((EActC).id_mem (𝟙_ (EW) ⊗ u))
  rw [Category.comp_id, cellRead_id_of_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv (u := 𝟙_ (EW) ⊗ u) ((extCoiso_empty _).tensor _ hu), Matrix.one_mul] at h
  exact h

/-- The inverse associator of words with unitary isometries reads as the reassociation of the coordinates. -/
theorem cellRead_associator_inv_wire (h_vv : V * Vᴴ = 1) {u v x : EW} (hu : (JC) u) (hv : (JC) v) (hx : (JC) x) :
    (CR) (α_ u v x).inv = ((1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat (Fine.wordTy (YB) ((BW) u))
      (Fine.wordTy (YB) ((BW) v)) (Fine.wordTy (YB) ((BW) x)))ᴴ)ᴴ := by
  have h := cellRead_associator_inv_comp' M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw h_vv ((EActC).id_mem ((u ⊗ v) ⊗ x))
  rw [Category.comp_id, cellRead_id_of_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw h_vv (u := (u ⊗ v) ⊗ x) ((hu.tensor _ hv).tensor _ hx), Matrix.one_mul] at h
  exact h

/-- **The left whiskering by a word with a unitary isometry reads as the left tensor rule** through the passage of
the frame of the last two slots past its base word Lemma 13.25. -/
theorem cellRead_whiskerLeft_wire (h_vv : V * Vᴴ = 1) {X u v : EW} (hX : (JC) X) {φ : u ⟶ v}
    (hφ : φ ∈ (EActC).actual) :
    (CR) (X ◁ φ) = ltensorMat (S.outer.framePassage (wordCar (PB) ((BW) X)) (Fine.lastTwo O.sort)) ((CR) φ) := by
  rw [← MonoidalCategory.id_tensorHom, cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots l₀ hl₀ r₀ hr₀ hw h_vv ((EActC).id_mem X) hφ, cellRead_id_of_coiso M xfer O hV hp pDL pAR pL1 pLv pAL
    pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv hX, Fine.rtensorMat_one, Matrix.mul_one]

/-- The comparison `[] T' ≅ [] ⊗ T'` (the inverse left unitor) reads as the matrix of `y ↦ ((), y)`. -/
theorem cellRead_appendIso_hom_nil (h_vv : V * Vᴴ = 1) (T' : List Bool) :
    (CR) ((ExtC).appendIso [] T').hom = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) [] T') := by
  exact (cellRead_leftUnitor_inv_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw h_vv (cell_wordObj_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw T')).trans conjTranspose_one_kronecker_leftUnitorMat

/-- The comparison `(b T) T' ≅ (b T) ⊗ T'`, the inverse associator after the left whiskering of the comparison
`T T' ≅ T ⊗ T'` by the letter `b`, reads as the matrix of the bijection, given the reading for `T`. -/
theorem cellRead_appendIso_hom_cons (h_vv : V * Vᴴ = 1) (b : Bool) (T T' : List Bool)
    (ih : (CR) ((ExtC).appendIso T T').hom = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T')) :
    (CR) ((ExtC).appendIso (b :: T) T').hom = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) (b :: T) T') := by
  have hC := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv ((EActC).whiskerLeft_mem ((ExtC).letter b) ((ExtC).appendIso_hom_actual T T'))
    (ChainData.associator_inv_actual (act := EActC) ((ExtC).letter b) ((ExtC).wordObj T) ((ExtC).wordObj T'))
  have hA := cellRead_associator_inv_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw h_vv (cell_letter_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw b) (cell_wordObj_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw T) (cell_wordObj_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw T')
  have hW := cellRead_whiskerLeft_wire M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw h_vv (cell_letter_coiso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw b) ((ExtC).appendIso_hom_actual T T')
  exact hC.trans ((congrArg₂ (· * ·) hA (hW.trans (congrArg (ltensorMat _) ih))).trans
    (assoc_ltensorMat_ofEquiv _ (cellWordPass_unitary M xfer O _) ((WA) T T')))

/-- **The comparison `T T' ≅ T ⊗ T'` of the words in the wire reads at the cell as the matrix of the bijection of the
coordinates of the base words** (Lemma 13.19: successive tensorators agree), for a unitary corner. -/
theorem cellRead_appendIso_hom (h_vv : V * Vᴴ = 1) : ∀ T T' : List Bool,
    (CR) ((ExtC).appendIso T T').hom = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T')
  | [], T' => cellRead_appendIso_hom_nil M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw h_vv T'
  | b :: T, T' => cellRead_appendIso_hom_cons M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw h_vv b T T' (cellRead_appendIso_hom h_vv T T')

/-- **The inverse comparison `T ⊗ T' ≅ T T'` reads at the cell as the matrix of the inverse bijection**, for a unitary
corner. -/
theorem cellRead_appendIso_inv (h_vv : V * Vᴴ = 1) (T T' : List Bool) :
    (CR) ((ExtC).appendIso T T').inv = (1 : Matrix (TUP) (TUP) ℂ) ⊗ₖ ofEquiv ((WA) T T').symm :=
  (congrArg (fun φ => (CR) φ) ((ExtC).appendIso_adjoint T T').symm).trans
    ((cellRead_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv
      ((ExtC).appendIso_hom_actual T T')).trans
      ((congrArg Matrix.conjTranspose (cellRead_appendIso_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots l₀ hl₀ r₀ hr₀ hw h_vv T T')).trans (conjTranspose_one_kronecker_ofEquiv _)))

/-- **The tensor rule of the reading at the cell** (Lemmas 15.17 and 13.25): for actual maps
`g : U → W`, `h : U' → W'` of
words over the alphabet of the two vacuum lifts and a unitary corner, the reading of `g ⊗ h` on the pairs of
coordinates of the base words of the factors (`wireAppendEquiv` of their realization words) is the left tensor rule of
the reading of `h` through the passage of the frame of the last two slots past the base word of `W`, after the right
tensor rule of the reading of `g`. -/
theorem cellLastRead_tensorHom (h_vv : V * Vᴴ = 1) {U U' W W' : Detectors.Alpha.AWords (LObj)} {g : U ⟶ W}
    {h : U' ⟶ W'}
    (hg : g.hom ∈ (cellEAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual)
    (hh : h.hom ∈ (cellEAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw).actual) :
    ((CL) (g ⊗ₘ h)).submatrix (Prod.map id ((WA) ((Alph).rword W) ((Alph).rword W')).symm)
        (Prod.map id ((WA) ((Alph).rword U) ((Alph).rword U')).symm) =
      ltensorMat (S.outer.framePassage (wordCar (PB) ((CBase) W)) (Fine.lastTwo O.sort)) ((CL) h) *
        rtensorMat ((CL) g) (Fine.wordTy (YB) ((CBase) U')) := by
  have rg := Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hg
  have rh := Detectors.Alpha.DetectorFamily.realize_actual (A := Alph) hh
  have e1 : (CR) ((Alph).realize (g ⊗ₘ h).hom) =
      (CR) (((ExtC).appendIso ((Alph).rword U) ((Alph).rword U')).hom ≫
        ((Alph).realize g.hom ⊗ₘ (Alph).realize h.hom) ≫
          ((ExtC).appendIso ((Alph).rword W) ((Alph).rword W')).inv) :=
    congrArg (fun φ : (ExtC).wordObj ((Alph).rword (U ⊗ U')) ⟶ (ExtC).wordObj ((Alph).rword (W ⊗ W')) => (CR) φ)
      (Detectors.Alpha.Realized.realize_tensor (Alph) g.hom h.hom)
  have hgh := actual_tensorHom_mem (EActC) rg rh
  have hC1 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv ((ExtC).appendIso_hom_actual ((Alph).rword U) ((Alph).rword U'))
    ((EActC).comp_mem hgh ((ExtC).appendIso_inv_actual ((Alph).rword W) ((Alph).rword W')))
  have hC2 := cellRead_comp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    h_vv hgh ((ExtC).appendIso_inv_actual ((Alph).rword W) ((Alph).rword W'))
  have hT := cellRead_tensorHom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv rg rh
  have hH := cellRead_appendIso_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv ((Alph).rword U) ((Alph).rword U')
  have hI := cellRead_appendIso_inv M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw h_vv ((Alph).rword W) ((Alph).rword W')
  have H := e1.trans (hC1.trans (congrArg₂ (· * ·) (hC2.trans (congrArg₂ (· * ·) hI hT)) hH))
  exact (congrArg (fun N => N.submatrix (Prod.map id ((WA) ((Alph).rword W) ((Alph).rword W')).symm)
    (Prod.map id ((WA) ((Alph).rword U) ((Alph).rword U')).symm)) H).trans
    (one_kronecker_ofEquiv_conj_submatrix _ _ _)

end Cell

/-! ### The tensor rule at the cell of a support pair -/

namespace RNatCell


without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PBY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.CRY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.AlphY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The coordinates of the base word of a tensor product of words over the alphabet of the cell**: the pairs of
coordinates of the base words of the two factors Lemma 13.19, through the realization words. -/
def cellAppendEquiv (U U' : Detectors.Alpha.AWords (LObjY)) :
    Fine.wordTy (YB) ((CBaseY) (U ⊗ U')) ≃ Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U') :=
  wireAppendEquiv (ExtCY) (YB) (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)
    ((AlphY).rword U) ((AlphY).rword U')

/-- **The tensor rule of the reading at the cell on the tuples of the last two slots** (Lemmas 15.17 and 13.25). -/
theorem cellLastReadY_tensorHom {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    ((CRY) (g ⊗ₘ h)).submatrix (Prod.map id (cellAppendEquiv Y W W').symm)
        (Prod.map id (cellAppendEquiv Y U U').symm) =
      ltensorMat (S.outer.framePassage (wordCar (PBY) ((CBaseY) W)) (Fine.lastTwo Y.O.sort)) ((CRY) h) *
        rtensorMat ((CRY) g) (Fine.wordTy (YB) ((CBaseY) U')) :=
  cellLastRead_tensorHom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hg hh

/-- **The tensor rule of the reading at every point pair** (Lemmas 15.17 and 13.25): on the pairs of
outer points with the
pairs of coordinates of the base words of the factors, the reading of `g ⊗ h` is the left tensor rule of the reading
of `h` through the passage of the one-slot algebra past the base word of `W`, after the right tensor rule of the
reading of `g`. -/
theorem pairReadAll_tensorHom {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {h : U' ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hh : h.hom ∈ (EActY).actual) :
    (pairReadAll Y (g ⊗ₘ h)).submatrix (Prod.map id (cellAppendEquiv Y W W').symm)
        (Prod.map id (cellAppendEquiv Y U U').symm) =
      ltensorMat (cellPairPassMat Y W) (pairReadAll Y h) *
        rtensorMat (pairReadAll Y g) (Fine.wordTy (YB) ((CBaseY) U')) := by
  have hL := ltensorMat_reindex (cellPairEquiv Y)
    (S.outer.framePassage (wordCar (PBY) ((CBaseY) W)) (Fine.lastTwo Y.O.sort)) ((CRY) h)
  have hR := rtensorMat_reindex (Z := Fine.wordTy (YB) ((CBaseY) U')) (cellPairEquiv Y) ((CRY) g)
  have hM := Matrix.submatrix_mul_equiv
    (ltensorMat (S.outer.framePassage (wordCar (PBY) ((CBaseY) W)) (Fine.lastTwo Y.O.sort)) ((CRY) h))
    (rtensorMat ((CRY) g) (Fine.wordTy (YB) ((CBaseY) U')))
    ((cellPairEquiv Y).prodCongr (Equiv.refl _)) ((cellPairEquiv Y).prodCongr (Equiv.refl _))
    ((cellPairEquiv Y).prodCongr (Equiv.refl _))
  exact (congrArg (fun N => N.submatrix ((cellPairEquiv Y).prodCongr (Equiv.refl _))
    ((cellPairEquiv Y).prodCongr (Equiv.refl _))) (cellLastReadY_tensorHom Y hg hh)).trans
    (hM.symm.trans (congrArg₂ (· * ·) hL.symm hR.symm))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
