module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyBase
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyTransport
public import SymPlGH.Evaluation.Odd.Fine.SlotConjTransport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The maps of the words of a cell carried to a position pair (Lemmas 15.17 and 13.25)

Lemma 15.17 (F_R(X_) is the direct sum over the position pairs c of the transported X^c),
Lemma 13.25 (the tensor rule), Lemma 13.27 (the slot exchange `α_g` is a unitary automorphism and the
cables intertwine it).

A map `h` between the words of a cell carried to the position pair `c` (words over the alphabet of all the shores)
carries a map `g` of words of the cell when the transport of `h`, read on the coordinates of the base words at the
cell (`copyBaseEquiv`), is the transport of `g` conjugated by the slot exchange `α_c` of the reference taking the
cell pair to `c`:

* `cellExch c`: the slot permutation exchanging the slot of the cell with the slot of `c`, sort by sort; it is the
  identity at the pair of the cell (`cellExch_pair₀`, `alpha_cellExch_pair₀`);
* `CarriedAt c g h`: the carried relation; at the pair of the cell it is the equality of the transports
  (`carriedAt_pair₀_iff`);
* `CarriedAt.comp`: **carried maps compose**;
* `copyBaseEquiv_append`: the coordinates of the base word of a product of carried words are the pairs of the
  coordinates of the factors at the cell;
* `carriedAt_tensor_cons`, `carriedAt_tensor_pairs`: **the transport of a product of a carried map with a map of words
  of all the shores, and of two maps carried to two position pairs**, on the coordinates of the factors: the right
  tensor rule of the `α_c`-conjugate of the first after the left tensor rule of the second Lemma 13.25.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

/-! ### Reindexing the tensor rules on the coordinates of the words -/

section Reindex

variable {X Z Z' Y₂ Y₂' Y₃ Y₃' : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype Z']
  [DecidableEq Z'] [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₂'] [DecidableEq Y₂'] [Fintype Y₃] [DecidableEq Y₃]
  [Fintype Y₃'] [DecidableEq Y₃']

/-- Two matrices agreeing after a bijection of the rows and of the columns are equal. -/
theorem eq_of_submatrix_equiv {m n m' n' : Type} {M N : Matrix m n ℂ} (e : m' ≃ m) (f : n' ≃ n)
    (h : M.submatrix e f = N.submatrix e f) : M = N := by
  have h' := congrArg (fun A => A.submatrix e.symm f.symm) h
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h'

/-- **The right tensor rule under bijections of the coordinates of the words.** -/
theorem rtensorMat_reindex_words (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (f : Z ≃ Z') (g : Matrix (X × Y₂') (X × Y₃') ℂ) :
    (rtensorMat g Z').submatrix ((Equiv.refl X).prodCongr (e₂.prodCongr f))
        ((Equiv.refl X).prodCongr (e₃.prodCongr f)) =
      rtensorMat (g.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃)) Z := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp [rtensorMat, Matrix.one_apply]

/-- The passage matrix of a reindexed passage. -/
theorem passInMat_reindex_words (f : Z' ≃ Z) (e : Y₂ ≃ Y₂') (c : Matrix (Z × X) (X × Z) ℂ) :
    (passInMat (c.submatrix (f.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr f)) Y₂').submatrix
        (f.symm.prodCongr ((Equiv.refl X).prodCongr e)) ((Equiv.refl X).prodCongr (f.symm.prodCongr e)) =
      passInMat c Y₂ := by
  ext ⟨z, x, y⟩ ⟨x', z', y'⟩
  simp [passInMat, Matrix.one_apply]

/-- An identity tensored with a reindexed matrix. -/
theorem one_kronecker_reindex_words (f : Z' ≃ Z) (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (g : Matrix (X × Y₂') (X × Y₃') ℂ) :
    ((1 : Matrix Z' Z' ℂ) ⊗ₖ g).submatrix (f.symm.prodCongr ((Equiv.refl X).prodCongr e₂))
        (f.symm.prodCongr ((Equiv.refl X).prodCongr e₃)) =
      (1 : Matrix Z Z ℂ) ⊗ₖ g.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃) := by
  ext ⟨z, x, y⟩ ⟨z', x', y'⟩
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- **The left tensor rule under bijections of the coordinates of the words**: a bijection `f` of the coordinates of
the word moved past, read through the passage, and bijections of the coordinates of the moved matrix. -/
theorem ltensorMat_reindex_words (f : Z' ≃ Z) (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (c : Matrix (Z × X) (X × Z) ℂ)
    (g : Matrix (X × Y₂') (X × Y₃') ℂ) :
    (ltensorMat (c.submatrix (f.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr f)) g).submatrix
        ((Equiv.refl X).prodCongr (f.symm.prodCongr e₂)) ((Equiv.refl X).prodCongr (f.symm.prodCongr e₃)) =
      ltensorMat c (g.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃)) := by
  unfold ltensorMat
  rw [← passInMat_reindex_words f e₂ c, ← passInMat_reindex_words f e₃ c, ← one_kronecker_reindex_words f e₂ e₃,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- The opening of a matrix on the reference under a bijection of the coordinates of the word. -/
theorem kron_one_submatrix_words (α : Matrix X X ℂ) (e : Y₂ ≃ Y₂') :
    (α ⊗ₖ (1 : Matrix Y₂' Y₂' ℂ)).submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e) =
      α ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp [kroneckerMap_apply, Matrix.one_apply]

/-- **The conjugation by a matrix on the reference commutes with bijections of the coordinates of the words.** -/
theorem kronConj_submatrix_words (α : Matrix X X ℂ) (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃')
    (G : Matrix (X × Y₂') (X × Y₃') ℂ) :
    (kronConj α G).submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃) =
      kronConj α (G.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃)) := by
  unfold kronConj
  rw [← kron_one_submatrix_words α e₂, ← kron_one_submatrix_words α e₃, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv]

/-- The right tensor rule of a matrix whose reindexing is known. -/
theorem rtensorMat_reindex_of {e₂ : Y₂ ≃ Y₂'} {e₃ : Y₃ ≃ Y₃'} (f : Z ≃ Z') {G : Matrix (X × Y₂') (X × Y₃') ℂ}
    {K : Matrix (X × Y₂) (X × Y₃) ℂ}
    (hG : G.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃) = K) :
    (rtensorMat G Z').submatrix ((Equiv.refl X).prodCongr (e₂.prodCongr f))
        ((Equiv.refl X).prodCongr (e₃.prodCongr f)) = rtensorMat K Z :=
  (rtensorMat_reindex_words e₂ e₃ f G).trans (congrArg (rtensorMat · Z) hG)

/-- The left tensor rule of a matrix whose reindexing is known. -/
theorem ltensorMat_reindex_of (f : Z' ≃ Z) {e₂ : Y₂ ≃ Y₂'} {e₃ : Y₃ ≃ Y₃'} (c : Matrix (Z × X) (X × Z) ℂ)
    {G : Matrix (X × Y₂') (X × Y₃') ℂ} {K : Matrix (X × Y₂) (X × Y₃) ℂ}
    (hG : G.submatrix ((Equiv.refl X).prodCongr e₂) ((Equiv.refl X).prodCongr e₃) = K) :
    (ltensorMat (c.submatrix (f.prodCongr (Equiv.refl X)) ((Equiv.refl X).prodCongr f)) G).submatrix
        ((Equiv.refl X).prodCongr (f.symm.prodCongr e₂)) ((Equiv.refl X).prodCongr (f.symm.prodCongr e₃)) =
      ltensorMat c K :=
  (ltensorMat_reindex_words f e₂ e₃ c G).trans (congrArg (ltensorMat c) hG)

/-- A cast of a pair along equalities of the two factors is the pair of the casts. -/
theorem cast_prod_words {A A' B B' : Type} (hA : A = A') (hB : B = B') (h : (A × B) = (A' × B')) (p : A × B) :
    cast h p = (cast hA p.1, cast hB p.2) := by
  subst hA
  subst hB
  rfl

end Reindex

/-! ### The coordinates of the base word of a concatenation, across two wire data with the same base letters -/

section WireCast

universe u v u' v'

variable {C₀ : Type u} [Category.{v} C₀] [MonoidalCategory C₀] [Preadditive C₀] [Linear ℂ C₀]
  [MonoidalPreadditive C₀] [MonoidalLinear ℂ C₀] {Lx L₀ : Type} {read : Lx → C₀}
  {d : MonoidalDagger (ReadWords.Words read)} {act : ActualClass d} (D : ChainData d act)
  {C₁ : Type u'} [Category.{v'} C₁] [MonoidalCategory C₁] [Preadditive C₁] [Linear ℂ C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] {Lx' : Type} {read' : Lx' → C₁}
  {d' : MonoidalDagger (ReadWords.Words read')} {act' : ActualClass d'} (D' : ChainData d' act')
  (Y : L₀ → Type) [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (β : Lx → Word L₀) (β' : Lx' → Word L₀)

/-- **The coordinates of the base word of a concatenation agree across two wire data whose letters have the same
base words**: read through the identifications of the base words, the pairs of coordinates are the same. -/
theorem wireAppendEquiv_cast
    (hl : ∀ b, Fine.wordTy Y (ReadWords.baseWord β (D.letter b)) = Fine.wordTy Y (ReadWords.baseWord β' (D'.letter b)))
    (hw : ∀ T, Fine.wordTy Y (ReadWords.baseWord β (D.wordObj T)) =
      Fine.wordTy Y (ReadWords.baseWord β' (D'.wordObj T))) (T T' : List Bool) :
    ∀ x : Fine.wordTy Y (ReadWords.baseWord β (D.wordObj (T ++ T'))),
      wireAppendEquiv D' Y β' T T' (cast (hw (T ++ T')) x) =
        (cast (hw T) (wireAppendEquiv D Y β T T' x).1, cast (hw T') (wireAppendEquiv D Y β T T' x).2) := by
  induction T with
  | nil => exact fun x => Prod.ext (Subsingleton.elim (α := Unit) _ _) rfl
  | cons b T ih =>
    intro x
    have e₁ : cast (hw (b :: T ++ T')) x = (cast (hl b) x.1, cast (hw (T ++ T')) x.2) :=
      cast_prod_words (hl b) (hw _) _ x
    have e₂ := cast_prod_words (hl b) (hw T) (hw (b :: T)) (x.1, (wireAppendEquiv D Y β T T' x.2).1)
    rw [e₁]
    change ((cast (hl b) x.1, (wireAppendEquiv D' Y β' T T' (cast (hw (T ++ T')) x.2)).1),
        (wireAppendEquiv D' Y β' T T' (cast (hw (T ++ T')) x.2)).2) =
      (cast (hw (b :: T)) (x.1, (wireAppendEquiv D Y β T T' x.2).1), cast (hw T') (wireAppendEquiv D Y β T T' x.2).2)
    rw [ih]
    exact Prod.ext e₂.symm rfl

end WireCast

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY

/-! ### The slot exchange taking the cell pair to a position pair -/

/-- **The slot exchange taking the cell pair to the position pair `c`**: on each sort, the transposition of the slot
of the cell with the slot of `c`. -/
def cellExch (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true)) :
    SlotPerm (S.outer.slotCount Y.O.sort) := fun b =>
  match b with
  | false => Equiv.swap Y.lastSlotL c.1
  | true => Equiv.swap Y.lastSlotR c.2

/-- At the pair of the cell the slot exchange is the identity. -/
theorem cellExch_pair₀ : cellExch Y (cellPair₀ Y) = 1 := by
  funext b
  cases b
  · exact Equiv.swap_self _
  · exact Equiv.swap_self _

/-- At the pair of the cell the slot exchange of the reference is the identity. -/
theorem alpha_cellExch_pair₀ : Y.O.res.α (cellExch Y (cellPair₀ Y)) = 1 := by
  rw [cellExch_pair₀]
  exact Y.O.res.α_one

/-- The slot exchange of the reference is unitary. -/
theorem alpha_cellExch_adj_mul (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) : (Y.O.res.α (cellExch Y c))ᴴ * Y.O.res.α (cellExch Y c) = 1 :=
  Fine.slotAct_adj_mul Y.O.res _

/-! ### The carried relation -/

/-- **A word of the cell carried to the position pair `c`**, as a word over the alphabet of all the shores. -/
abbrev copyWordAt (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U : Detectors.Alpha.AWords (LObjY)) :
    Detectors.Alpha.AWords (FObjY) :=
  cellWordAtPair Y.M Y.O c U

open scoped Notation.UcY

/-- **A map of carried words carries a map of words of the cell to the position pair `c`** (Lemma 15.17): on the
coordinates of the base words at the cell, its transport is the transport of `g` conjugated by the slot exchange
`α_c` of the reference. -/
def CarriedAt (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) × Fin (Y.M.outerFamily.slotCount Y.O.sort true))
    {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W)
    (h : UcY[c, U] ⟶ UcY[c, W]) : Prop :=
  (copyTransport Y h).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c W).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c U).symm) =
    (Y.O.res.α (cellExch Y c) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) W)) (Fine.wordTy (YB) ((CBaseY) W)) ℂ)) *
      (CTY) g * (Y.O.res.α (cellExch Y c) ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ))ᴴ

/-- **At the pair of the cell the carried relation is the equality of the transports.** -/
theorem carriedAt_pair₀_iff {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W)
    (h : UcY[cellPair₀ Y, U] ⟶ UcY[cellPair₀ Y, W]) :
    CarriedAt Y (cellPair₀ Y) g h ↔
      (copyTransport Y h).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) W).symm)
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y (cellPair₀ Y) U).symm) = (CTY) g := by
  unfold CarriedAt
  rw [alpha_cellExch_pair₀, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Carried maps compose.** -/
theorem CarriedAt.comp (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) {U U' W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ U'}
    {g' : U' ⟶ W} {h : UcY[c, U] ⟶ UcY[c, U']} {h' : UcY[c, U'] ⟶ UcY[c, W]}
    (hg : CarriedAt Y c g h) (hg' : CarriedAt Y c g' h') : CarriedAt Y c (g ≫ g') (h ≫ h') :=
  (congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c W).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c U).symm)) (copyTransport_comp Y h h')).trans
    ((Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c U').symm) _).symm.trans
      ((congrArg₂ (· * ·) hg' hg).trans ((kronConj_mul (alpha_cellExch_adj_mul Y c) _ _).symm.trans
        (congrArg (kronConj (Y.O.res.α (cellExch Y c))) (cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          _ _ g g').symm))))

/-- The coordinates of the base word of a product of words with equal realization words. -/
theorem wireAppend_cast {T₁ T₂ T₁' T₂' : List Bool} (e : T₁ = T₂) (e' : T₁' = T₂')
    (x : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (T₁ ++ T₁'))))
    (h : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (T₁ ++ T₁'))) =
      Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj (T₂ ++ T₂'))))
    (h₁ : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T₁)) = Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T₂)))
    (h₂ : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj T₁')) = Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T₂'))) :
    (WAY) T₂ T₂' (cast h x) = (cast h₁ ((FWAY) T₁ T₁' x).1, cast h₂ ((FWAY) T₁ T₁' x).2) := by
  subst e
  subst e'
  exact wireAppendEquiv_cast (FExtY) (ExtCY) (YB) (Sum.elim (fun a => ((FRngY) a).base) ReadWords.ProjLetter.base)
    (Sum.elim (fun a => ((RngY) a).base) ReadWords.ProjLetter.base)
    (fun b => congrArg (Fine.wordTy (YB)) (copy_letter_base Y b))
    (fun T => congrArg (Fine.wordTy (YB)) (copy_wordObj_base Y T)) T₁ T₁' x

/-- **The coordinates of the base word of a carried tensor product**: the identification with the base word at the
cell, followed by the pairs of coordinates of the cell, is the pairs of coordinates of all the shores followed by the
identifications of the two factors. -/
theorem copyBaseEquiv_append (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U U' : Detectors.Alpha.AWords (LObjY))
    (x : Fine.wordTy (YB) (copyBase Y (copyWordAt Y c U ⊗ copyWordAt Y c U'))) :
    cellAppendEquiv Y U U' (copyBaseEquiv Y c (U ⊗ U') x) =
      Prod.map (copyBaseEquiv Y c U) (copyBaseEquiv Y c U') (copyAppendEquiv Y UcY[c, U] UcY[c, U'] x) :=
  wireAppend_cast Y (copy_rword_atPair Y c U) (copy_rword_atPair Y c U') x _ _ _

/-- The coordinates of the base word of a carried tensor product, inverted. -/
theorem copyBaseEquiv_append_symm (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U U' : Detectors.Alpha.AWords (LObjY))
    (p : Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U')) :
    (copyBaseEquiv Y c (U ⊗ U')).symm ((cellAppendEquiv Y U U').symm p) =
      (copyAppendEquiv Y UcY[c, U] UcY[c, U']).symm ((copyBaseEquiv Y c U).symm p.1, (copyBaseEquiv Y c U').symm p.2) :=
  (Equiv.symm_apply_eq _).mpr ((Equiv.symm_apply_eq _).mpr
    ((Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)).symm.trans
      ((congrArg (Prod.map (copyBaseEquiv Y c U) (copyBaseEquiv Y c U'))
        (Equiv.apply_symm_apply (copyAppendEquiv Y UcY[c, U] UcY[c, U']) _)).symm.trans
        (copyBaseEquiv_append Y c U U' _).symm)))

/-- The coordinates of the base word of a carried tensor product, on the coordinates of the reference. -/
theorem copyBaseEquiv_append_coords (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) (U U' : Detectors.Alpha.AWords (LObjY)) :
    ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c (U ⊗ U')).symm) ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr (cellAppendEquiv Y U U').symm) =
      Prod.map id (copyAppendEquiv Y UcY[c, U] UcY[c, U']).symm ∘
        ⇑((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c U').symm)) :=
  funext fun p => Prod.ext rfl (copyBaseEquiv_append_symm Y c U U' p.2)

/-- **The transport of a tensor product of maps carried to two position pairs** (Lemmas 13.25, 13.27, 15.16 and 15.17):
on the coordinates of the base words at the cell, the transport of `h ⊗ h'` is the right tensor rule of the
`α_c`-conjugate of the transport of `g` after the left tensor rule, through the compressed passage of the base word of
`U`, of the `α_c'`-conjugate of the transport of `g'`. -/
theorem carriedAt_tensor_pairs {c c' : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)} {U U' W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {g' : U' ⟶ W'} {h : UcY[c, U] ⟶ UcY[c, W]} {h' : UcY[c', U'] ⟶ UcY[c', W']}
    (hg : CarriedAt Y c g h) (hg' : CarriedAt Y c' g' h') :
    ((copyTransport Y (h ⊗ₘ h')).submatrix (Prod.map id (copyAppendEquiv Y UcY[c, W] UcY[c', W']).symm)
        (Prod.map id (copyAppendEquiv Y UcY[c, U] UcY[c', U']).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr (copyBaseEquiv Y c' W').symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' U').symm)) =
      rtensorMat (kronConj (Y.O.res.α (cellExch Y c)) ((CTY) g)) (Fine.wordTy (YB) ((CBaseY) W')) *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι)
          (kronConj (Y.O.res.α (cellExch Y c')) ((CTY) g')) := by
  have e3 := copyTransport_realize_tensorHom' Y h h'
  have e4 := Matrix.submatrix_mul_equiv (Fine.rtensor (copyBase Y UcY[c', W']) (copyTransport Y h))
    (Fine.ltensor Y.O.res (PcY) (copyBase Y UcY[c, U]) (copyTransport Y h'))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr (copyBaseEquiv Y c' W').symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' W').symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' U').symm))
  have t2 := rtensorMat_reindex_of (copyBaseEquiv Y c' W').symm hg
  have t3 := ltensorMat_reindex_of (copyBaseEquiv Y c U)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι) hg'
  have e7 := (ltensor_eq_ltensorMat Y (copyBase Y UcY[c, U]) (copyTransport Y h')).trans
    (congrArg (fun cp => ltensorMat cp (copyTransport Y h')) (compPass_copyBase Y c U))
  have t4 := (congrArg (fun M => M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' W').symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' U').symm)))
      e7).trans t3
  refine (congrArg (fun M => M.submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr (copyBaseEquiv Y c' W').symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' U').symm))) e3).trans
    (e4.symm.trans ?_)
  have t5 := (congrArg (fun M => M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr (copyBaseEquiv Y c' W').symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr (copyBaseEquiv Y c' W').symm)))
    (Fine.rtensor_eq_rtensorMat (copyBase Y UcY[c', W']) (copyTransport Y h))).trans t2
  exact congrArg₂ (· * ·) t5 t4

/-- **The transport of a carried map tensored with a map of words of all the shores**
(Lemmas 13.25, 13.27, 15.16 and 15.17): on the coordinates of the base word at the cell for the
carried factor and any coordinates `eA`, `eB` for the
second, the transport of `h ⊗ h'` is the right tensor rule of the `α_c`-conjugate of the transport of `g` after the left
tensor rule, through the compressed passage of the base word of `U`, of the transport of `h'`. -/
theorem carriedAt_tensor_cons {c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)} {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : UcY[c, U] ⟶ UcY[c, W]} {A B : Detectors.Alpha.AWords (FObjY)} (h' : A ⟶ B) {TA TB : Type} [Fintype TA]
    [DecidableEq TA] [Fintype TB] [DecidableEq TB] (eA : Fine.wordTy (YB) (copyBase Y A) ≃ TA)
    (eB : Fine.wordTy (YB) (copyBase Y B) ≃ TB) (hg : CarriedAt Y c g h) :
    ((copyTransport Y (h ⊗ₘ h')).submatrix (Prod.map id (copyAppendEquiv Y UcY[c, W] B).symm)
        (Prod.map id (copyAppendEquiv Y UcY[c, U] A).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr eB.symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eA.symm)) =
      rtensorMat (kronConj (Y.O.res.α (cellExch Y c)) ((CTY) g)) TB *
        ltensorMat (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι)
          ((copyTransport Y h').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eB.symm)
            ((Equiv.refl (Fin Y.O.k)).prodCongr eA.symm)) := by
  have e3 := copyTransport_realize_tensorHom' Y h h'
  have e4 := Matrix.submatrix_mul_equiv (Fine.rtensor (copyBase Y B) (copyTransport Y h))
    (Fine.ltensor Y.O.res (PcY) (copyBase Y UcY[c, U]) (copyTransport Y h'))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr eB.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eB.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eA.symm))
  have t2 := rtensorMat_reindex_of eB.symm hg
  have t3 := ltensorMat_reindex_of (copyBaseEquiv Y c U)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) U)) Y.O.sort Y.O.res.ι)
    (e₂ := eB.symm) (e₃ := eA.symm) (G := copyTransport Y h') rfl
  have e7 := (ltensor_eq_ltensorMat Y (copyBase Y UcY[c, U]) (copyTransport Y h')).trans
    (congrArg (fun cp => ltensorMat cp (copyTransport Y h')) (compPass_copyBase Y c U))
  have t4 := (congrArg (fun M => M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eB.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eA.symm)))
      e7).trans t3
  refine (congrArg (fun M => M.submatrix
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr eB.symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eA.symm))) e3).trans
    (e4.symm.trans ?_)
  have t5 := (congrArg (fun M => M.submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c W).symm.prodCongr eB.symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y c U).symm.prodCongr eB.symm)))
    (Fine.rtensor_eq_rtensorMat (copyBase Y B) (copyTransport Y h))).trans t2
  exact congrArg₂ (· * ·) t5 t4

end RNatCell

end SymPlGH.Evaluation.Odd.Record
