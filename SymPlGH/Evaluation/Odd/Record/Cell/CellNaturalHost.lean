module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeWireRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKPairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalOpenedCut
public import SymPlGH.Evaluation.Odd.Record.PassiveCutIntertwines
public import SymPlGH.Evaluation.Odd.Record.TransportDecompress
public import SymPlGH.Evaluation.Odd.Record.Cut.CutSecondPassage
public import SymPlGH.Evaluation.Odd.Record.OldPairPassage
public import SymPlGH.Evaluation.Odd.Record.Wire.WirePassList
public import SymPlGH.Evaluation.Odd.Codes.PassReindex
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport at the cell from the crossing squares at two slot pairs (Lemma 15.16)

Lemma 15.17 (the crossing of an opened word past a passive word, read at two independent slot
pairs), Lemmas 13.19 and 15.16.

For the new codes realized in opened words (`openedNewCodes Dt L`) with realizations `Xr t` at the pair of slots of
the cell, an actual map `g` over the alphabet of the cell has a realized transport natural for the passages of the
extra words (`CellNatural`) as soon as, for every new code, its realization `realizeWire g` commutes with the cut
crossing of the code at two independent slot pairs (`cellNatural_of_cutSquare`). The decompressed transport is the
frame matrix cut by the range of the resolution; the range commutes with the passage through the old word; the frame
matrix is opened by the slots before the last two, and at the last two slots it is the reading of `g` at the pair,
which intertwines the cut opened cables of the passive words of the realization lists (`passive_intertwines_cut`).
-/

@[expose] public section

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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### Passages read on new coordinates and cut at the input -/

section Generic

without_info_trees
variable {U X Y X' Y' Z Z' : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y]
  [DecidableEq Y] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']

/-- A passage read on new coordinates and then cut at the input is the cut passage read on the new coordinates. -/
theorem reindexCarrierPassage_mul_cut (e : Y' ≃ Y) (B : Matrix (Y × U) (U × Y) ℂ) (Ec : Matrix U U ℂ) :
    reindexCarrierPassage e B * (Ec ⊗ₖ (1 : Matrix Y' Y' ℂ)) =
      reindexCarrierPassage e (B * (Ec ⊗ₖ (1 : Matrix Y Y ℂ))) := by
  have h : (Ec ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix ((Equiv.refl U).prodCongr e) ((Equiv.refl U).prodCongr e) =
      Ec ⊗ₖ (1 : Matrix Y' Y' ℂ) := by
    ext ⟨u, y⟩ ⟨u', y'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]
  unfold reindexCarrierPassage
  rw [← h, Matrix.submatrix_mul_equiv]

/-- Two successive reindexings of a passage are the reindexing by the composite. -/
theorem reindexCarrierPassage_reindexCarrierPassage (e₁ : Z' ≃ Y') (e₂ : Y' ≃ Y) (B : Matrix (Y × U) (U × Y) ℂ) :
    reindexCarrierPassage e₁ (reindexCarrierPassage e₂ B) = reindexCarrierPassage (e₁.trans e₂) B :=
  rfl

/-- **An intertwining of two successive passages, read on new coordinates of the carriers**, in blocks. -/
theorem successive_block_comm_reindex (A : Matrix (X × U) (U × X) ℂ) (BY : Matrix (Y × U) (U × Y) ℂ)
    (BZ : Matrix (Z × U) (U × Z) ℂ) (M : Matrix (X × Z) (X × Y) ℂ)
    (h : successiveCarrierPassage A BZ * ((1 : Matrix U U ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage A BY)
    (e : X' ≃ X) (eY : Y' ≃ Y) (eZ : Z' ≃ Z) (a c : U) :
    passageBlock (successiveCarrierPassage (reindexCarrierPassage e A) (reindexCarrierPassage eZ BZ)) a c *
        M.submatrix (e.prodCongr eZ) (e.prodCongr eY) =
      M.submatrix (e.prodCongr eZ) (e.prodCongr eY) *
        passageBlock (successiveCarrierPassage (reindexCarrierPassage e A) (reindexCarrierPassage eY BY)) a c := by
  rw [successiveCarrierPassage_reindexCarriers, successiveCarrierPassage_reindexCarriers]
  exact block_comm_reindex (e.prodCongr eY) (e.prodCongr eZ)
    ((matrixCarrierNaturality_iff_block _ _ M).mp h) a c

/-- **The cut at the input moves through a successive passage whose first passage keeps the range**, for a map
commuting with the blocks of the passages cut at the input of the second passage. -/
theorem successive_natural_cut_of_blocks (l : Matrix (X × U) (U × X) ℂ) (rY : Matrix (Y × U) (U × Y) ℂ)
    (rZ : Matrix (Z × U) (U × Z) ℂ) (Ec : Matrix U U ℂ) (hl : MatrixPassNatural l l Ec)
    (f : Matrix (X × Z) (X × Y) ℂ)
    (hb : ∀ a c, passageBlock (successiveCarrierPassage l (rZ * (Ec ⊗ₖ (1 : Matrix Z Z ℂ)))) a c * f =
      f * passageBlock (successiveCarrierPassage l (rY * (Ec ⊗ₖ (1 : Matrix Y Y ℂ)))) a c) :
    successiveCarrierPassage l rZ * ((1 : Matrix U U ℂ) ⊗ₖ f) * (Ec ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (f ⊗ₖ (1 : Matrix U U ℂ)) * successiveCarrierPassage l rY * (Ec ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) := by
  have hc : ((1 : Matrix U U ℂ) ⊗ₖ f) * (Ec ⊗ₖ (1 : Matrix (X × Y) (X × Y) ℂ)) =
      (Ec ⊗ₖ (1 : Matrix (X × Z) (X × Z) ℂ)) * ((1 : Matrix U U ℂ) ⊗ₖ f) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, successiveCarrierPassage_cut_second l rZ Ec hl,
    (matrixCarrierNaturality_iff_block _ _ f).mpr hb, Matrix.mul_assoc,
    successiveCarrierPassage_cut_second l rY Ec hl]

/-- A matrix commuting with two factors, the second up to a change of the matrix, commutes with their product. -/
theorem mul_comm_of_factors {m n o : Type} [Fintype m] [Fintype n] [Fintype o] {Xm : Matrix m m ℂ}
    {Xo : Matrix o o ℂ} {A : Matrix m n ℂ} {B : Matrix n o ℂ} (Xn : Matrix n n ℂ) (hA : Xm * A = A * Xn)
    (hB : Xn * B = B * Xo) : Xm * (A * B) = A * B * Xo := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, Matrix.mul_assoc]

/-- The passage of an object through a word of charged letters depends only on its passages through the letters of
the word. -/
theorem listCable_congr_mem {q period : ℕ} {K : Type} [Fintype K] [DecidableEq K]
    {f f' : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ} :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ a ∈ w, f a = f' a) → listCable f w = listCable f' w
  | [], _ => rfl
  | a :: w, h => by
    show successiveCarrierPassage (f a) (listCable f w) = successiveCarrierPassage (f' a) (listCable f' w)
    rw [h a List.mem_cons_self, listCable_congr_mem w fun b hb => h b (List.mem_cons_of_mem a hb)]

end Generic

/-! ### Passive words of lists -/

section ListPassive

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The word of a list as a passive word**: the tree of the list, with the coordinates and the carrier of the word
of its letters of charge `±1`. -/
def listPassive (l : List Bool) : PassiveWord S where
  tree := WireTree.ofList l
  W := WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)
  ξ := treeWordEquiv (q := q) l rfl
  carrier := oldWordCarrier S (wireKept period l)
  wireTreePass_eq := wireTreePass_word S l rfl

without_info_trees
variable {S}

/-- The cable of the opened word of a code through the word of the letters of charge `±1` of a list is natural for
the outer codes. -/
theorem listCable_hom_wire (Os : OpenedCode S) (l : List Bool) :
    CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor (oldWordCarrier S (wireKept period l)))
      ((oldWordCarrier S (wireKept period l)).tensor (oldCarrier S Os.word))
      (listCable Os.letterPassA (wireKept period l)) :=
  listCable_hom (oldCarrier S Os.word) Os.letterPassA (wireKept period l)
    (fun a ha => by rw [Os.letterPassA_kept a (wireKept_kept l a ha)]; exact Os.oldPass a _)

/-- **The cut opened cables of the passive words of two lists intertwine a map commuting with the cut crossing at two
slot pairs**, in blocks. -/
theorem listPassive_intertwines {R : OnePairRead S} (Kp : KPairRead R) {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (l l' : List Bool) {h : R.wire l ⟶ R.wire l'} (hh : R.act h)
    (hold : CodeFamily.Carrier.Hom (oldCarrier S (wireKept period l)) (oldCarrier S (wireKept period l'))
      ((R.read h).submatrix (Prod.map id (wireWordCoords R l' rfl).symm) (Prod.map id (wireWordCoords R l rfl).symm)))
    (sq : Kp.beside (R.wire Xs.l) h ≫ Kp.place (Xs.cutCab (WireTree.ofList l')) =
      Kp.place (Xs.cutCab (WireTree.ofList l)) ≫ Kp.beside' (R.wire Xs.l) h)
    (Rh : Matrix (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l'))
      (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ)
    (hRh : (R.read h).submatrix (Prod.map id (wireWordCoords R l' rfl).symm)
      (Prod.map id (wireWordCoords R l rfl).symm) = Rh) :
    successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (listCable Os.letterPassA (wireKept period l') *
          ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
            (wireKept period l')) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l')) ℂ))) *
        ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ Rh) =
      (Rh ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) *
        successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
          (listCable Os.letterPassA (wireKept period l) *
            ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q)
              (wireKept period l)) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)) ℂ))) := by
  subst hRh
  exact ReadModel.Intertwines.eq (passive_intertwines_cut Kp Xs (listPassive S l) (listPassive S l') hh
    (listCable Os.letterPassA (wireKept period l)) (listCable Os.letterPassA (wireKept period l'))
    (listCable_hom_wire Os l) (listCable_hom_wire Os l')
    (treeCable_word Os.letterPassA _ (fun _ => rfl) l rfl) (treeCable_word Os.letterPassA _ (fun _ => rfl) l' rfl)
    (pairPassage_natural hold) sq)

end ListPassive

/-! ### Frame matrices on the coordinates of the old word -/

section OldWord

open CopyFrame FrameChain

without_info_trees
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) {Ω : Type} [Fintype Ω]
  [DecidableEq Ω] (P : F.Carrier Ω) {Y Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']

/-- A product of frame matrices read on the coordinates of the old word. -/
theorem oldWordMat_mul {N : ℕ} (s : Fin N → σ) (A : Matrix (F.Tup s × Z) (F.Tup s × Z') ℂ)
    (B : Matrix (F.Tup s × Z') (F.Tup s × Y) ℂ) :
    oldWordMat F G M s (A * B) = oldWordMat F G M s A * oldWordMat F G M s B :=
  (Matrix.submatrix_mul_equiv A B _ ((tupWord F G M s).prodCongr (Equiv.refl Z')) _).symm

/-- **The range of the resolution beside a word commutes with the blocks of the passage of a base through the old
word and then a carrier.** -/
theorem oldWordMat_range_block {n : ℕ} {s : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution s k)
    (CZ : Matrix (Z × Ω) (Ω × Z) ℂ) (a c : Ω) :
    passageBlock (successiveCarrierPassage (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) CZ) a c *
        oldWordMat F G M s ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      oldWordMat F G M s ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        passageBlock (successiveCarrierPassage (FrobCodeFamily.wordPassOf (oldPassOf F G M P) (oldWord τ s)) CZ)
          a c := by
  have e : oldWordMat F G M s ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) =
      (R.ι * R.ιᴴ).submatrix (tupWord F G M s) (tupWord F G M s) ⊗ₖ (1 : Matrix Z Z ℂ) := by
    ext ⟨x, z⟩ ⟨x', z'⟩
    simp [Matrix.kroneckerMap_apply]
  rw [e]
  exact successiveCarrierPassage_hostChart_slide _ _ _ _ _ (1 : Matrix Z Z ℂ) (oldWordPass_block_range F G M P R)
    (fun _ _ => by rw [Matrix.mul_one, Matrix.one_mul]) a c

end OldWord

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc_3

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.CRLY

without_info_trees
open scoped Notation.NG

without_info_trees
open scoped Notation.NM

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

/-- **The coordinates of the record word of a list of the letters of the cell, carried to the word of their charged
letters, are the coordinates of its base word.** -/
theorem wireCoordEquiv_cellWireList : ∀ (l : List Bool) (x : WordIdx (Rn).letterDim (l.map (cw))),
    wireCoordEquiv Y l (X.cellWireListEquiv R' E l x) = wireEquiv Y (openedNewCodes Dt L) R' X E l x
  | [], _ => rfl
  | false :: l, (y, x) => by
    refine (wireCoordEquiv_cons_false Y l _ _).trans ?_
    rw [wireEquiv, Equiv.trans_apply, Equiv.cast_apply]
    refine Eq.trans ?_ (wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.V)) (YB)
      (wireBase_eq Y l).symm _ _ _).symm
    exact Prod.ext rfl (wireCoordEquiv_cellWireList l x)
  | true :: l, (y, x) => by
    refine (wireCoordEquiv_cons_true Y l _ _).trans ?_
    rw [wireEquiv, Equiv.trans_apply, Equiv.cast_apply]
    refine Eq.trans ?_ (wordTy_cast_tensor (A := Word.letter (Sum.inl ShoreCharged.Vd)) (YB)
      (wireBase_eq Y l).symm _ _ _).symm
    exact Prod.ext rfl (wireCoordEquiv_cellWireList l x)

/-- **The half-passages of the opened word of a new code through the carrier of an extra word** are the cable of the
opened word through the letters of charge `±1` of the list, on the coordinates of its base word. -/
theorem openedWireQ_inr (l : List Bool) (t : τ) :
    openedWireQ Y Dt L R' X E l (Sum.inr t) =
      reindexCarrierPassage (wireCoordEquiv Y l).symm (listCable (Dt t).letterPassA (wireKept period l)) := by
  have hc : listCable (openedPassA Dt t) (wireKept period l) = listCable (Dt t).letterPassA (wireKept period l) :=
    listCable_congr_mem (wireKept period l) fun a ha => by
      simp [openedPassA, OpenedCode.letterPassA, wireKept_kept l a ha]
  have he : (wireEquiv Y (openedNewCodes Dt L) R' X E l).symm.trans (X.cellWireListEquiv R' E l) =
      (wireCoordEquiv Y l).symm := by
    ext y
    apply (wireCoordEquiv Y l).injective
    rw [Equiv.trans_apply, wireCoordEquiv_cellWireList, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  show reindexCarrierPassage (wireEquiv Y (openedNewCodes Dt L) R' X E l).symm
    (X.adjoinWireWordPassOf R' E false (openedPassA Dt t) (l.map (cw))) = _
  rw [X.adjoinWireWordPassOf_cellWire R' E (openedPassA Dt t) l, reindexCarrierPassage_reindexCarrierPassage, he, hc]

/-- The successive inverse passages of the old codes through the opened word of a new code are the inverse passages
of the old codes through its old carrier. -/
theorem openedOldQ_inr (t : τ) :
    openedOldQ Y Dt L (Sum.inr t) = FrobCodeFamily.wordPassOf
      (FrameChain.oldPassOf S.outer (NG) (NM) (oldCarrier S (Dt t).word)) (CopyFrame.oldWord _ Y.O.sort) := by
  show FrobCodeFamily.wordPassOf _ _ = _
  congr 1
  funext y
  cases y <;> rfl

/-- The successive inverse passages of the old codes through the opened word of a new code keep its range. -/
theorem openedOldQ_keepsRange (t : τ) :
    MatrixPassNatural (openedOldQ Y Dt L (Sum.inr t)) (openedOldQ Y Dt L (Sum.inr t))
      (openedEmb Dt L (Sum.inr t) * (openedEmb Dt L (Sum.inr t))ᴴ) :=
  (newCode_oldWord_pass (openedNewCodes Dt L) t (Dt t).emb (Dt t).embIso _
    (openedNew_oldLetter_pass Dt L t) (openedNew_oldCable_keepsRange Dt t) Y.O.sort).2

without_info_trees
variable (Xr : ∀ t, RealizedCode (RY) (Dt t))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
