module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCutStrand
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinIdent
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2SingleLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftPresent
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRegroup
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The copy of the single-lift cable at the position pairs `c` is the old cable through the copy word beside a word
(Section 15)

Lemma 15.17 (`F_R(X_)` is the direct sum over the position pairs `c` of the transported `X^c`,
each with its passage), Lemma 15.16 (`A` is presented by all the old slots, one old pair for every
factor that is a bundle, and in these coordinates the passage is the `K′`-passage), Lemma 13.19.

* `openWhiskerLeft_reindex`, `liftWordCable_reindex`: the cable `liftWordCable` under bijections of the coordinates;
* `cellPin_regroup`: **the coordinates of the base word of the copy word at `c` beside a carried word as those of the
  cell word of the new points beside the word are a regrouping**, so the compressed passages and the bank members
  correspond (`compPass_of_regroup`, `compPass_cellPin`, `cellPin_bank`);
* `allLetters_cellWordAtPair`, `copyTransport_id_of_wire`: words in `W`, `Wᵛ` carried to a pair are realized by
  unitaries, so their identities transport to `1`;
* `transport_read_of_carried`, `cast_copyBaseEquiv_append_symm`, `cast_copyBaseEquiv_symm`, `cellLiftGV_of_carried`:
  a carried transport read through identifications of the words; the transported passage of the lift through `V` is
  read from the passage of the copy strand through the carried word, given that it carries the passage of the strand;
* `cellPinEquiv`, `cellPinCopy_eq_copyOld`: **the copy at `c` of the single-lift cable through the cell word and `V` is
  the old cable of the vacuum lift through the copy word at `c` beside the carried `V`**, read through `cellPinEquiv`
  and `liftBaseEquiv`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Reindex

without_info_trees
variable {R T T' W W' L L' : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype T']
  [DecidableEq T'] [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype L] [DecidableEq L]
  [Fintype L'] [DecidableEq L']

without_info_trees
/-- A reindexed passage read back through the inverse bijection. -/
theorem reindexCarrierPassage_symm {U A B : Type} (e : B ≃ A) {p : Matrix (A × U) (U × A) ℂ}
    {q : Matrix (B × U) (U × B) ℂ} (h : q = reindexCarrierPassage e p) : p = reindexCarrierPassage e.symm q := by
  subst h
  unfold reindexCarrierPassage
  ext ⟨a, u⟩ ⟨u', a'⟩
  simp

without_info_trees
/-- Two double readings of a matrix agree when the composite readings agree. -/
theorem submatrix_submatrix_congr {α β γ δ ε ζ η θ : Type} (M : Matrix α β ℂ) {a : γ → α} {b : δ → β}
    {c : ε → γ} {d : ζ → δ} {a' : η → α} {b' : θ → β} {c' : ε → η} {d' : ζ → θ} (h1 : a ∘ c = a' ∘ c')
    (h2 : b ∘ d = b' ∘ d') : (M.submatrix a b).submatrix c d = (M.submatrix a' b').submatrix c' d' := by
  simp only [Matrix.submatrix_submatrix, h1, h2]

without_info_trees
/-- A double reading of a matrix is the composite reading. -/
theorem submatrix_submatrix_eq {α β γ δ ε ζ : Type} (M : Matrix α β ℂ) {a : γ → α} {b : δ → β}
    {c : ε → γ} {d : ζ → δ} {a' : ε → α} {b' : ζ → β} (h1 : a ∘ c = a') (h2 : b ∘ d = b') :
    (M.submatrix a b).submatrix c d = M.submatrix a' b' := by
  rw [Matrix.submatrix_submatrix, h1, h2]

without_info_trees
/-- **The left tensor rule through a reindexed passage of a reindexed matrix.** -/
theorem openWhiskerLeft_reindex {Y₂ Y₂' Y₃ Y₃' : Type} [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₂']
    [DecidableEq Y₂'] [Fintype Y₃] [DecidableEq Y₃] [Fintype Y₃'] [DecidableEq Y₃'] (eT : T' ≃ T)
    (e₂ : Y₂ ≃ Y₂') (e₃ : Y₃ ≃ Y₃') (Pi : Matrix (T × R) (R × T) ℂ) (g : Matrix (R × Y₂') (R × Y₃') ℂ) :
    openWhiskerLeft (reindexCarrierPassage eT Pi)
        (g.submatrix ((Equiv.refl R).prodCongr e₂) ((Equiv.refl R).prodCongr e₃)) =
      (openWhiskerLeft Pi g).submatrix ((Equiv.refl R).prodCongr (eT.prodCongr e₂))
        ((Equiv.refl R).prodCongr (eT.prodCongr e₃)) := by
  rw [← ltensorMat_eq_openWhiskerLeft, ← ltensorMat_eq_openWhiskerLeft]
  have hc : (reindexCarrierPassage eT Pi).submatrix (eT.symm.prodCongr (Equiv.refl R))
      ((Equiv.refl R).prodCongr eT.symm) = Pi := by
    unfold reindexCarrierPassage
    ext ⟨t, r⟩ ⟨r', t'⟩
    simp
  have h := ltensorMat_reindex_words eT.symm e₂ e₃ (reindexCarrierPassage eT Pi) g
  rw [hc, Equiv.symm_symm] at h
  exact h.symm

without_info_trees
/-- **The cable `liftWordCable` under bijections of the coordinates of the two words and of the lift.** -/
theorem liftWordCable_reindex (eT : T' ≃ T) (eW : W' ≃ W) (eL : L' ≃ L) (Pi : Matrix (T × R) (R × T) ℂ)
    (g : Matrix (R × (W × L)) (R × (L × W)) ℂ) (Old : Matrix ((R × T) × L) (L × (R × T)) ℂ) :
    liftWordCable (reindexCarrierPassage eT Pi)
        (g.submatrix ((Equiv.refl R).prodCongr (eW.prodCongr eL)) ((Equiv.refl R).prodCongr (eL.prodCongr eW)))
        (Old.submatrix (Prod.map (Prod.map id eT) eL) (Prod.map eL (Prod.map id eT))) =
      (liftWordCable Pi g Old).submatrix (Prod.map (Prod.map id (Prod.map eT eW)) eL)
        (Prod.map eL (Prod.map id (Prod.map eT eW))) := by
  unfold liftWordCable
  rw [openWhiskerLeft_reindex, ← Matrix.submatrix_mul_equiv _ _ _
    (((Equiv.refl R).prodCongr eT).prodCongr (eL.prodCongr eW)) _]
  congr 1
  ext ⟨⟨r, t⟩, l, w⟩ ⟨l', r', t', w'⟩
  simp [cableBesideW, Matrix.kroneckerMap_apply, Matrix.one_apply]

end Reindex

section Letters

without_info_trees
/-- **A word carried letter by letter along a map preserving a property of the letters** has all its letters with the
property when the word has. -/
theorem allLetters_freeWordMap {L L' : Type} {p : L → Prop} {p' : L' → Prop} (f : L → L')
    (hf : ∀ l, p l → p' (f l)) : ∀ U : FreeMonoidalCategory L, Detectors.Alpha.AllLetters p U →
      Detectors.Alpha.AllLetters p' (Detectors.Alpha.freeWordMap f U)
  | .of l, h => hf l h
  | .unit, _ => trivial
  | .tensor U V, h => ⟨allLetters_freeWordMap f hf U h.1, allLetters_freeWordMap f hf V h.2⟩

end Letters

namespace RNatCell

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

without_info_trees
open scoped Notation.YB_2

without_info_trees
open scoped Notation.PcY_2

without_info_trees
open scoped Notation.FExtY_2

without_info_trees
open scoped Notation.FSidesY_2

without_info_trees
open scoped Notation.FVacY_2

without_info_trees
open scoped Notation.FAlphY

without_info_trees
open scoped Notation.FObjY_2

without_info_trees
set_option hygiene false in
local macro "FBaseY" : term => `(copyBase Y)

without_info_trees
set_option hygiene false in
local macro "FCTY" : term => `(copyTransport Y)

without_info_trees
set_option hygiene false in
local macro "FYw[" U:term "]" : term => `(Fine.wordTy (YB) ((FBaseY) $U))

without_info_trees
set_option hygiene false in
local macro "FXl[" x:term "]" : term => `(copyLiftLetter Y $x)

without_info_trees
set_option hygiene false in
local macro "FId[" U:term "]" : term => `(@CategoryStruct.id (Detectors.Alpha.AWords (FObjY)) _ $U)

without_info_trees
open scoped Notation.LObjY_2

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CTY

without_info_trees
open scoped Notation.ExtCY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.LiftsY

without_info_trees
open scoped Notation.URealY

without_info_trees
open scoped Notation.FixY

without_info_trees
open scoped Notation.HutY

without_info_trees
open scoped Notation.StrandY

without_info_trees
set_option hygiene false in
local macro "Wv" V:term:max : term => `(Fine.wordTy (YB) ((CBaseY) $V))

without_info_trees
/-- **The compressed passage through the carrier of a word is that through a regrouped word**, read through the
regrouping. -/
theorem compPass_of_regroup {u w : Word (ShoreCharged ⊕ Bool)}
    {e : Fine.wordTy (YB) u ≃ Fine.wordTy (YB) w} (h : WordRegroup (PcY) u w e) :
    S.outer.compPass (Fine.wordCar (PcY) u) Y.O.sort Y.O.res.ι =
      reindexCarrierPassage e (S.outer.compPass (Fine.wordCar (PcY) w) Y.O.sort Y.O.res.ι) := by
  rw [h.1, CodeFamily.compPass_ofEquiv]
  rfl

without_info_trees
/-- **The words of the letters `W`, `Wᵛ` carried to a position pair are words of the letters `W`, `Wᵛ`.** -/
theorem allLetters_cellWordAtPair (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) {V : Detectors.Alpha.AWords (LObjY)}
    (hV : Detectors.Alpha.AllLetters (fun l : Bool ⊕ (Bool ⊕ Bool) => l.isLeft = true) V) :
    Detectors.Alpha.AllLetters (fun l => l.isLeft = true) (cellWordAtPair Y.M Y.O c V) :=
  allLetters_freeWordMap _ (fun l hl => by cases l <;> simp_all [cellLetterAtPair, Detectors.Alpha.liftLetterMap])
    V hV

without_info_trees
/-- **The identity of a word of the letters `W`, `Wᵛ` of all the shores transports to `1`**: the word is realized by a
unitary. -/
theorem copyTransport_id_of_wire {V : Detectors.Alpha.AWords (FObjY)}
    (hV : Detectors.Alpha.AllLetters (fun l => l.isLeft = true) V) : (FCTY) (𝟙 V) = 1 :=
  (congrArg (copyTransportE Y) (((FAlphY).realize_id V).trans
    ((FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _) V hV))).trans
    (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))

section Frame

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → Detectors.Alpha.AWords (LObjY))

without_info_trees
set_option hygiene false in
local macro "TAY" : term =>
  `(Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))

without_info_trees
/-- **The coordinates of the copy word at `c` beside the carried word `V`**: the cell word of the new points beside
`V`. -/
def cellPinEquiv (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY)) :
    FYw[copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V] ≃ (TAY) × Wv V :=
  (copyAppendEquiv Y _ _).trans ((cellCopyEquiv Y N Sw c).prodCongr (copyBaseEquiv Y (cellPair₀ Y) V))

without_info_trees
/-- **The coordinates `cellPinEquiv` are a regrouping.** -/
theorem cellPin_regroup (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) (V : Detectors.Alpha.AWords (LObjY)) :
    WordRegroup (PcY) ((FBaseY) (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V))
      (.tensor (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))) ((CBaseY) V))
      (cellPinEquiv Y N Sw c V) :=
  (copyAppend_regroup Y _ _).trans ((cellCopy_regroup Y N Sw c).prodCongr
    (WordRegroup.cast (copyBase_atPair Y (cellPair₀ Y) V)))

without_info_trees

end Frame

without_info_trees
/-- **A transport carried to the pair of the cell, read through identifications of its words with others**: for `h`
carrying `g` to the pair of the cell and `h'` equal to `h` between words equal to the carried words, the transport of
`h'` read on the coordinates of the cell through the identifications is the transport of `g`. -/
theorem transport_read_of_carried {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    {h : copyWordAt Y (cellPair₀ Y) U ⟶ copyWordAt Y (cellPair₀ Y) W} (hc : CarriedAt Y (cellPair₀ Y) g h)
    {A B : Detectors.Alpha.AWords (FObjY)} (hA : copyWordAt Y (cellPair₀ Y) U = A)
    (hB : copyWordAt Y (cellPair₀ Y) W = B) (h' : A ⟶ B) (hh : HEq h h') :
    ((FCTY) h').submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) W).symm.trans
          (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) hB))))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) U).symm.trans
          (Equiv.cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) hA)))) = (CTY) g := by
  subst hA hB
  cases hh
  exact (carriedAt_pair₀_iff Y g h).mp hc

without_info_trees
/-- The inverse coordinates of a carried tensor product, read through identifications of the carried words. -/
theorem cast_copyBaseEquiv_append_symm (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) {U₁ U₂ : Detectors.Alpha.AWords (LObjY)}
    {A₁ A₂ : Detectors.Alpha.AWords (FObjY)} (h₁ : copyWordAt Y c U₁ = A₁) (h₂ : copyWordAt Y c U₂ = A₂)
    (hT : copyWordAt Y c (U₁ ⊗ U₂) = A₁ ⊗ A₂)
    (p : Fine.wordTy (YB) ((CBaseY) U₁) × Fine.wordTy (YB) ((CBaseY) U₂)) :
    cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) hT)
        ((copyBaseEquiv Y c (U₁ ⊗ U₂)).symm ((cellAppendEquiv Y U₁ U₂).symm p)) =
      (copyAppendEquiv Y A₁ A₂).symm
        (cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) h₁) ((copyBaseEquiv Y c U₁).symm p.1),
          cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) h₂) ((copyBaseEquiv Y c U₂).symm p.2)) := by
  subst h₁ h₂
  exact (cast_eq _ _).trans (copyBaseEquiv_append_symm Y c U₁ U₂ p)

without_info_trees
/-- The inverse coordinates of a carried word, read through identifications of the word and of the carried word. -/
theorem cast_copyBaseEquiv_symm (c : Fin (Y.M.outerFamily.slotCount Y.O.sort false) ×
    Fin (Y.M.outerFamily.slotCount Y.O.sort true)) {U U' : Detectors.Alpha.AWords (LObjY)} (hU : U = U')
    (hA : copyWordAt Y c U = copyWordAt Y c U') (z : Fine.wordTy (YB) ((CBaseY) U)) :
    cast (congrArg (fun T => Fine.wordTy (YB) (copyBase Y T)) hA) ((copyBaseEquiv Y c U).symm z) =
      (copyBaseEquiv Y c U').symm (cast (congrArg (fun T => Fine.wordTy (YB) ((CBaseY) T)) hU) z) := by
  subst hU
  exact (cast_eq _ _).trans (congrArg _ (cast_eq _ _).symm)

without_info_trees
/-- **The transported passage of the lift through a word read from the passage of the copy strand**: when the passage
of the copy strand through the word carried to the pair of the cell carries the passage of the strand of the lift
(`carriedAt_pair₀_strandPass`), the transported passage `cellLiftGV` of the lift is its reading on the pairs. -/
theorem cellLiftGV_of_carried (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V))) :
    cellLiftGV Y x V =
      (((FCTY) (copyStrandPassF Y x (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ FXl[x]).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y FXl[x] _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (liftBaseEquiv Y x).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((liftBaseEquiv Y x).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)) := by
  have K := transport_read_of_carried Y hII (by exact rfl) (by exact rfl)
    (copyStrandPassF Y x (cellWordAtPair Y.M Y.O (cellPair₀ Y) V)) (by exact HEq.rfl)
  have e : cellLiftGV Y x V = reix (cellAppendEquiv Y (cellLiftLetter Y x) V).symm
      (cellAppendEquiv Y V (cellLiftLetter Y x)).symm ((CTY) ((StrandY x).pass V)) := rfl
  refine e.trans ((congrArg (reix (cellAppendEquiv Y (cellLiftLetter Y x) V).symm
    (cellAppendEquiv Y V (cellLiftLetter Y x)).symm) K.symm).trans
    (submatrix_submatrix_congr _ (funext fun p => Prod.ext rfl ?_) (funext fun p => Prod.ext rfl ?_)))
  · exact (cast_copyBaseEquiv_append_symm Y (cellPair₀ Y) (U₁ := V) (U₂ := (StrandY x).obj) rfl rfl rfl p.2).trans
      (congrArg₂ (fun a b => (copyAppendEquiv Y (copyWordAt Y (cellPair₀ Y) V) FXl[x]).symm (a, b)) (cast_eq _ _)
        ((cast_copyBaseEquiv_symm Y (cellPair₀ Y) (U' := cellLiftLetter Y x) rfl rfl p.2.2).trans
          (congrArg _ (cast_eq _ _))))
  · exact (cast_copyBaseEquiv_append_symm Y (cellPair₀ Y) (U₁ := (StrandY x).obj) (U₂ := V) rfl rfl rfl p.2).trans
      (congrArg₂ (fun a b => (copyAppendEquiv Y FXl[x] (copyWordAt Y (cellPair₀ Y) V)).symm (a, b))
        ((cast_copyBaseEquiv_symm Y (cellPair₀ Y) (U' := cellLiftLetter Y x) rfl rfl p.2.1).trans
          (congrArg _ (cast_eq _ _))) (cast_eq _ _))

section Pin

without_info_trees
variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → Detectors.Alpha.AWords (LObjY))

without_info_trees
/-- **The copy at the position pairs `c` of the single-lift cable is the old cable through the copy word beside the
carried word** (Section 15): the cable `liftWordCable` through the passage of the reference through the
cell word of the new points, of the transported passage of the lift through `V`, after the copy `cellOldCopy c` of the
old cable, is the old cable of a strand through the copy word at `c` beside `V` carried to the pair of the cell,
read through `cellPinEquiv` and `liftBaseEquiv`; given the passage of the copy strand through the carried `V`
(`carriedAt_pair₀_strandPass`) and the transport `1` of the identity of the carried `V`. -/
theorem strandPinCopy_eq_copyOld (A : Detectors.Alpha.AWords (LObjY)) (g : ∀ V : Detectors.Alpha.AWords (LObjY), A ⊗ V ⟶ V ⊗ A)
    (Z : Detectors.Alpha.AWords (FObjY)) (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hGV : strandGV Y A V (g V) =
      (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
          ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm)).submatrix
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((copyBaseEquiv Y (cellPair₀ Y) V).symm.prodCongr
          (eZ).symm))
        ((Equiv.refl (Fin Y.O.k)).prodCongr ((eZ).symm.prodCongr
          (copyBaseEquiv Y (cellPair₀ Y) V).symm)))
    (htens : CopyPassesTensor Y (Z := Z) (p))
    (hV : (FCTY) FId[cellWordAtPair Y.M Y.O (cellPair₀ Y) V] = 1) :
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (strandGV Y A V (g V)) (strandOldCopy Y N Sw A Z eZ p c) =
      (strandCopyOld Y Z p (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)).submatrix
        (Prod.map (Prod.map id (cellPinEquiv Y N Sw c V).symm) (eZ).symm)
        (Prod.map (eZ).symm (Prod.map id (cellPinEquiv Y N Sw c V).symm)) := by
  have hT := reindexCarrierPassage_symm _ (cellCopy_compPass Y N Sw c)
  have hG := hGV
  have h1 := strandCopyOld_tensor Y Z p htens (copyCellWord Y Sw (newPairs Y N c)) (cellWordAtPair Y.M Y.O (cellPair₀ Y) V) hV
  have e0 := congrArg₂ (fun P g => liftWordCable P g (strandOldCopy Y N Sw A Z eZ p c)) hT hG
  have e1 := liftWordCable_reindex (cellCopyEquiv Y N Sw c).symm (copyBaseEquiv Y (cellPair₀ Y) V).symm
    (eZ).symm (S.outer.compPass (Fine.wordCar (PcY) ((FBaseY) (copyCellWord Y Sw (newPairs Y N c))))
      Y.O.sort Y.O.res.ι)
    (((FCTY) (p (cellWordAtPair Y.M Y.O (cellPair₀ Y) V))).submatrix
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y _ Z).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyAppendEquiv Y Z _).symm))
    (strandCopyOld Y Z p (copyCellWord Y Sw (newPairs Y N c)))
  have h2 := congrArg (fun M => M.submatrix
    (Prod.map (Prod.map id (Prod.map (cellCopyEquiv Y N Sw c).symm (copyBaseEquiv Y (cellPair₀ Y) V).symm))
      (eZ).symm)
    (Prod.map (eZ).symm
      (Prod.map id (Prod.map (cellCopyEquiv Y N Sw c).symm (copyBaseEquiv Y (cellPair₀ Y) V).symm)))) h1
  exact e0.trans (e1.trans (h2.symm.trans (submatrix_submatrix_eq _ (funext fun _ => rfl) (funext fun _ => rfl))))

without_info_trees
/-- **The copy at the position pairs `c` of the single-lift cable is the old cable through the copy word beside the
carried word** (Section 15): the cable `liftWordCable` through the passage of the reference through the
cell word of the new points, of the transported passage of the lift through `V`, after the copy `cellOldCopy c` of the
old cable, is the old cable of the vacuum lift through the copy word at `c` beside `V` carried to the pair of the cell,
read through `cellPinEquiv` and `liftBaseEquiv`; given the passage of the copy strand through the carried `V`
(`carriedAt_pair₀_strandPass`) and the transport `1` of the identity of the carried `V`. -/
theorem cellPinCopy_eq_copyOld (x : Bool) (V : Detectors.Alpha.AWords (LObjY))
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (hII : CarriedAt Y (cellPair₀ Y) ((StrandY x).pass V) (copyStrandPassF Y x (copyWordAt Y (cellPair₀ Y) V)))
    (hV : (FCTY) FId[cellWordAtPair Y.M Y.O (cellPair₀ Y) V] = 1) :
    liftWordCable (S.outer.compPass (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
        (fun t => (CBaseY) (Sw t)))) Y.O.sort Y.O.res.ι) (cellLiftGV Y x V) (cellOldCopy Y N Sw x c) =
      (copyOld Y x (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)).submatrix
        (Prod.map (Prod.map id (cellPinEquiv Y N Sw c V).symm) (liftBaseEquiv Y x).symm)
        (Prod.map (liftBaseEquiv Y x).symm (Prod.map id (cellPinEquiv Y N Sw c V).symm)) :=
  by kernel_exact strandPinCopy_eq_copyOld (A := cellLiftLetter Y x) (g := (StrandY x).pass) (Z := copyLiftLetter Y x) (eZ := liftBaseEquiv Y x) (p := copyStrandPassF Y x) (V := V) (c := c) (hV := hV) (hGV := cellLiftGV_of_carried Y x V hII) (htens := vacStrand_copyPassesTensor Y x) (N := N) (Sw := Sw) ..

end Pin

end RNatCell

end SymPlGH.Evaluation.Odd.Record
