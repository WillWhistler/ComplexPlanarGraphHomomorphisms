module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedRefinedInputs

/-!
# The refined fused letters as extended readers (Lemmas 15.17 and 13.19)

See Section 15.

At charged data with readers `Θ_i = ∏_t ∑_λ R(img t (leg t) λ) ⊗ act t λ` of the fused letters
(`ResolvedChargedData.ExtendedReaders`) and head cuts `E_c` with legs (`HeadCuts.Legs`), the cuts are **read on their
legs** (`HeadCuts.LegReads`) when each cut is the product along its legs of opened readers
`∑_μ R(img' t (leg t) μ) ⊗ act' t μ` of the codes of the sorts of the legs. The pieces `E_c Θ_i` are then the opened
readers of the reader system of the pieces (`HeadCuts.pieceSys`): along the legs of the reader and then those of the
cut, the product of the opened readers is `Θ_i E_c = E_c Θ_i` (`HeadCuts.refinedLeg_eq`). This gives extended readers
(`HeadCuts.refinedExtended`) whose fused inputs are the refined fused inputs of the head cuts by definition
(`HeadCuts.refinedExtended_fusedInputs`).

At the head cuts of two old codes (`HeadCuts.ofPlaces`) the cut `D^L_(i_L) D^R_(i_R)` is read on the slots `i_L`, `i_R`
by the place cuts `D^s_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ` (`HeadCuts.placesLegReads`), and the extended readers of the
refined letters are `ExtendedReaders.placesExtended`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section FinProd

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The product of a finite family of matrices is the product of the list of its values. -/
theorem finProdM_eq_prod : ∀ (n : ℕ) (f : Fin n → Matrix m m ℂ), finProdM n f = (List.ofFn f).prod
  | 0, _ => by simp [finProdM]
  | 1, f => by simp [finProdM]
  | n + 2, f => by
    rw [List.ofFn_succ, List.prod_cons, ← finProdM_eq_prod (n + 1)]
    rfl

/-- **The product along a concatenation of lists** is the product along the first list times the product along the
second. -/
theorem finProdM_append {σ : Type} {l1 l2 : List σ} (f : Fin (l1 ++ l2).length → Matrix m m ℂ) :
    finProdM (l1 ++ l2).length f =
      finProdM l1.length (fun t => f (ReaderSystem.leftIdx t)) *
        finProdM l2.length (fun t => f (ReaderSystem.rightIdx t)) := by
  rw [finProdM_eq_prod, finProdM_eq_prod, finProdM_eq_prod, List.ofFn_congr List.length_append f, List.ofFn_add,
    List.prod_append]
  rfl

end FinProd

/-- **The action reader of a coordinate type equal to another** is the action reader of that type, through the cast. -/
theorem actionReader_cast {G Y Λ Λ' : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    [iΛ : Fintype Λ] [iΛ' : Fintype Λ'] (e : Λ = Λ') (m : Matrix G (G × G) ℂ) (h : Λ' → G → ℂ)
    (ρ : Λ' → Matrix Y Y ℂ) :
    actionReader m h ρ = actionReader m (fun x => h (cast e x)) (fun x => ρ (cast e x)) := by
  subst e
  obtain rfl : iΛ = iΛ' := Subsingleton.elim _ _
  rfl

namespace ReaderSystem

section AppendTypes

variable {σ : Type} {slots : σ → ℕ} {l1 l2 : List σ}

/-- **The coordinate types along a concatenation of lists**: those of the first list, then those of the second. -/
def appendTy (A : Fin l1.length → Type) (B : Fin l2.length → Type) (t : Fin (l1 ++ l2).length) : Type :=
  if h : t.1 < l1.length then A ⟨t.1, h⟩ else B ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩

variable {A : Fin l1.length → Type} {B : Fin l2.length → Type}

/-- The appended type family has finite fibres. -/
instance appendTy.instFintype [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] (t : Fin (l1 ++ l2).length) :
    Fintype (appendTy A B t) := by
  unfold appendTy
  split <;> infer_instance

/-- The appended type family has decidable equality. -/
instance appendTy.instDecidableEq [∀ t, DecidableEq (A t)] [∀ t, DecidableEq (B t)] (t : Fin (l1 ++ l2).length) :
    DecidableEq (appendTy A B t) := by
  unfold appendTy
  split <;> infer_instance

/-- The appended type family at a left index is the left family. -/
theorem appendTy_left (t : Fin l1.length) : appendTy A B (leftIdx (l2 := l2) t) = A t :=
  dite_eq_left t.2

/-- The right index shifted back by the left length is the index. -/
theorem rightIdx_sub (t : Fin l2.length) :
    (⟨(rightIdx (l1 := l1) t).1 - l1.length,
      lt_of_not_lt_append _ (by simp [rightIdx])⟩ : Fin l2.length) = t :=
  Fin.ext (by simp [rightIdx])

/-- The appended type family at a right index is the right family. -/
theorem appendTy_right (t : Fin l2.length) : appendTy A B (rightIdx (l1 := l1) t) = B t :=
  (dite_eq_right (show ¬ (rightIdx (l1 := l1) t).1 < l1.length by simp [rightIdx])).trans
    (congrArg B (rightIdx_sub t))

/-- **The images of the coordinates along a concatenation of lists**: on a leg of the first list those of the first,
on a leg of the second list those of the second. -/
def appendImg {β : Type} (fA : ∀ t, Fin (slots (l1.get t)) → A t → β) (fB : ∀ t, Fin (slots (l2.get t)) → B t → β)
    (t : Fin (l1 ++ l2).length) (i : Fin (slots ((l1 ++ l2).get t))) (x : appendTy A B t) : β :=
  if h : t.1 < l1.length then
    fA ⟨t.1, h⟩ (Fin.cast (congrArg slots (get_append_lt t h)) i)
      (cast (show appendTy A B t = A ⟨t.1, h⟩ from dite_eq_left h) x)
  else
    fB ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩ (Fin.cast (congrArg slots (get_append_ge t h)) i)
      (cast (show appendTy A B t = B ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩ from dite_eq_right h) x)

/-- **The values of the coordinates along a concatenation of lists.** -/
def appendAct {β : Type} (fA : ∀ t, A t → β) (fB : ∀ t, B t → β) (t : Fin (l1 ++ l2).length)
    (x : appendTy A B t) : β :=
  if h : t.1 < l1.length then fA ⟨t.1, h⟩ (cast (show appendTy A B t = A ⟨t.1, h⟩ from dite_eq_left h) x)
  else fB ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩
    (cast (show appendTy A B t = B ⟨t.1 - l1.length, lt_of_not_lt_append t h⟩ from dite_eq_right h) x)

variable {β : Type}

/-- The appended image at a left index is the left image. -/
theorem appendImg_left (fA : ∀ t, Fin (slots (l1.get t)) → A t → β) (fB : ∀ t, Fin (slots (l2.get t)) → B t → β)
    (t : Fin l1.length) (i : Fin (slots ((l1 ++ l2).get (leftIdx t)))) (x : appendTy A B (leftIdx t)) :
    appendImg fA fB (leftIdx t) i x =
      fA t (Fin.cast (congrArg slots (get_append_lt (leftIdx t) t.2)) i) (cast (appendTy_left t) x) := by
  unfold appendImg
  rw [dite_eq_left (show (leftIdx (l2 := l2) t).1 < l1.length from t.2)]
  rfl

/-- The appended action at a left index is the left action. -/
theorem appendAct_left (fA : ∀ t, A t → β) (fB : ∀ t, B t → β) (t : Fin l1.length)
    (x : appendTy A B (leftIdx t)) :
    appendAct fA fB (leftIdx t) x = fA t (cast (appendTy_left t) x) := by
  unfold appendAct
  rw [dite_eq_left (show (leftIdx (l2 := l2) t).1 < l1.length from t.2)]
  rfl

/-- The appended image at a right index is the right image. -/
theorem appendImg_right (fA : ∀ t, Fin (slots (l1.get t)) → A t → β) (fB : ∀ t, Fin (slots (l2.get t)) → B t → β)
    (t : Fin l2.length) (i : Fin (slots ((l1 ++ l2).get (rightIdx t)))) (x : appendTy A B (rightIdx t)) :
    appendImg fA fB (rightIdx t) i x =
      fB t (Fin.cast (congrArg slots (get_rightIdx t)) i) (cast (appendTy_right t) x) := by
  have hge : ¬ (rightIdx (l1 := l1) t).1 < l1.length := by simp [rightIdx]
  have key : ∀ (u : Fin l2.length) (_ : u = t) (c1 : slots ((l1 ++ l2).get (rightIdx t)) = slots (l2.get u))
      (c2 : appendTy A B (rightIdx t) = B u),
      fB u (Fin.cast c1 i) (cast c2 x) = fB t (Fin.cast (congrArg slots (get_rightIdx t)) i)
        (cast (appendTy_right t) x) := by
    intro u hu c1 c2
    subst hu
    rfl
  unfold appendImg
  rw [dite_eq_right hge]
  exact key _ (rightIdx_sub t) _ _

/-- The appended action at a right index is the right action. -/
theorem appendAct_right (fA : ∀ t, A t → β) (fB : ∀ t, B t → β) (t : Fin l2.length)
    (x : appendTy A B (rightIdx t)) :
    appendAct fA fB (rightIdx t) x = fB t (cast (appendTy_right t) x) := by
  have hge : ¬ (rightIdx (l1 := l1) t).1 < l1.length := by simp [rightIdx]
  have key : ∀ (u : Fin l2.length) (_ : u = t) (c2 : appendTy A B (rightIdx t) = B u),
      fB u (cast c2 x) = fB t (cast (appendTy_right t) x) := by
    intro u hu c2
    subst hu
    rfl
  unfold appendAct
  rw [dite_eq_right hge]
  exact key _ (rightIdx_sub t) _

/-- **The action readers along a concatenation of lists, at a leg of the first list**, are those of the first list. -/
theorem actionReader_append_left {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] (m : Matrix G (G × G) ℂ)
    (fA : ∀ t, Fin (slots (l1.get t)) → A t → G → ℂ) (fB : ∀ t, Fin (slots (l2.get t)) → B t → G → ℂ)
    (aA : ∀ t, A t → Matrix Y Y ℂ) (aB : ∀ t, B t → Matrix Y Y ℂ)
    (a : (t : Fin l1.length) → Fin (slots (l1.get t))) (b : (t : Fin l2.length) → Fin (slots (l2.get t)))
    (t : Fin l1.length) :
    actionReader m (appendImg fA fB (leftIdx t) (appendLegs a b (leftIdx t))) (appendAct aA aB (leftIdx t)) =
      actionReader m (fA t (a t)) (aA t) := by
  refine (actionReader_cast (appendTy_left t).symm m _ _).trans ?_
  have hi : Fin.cast (congrArg slots (get_append_lt (leftIdx (l2 := l2) t) t.2)) (appendLegs a b (leftIdx t)) =
      a t := Fin.ext (by rw [Fin.val_cast]; exact appendLegs_val_lt a b _ t.2)
  congr 1 <;> funext x
  · rw [appendImg_left, cast_cast, cast_eq]
    exact congrArg (fun i => fA t i x) hi
  · rw [appendAct_left, cast_cast, cast_eq]

/-- **The action readers along a concatenation of lists, at a leg of the second list**, are those of the second
list. -/
theorem actionReader_append_right {G Y : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y]
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] (m : Matrix G (G × G) ℂ)
    (fA : ∀ t, Fin (slots (l1.get t)) → A t → G → ℂ) (fB : ∀ t, Fin (slots (l2.get t)) → B t → G → ℂ)
    (aA : ∀ t, A t → Matrix Y Y ℂ) (aB : ∀ t, B t → Matrix Y Y ℂ)
    (a : (t : Fin l1.length) → Fin (slots (l1.get t))) (b : (t : Fin l2.length) → Fin (slots (l2.get t)))
    (t : Fin l2.length) :
    actionReader m (appendImg fA fB (rightIdx t) (appendLegs a b (rightIdx t))) (appendAct aA aB (rightIdx t)) =
      actionReader m (fB t (b t)) (aB t) := by
  refine (actionReader_cast (appendTy_right t).symm m _ _).trans ?_
  have hge : ¬ (rightIdx (l1 := l1) t).1 < l1.length := by simp [rightIdx]
  have hi : Fin.cast (congrArg slots (get_rightIdx (l1 := l1) t)) (appendLegs a b (rightIdx t)) = b t := by
    apply Fin.ext
    rw [Fin.val_cast, appendLegs_val_ge a b _ hge]
    exact congrArg (fun u => (b u).val) (rightIdx_sub t)
  congr 1 <;> funext x
  · rw [appendImg_right, cast_cast, cast_eq]
    exact congrArg (fun i => fB t i x) hi
  · rw [appendAct_right, cast_cast, cast_eq]

end AppendTypes

end ReaderSystem

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

namespace ResolvedChargedData

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd}

namespace ExtendedReaders

variable {E : X.ExtendedReaders}

namespace HeadCuts

variable {H : E.HeadCuts}

/-- **The head cuts read on their legs** (Lemmas 15.17 and 13.19): for each leg of the cuts of a fused letter, the
coordinates of an action of the code of the sort of the leg, their images at the slots of the sort and their matrices
on the pair word; each cut is the product along its legs of the opened readers `∑_μ R(img t (leg t) μ) ⊗ act t μ`. -/
structure LegReads (HL : H.Legs) where
  /-- The coordinates of the action at a leg of the cuts. -/
  Λ : (j : Fin 2) → Fin (HL.w j).length → Type
  [fintypeΛ : ∀ j t, Fintype (Λ j t)]
  [decEqΛ : ∀ j t, DecidableEq (Λ j t)]
  /-- The images of the coordinates at the slots of the sort of the leg. -/
  img : ∀ j t, Fin (X.base.slots ((HL.w j).get t)) → Λ j t → Fin X.base.rdim → ℂ
  /-- The matrices of the coordinates on the pair word. -/
  act : ∀ j t, Λ j t → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ
  /-- Each cut is the product along its legs of the opened readers. -/
  cut_eq : ∀ j c, H.cut j c = finProdM (HL.w j).length fun t => actionReader X.mB (img j t (HL.legs j c t)) (act j t)

attribute [instance] LegReads.fintypeΛ LegReads.decEqΛ

variable {HL : H.Legs} (LR : LegReads HL)

namespace LegReads

/-- The coordinates of the refined readers at a leg: those of the reader, then those of the cut. -/
abbrev refΛ (j : Fin 2) : Fin (pieceSys HL j).w.length → Type := ReaderSystem.appendTy (E.Λ j) (LR.Λ j)

/-- The images of the coordinates of the refined readers. -/
abbrev refImg (j : Fin 2) (t : Fin (pieceSys HL j).w.length) :
    Fin (X.base.slots ((pieceSys HL j).w.get t)) → LR.refΛ j t → Fin X.base.rdim → ℂ :=
  ReaderSystem.appendImg (E.img j) (LR.img j) t

/-- The matrices of the coordinates of the refined readers. -/
abbrev refAct (j : Fin 2) (t : Fin (pieceSys HL j).w.length) :
    LR.refΛ j t → Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  ReaderSystem.appendAct (E.act j) (LR.act j) t

/-- **The opened reader of a refined letter is the piece** `E_c Θ_i`: along the legs of the reader and of the cut,
the product of the opened readers is `Θ_i E_c = E_c Θ_i`. -/
theorem refinedLeg_eq (j : Fin 2) (i : Fin (pieceSys HL j).n) :
    X.legPairReader E.srt (pieceSys HL) (Λ := LR.refΛ) LR.refImg LR.refAct j i =
      H.cut j (H.pieceEquiv j i).2 * X.legPairReader E.srt E.rs E.img E.act j (H.pieceEquiv j i).1 := by
  show finProdM ((E.rs j).w ++ HL.w j).length (fun t => actionReader X.mB
      (ReaderSystem.appendImg (E.img j) (LR.img j) t
        (ReaderSystem.appendLegs ((E.rs j).legs (H.pieceEquiv j i).1) (HL.legs j (H.pieceEquiv j i).2) t))
      (ReaderSystem.appendAct (E.act j) (LR.act j) t)) = _
  rw [finProdM_append]
  simp only [ReaderSystem.actionReader_append_left, ReaderSystem.actionReader_append_right]
  rw [← LR.cut_eq j]
  exact (H.comm j _ _).symm

end LegReads

/-- The refined pieces multiply as the head cuts times the leg pair reader, on matching indices. -/
theorem refined_mul (H : E.HeadCuts) (j : Fin 2) (p p' : Fin (E.rs j).n × H.Cut j) :
    (H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1) *
        (H.cut j p'.2 * X.legPairReader E.srt E.rs E.img E.act j p'.1) =
      if p = p' then H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1 else 0 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X.legPairReader E.srt E.rs E.img E.act j p.1), ← H.comm j p'.2 p.1,
    Matrix.mul_assoc, ← Matrix.mul_assoc (H.cut j p.2), H.orth, E.orth]
  obtain ⟨i, c⟩ := p
  obtain ⟨i', c'⟩ := p'
  by_cases hc : c = c' <;> by_cases hi : i = i' <;> simp [hc, hi]


/-- **The extended readers of the refined fused letters** (Lemmas 15.17 and 13.19): the reader system of the
pieces `(i, c)`, read along the legs of the reader and of the cut, with the opened readers `E_c Θ_i` and the pieces
`E_c Θ_i` in the record field as the readers. -/
def refinedExtended (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL) : X.ExtendedReaders where
  srt := E.srt
  rs := pieceSys HL
  Λ := LR.refΛ
  fintypeΛ j t := ReaderSystem.appendTy.instFintype t
  decEqΛ j t := ReaderSystem.appendTy.instDecidableEq t
  img := LR.refImg
  act := LR.refAct
  herm j i := by
    rw [LR.refinedLeg_eq, Matrix.conjTranspose_mul, E.herm, H.herm, H.comm]
  orth j i i' := by
    rw [LR.refinedLeg_eq, LR.refinedLeg_eq, H.refined_mul]
    by_cases h : i = i'
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right ((H.pieceEquiv j).injective.ne h), ite_eq_right h]
  sum j := by
    simp only [LR.refinedLeg_eq]
    rw [Equiv.sum_comp (H.pieceEquiv j) (fun p => H.cut j p.2 * X.legPairReader E.srt E.rs E.img E.act j p.1),
      Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, H.sum, Matrix.one_mul]
    exact E.sum j
  moves g j i := by
    rw [LR.refinedLeg_eq, LR.refinedLeg_eq, show (pieceSys HL j).act g i = H.pieceActHom j g i from rfl,
      H.pieceEquiv_pieceActHom]
    show _ = H.cut j (H.cutAct g j (H.pieceEquiv j i).2) *
      X.legPairReader E.srt E.rs E.img E.act j ((E.rs j).act g (H.pieceEquiv j i).1) * _
    rw [← Matrix.mul_assoc, H.moves, Matrix.mul_assoc, E.moves, ← Matrix.mul_assoc]
  readerL := H.pieceL
  readerL_emb j i p q := by
    rw [LR.refinedLeg_eq]
    show X.L.complexEmbedding ((H.cutL j (H.pieceEquiv j i).2 * E.readerL j (H.pieceEquiv j i).1) p q) = _
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, H.cutL_emb, E.readerL_emb]
  right a i := (H.refinedLaws HL).reader_right a i

end HeadCuts

end ExtendedReaders

end Generic

section Places

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ExtendedReaders

open SymPlGH.Evaluation.Odd.Codes (placeSlice)


/-- The coordinates of the place cuts at the legs `s_L`, `s_R`: the elements of the codes of the two sorts. -/
def placeΛ (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) : Fin [sL, sR].length → Type
  | ⟨0, _⟩ => ((openedNewCodes Dt L).family.code sL).H
  | ⟨1, _⟩ => ((openedNewCodes Dt L).family.code sR).H
  | ⟨_ + 2, _⟩ => PEmpty

/-- The placed type family has finite fibres. -/
instance placeΛ.instFintype (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) :
    ∀ t, Fintype (placeΛ (Dt := Dt) (L := L) sL sR t)
  | ⟨0, _⟩ => inferInstanceAs (Fintype ((openedNewCodes Dt L).family.code sL).H)
  | ⟨1, _⟩ => inferInstanceAs (Fintype ((openedNewCodes Dt L).family.code sR).H)
  | ⟨_ + 2, _⟩ => inferInstanceAs (Fintype PEmpty)

/-- The placed type family has decidable equality. -/
instance placeΛ.instDecidableEq (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) :
    ∀ t, DecidableEq (placeΛ (Dt := Dt) (L := L) sL sR t)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq ((openedNewCodes Dt L).family.code sL).H)
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq ((openedNewCodes Dt L).family.code sR).H)
  | ⟨_ + 2, _⟩ => inferInstanceAs (DecidableEq PEmpty)

/-- The images of the coordinates of the place cuts: the copy images of the elements of the codes at the places. -/
def placeImg (sL sR : Bool ⊕ (openedNewCodes Dt L).τ) :
    ∀ t, Fin (X.base.slots ([sL, sR].get t)) → placeΛ (Dt := Dt) (L := L) sL sR t → Fin X.base.rdim → ℂ
  | ⟨0, _⟩ => fun i h => R'.copyImage sL i h
  | ⟨1, _⟩ => fun i h => R'.copyImage sR i h
  | ⟨_ + 2, _⟩ => fun _ h => h.elim

/-- The matrices of the coordinates of the place cuts: the adjoint slices of the actions. -/
def placeAct (sL sR : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρL : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sL).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (ρR : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sR).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ) (j : Fin 2) :
    ∀ t, placeΛ (Dt := Dt) (L := L) sL sR t →
      Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ
  | ⟨0, _⟩ => fun h => (placeSlice (ρL j) h)ᴴ
  | ⟨1, _⟩ => fun h => (placeSlice (ρR j) h)ᴴ
  | ⟨_ + 2, _⟩ => fun h => h.elim

variable (E : X.ExtendedReaders)

/-- **The head cuts of two old codes read on their legs** (Lemma 15.17): the cut `D^L_(i_L) D^R_(i_R)` is the product
of the place cuts `D^s_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ` at the legs `i_L`, `i_R`. -/
def HeadCuts.placesLegReads (sL sR : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρL : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sL).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (ρR : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sR).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρL : ∀ j, ((openedNewCodes Dt L).family.code sL).PlaceAction (ρL j))
    (hρR : ∀ j, ((openedNewCodes Dt L).family.code sR).PlaceAction (ρR j))
    (hcross : ∀ j iL iR, X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR =
      X.placeCut sR (ρR j) iR * X.placeCut sL (ρL j) iL)
    (hcommL : ∀ j iL i, X.placeCut sL (ρL j) iL * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sL (ρL j) iL)
    (hcommR : ∀ j iR i, X.placeCut sR (ρR j) iR * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sR (ρR j) iR)
    (hrightL : ∀ j iL, actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hrightR : ∀ j iR, actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR) p q ∈ X.L.complexEmbedding.range)
    (hnodup : ∀ j, ((E.rs j).w ++ ([sL, sR] : List X.base.sorts)).Nodup) :
    (HeadCuts.ofPlaces E sL sR ρL ρR hρL hρR hcross hcommL hcommR hrightL hrightR hmem).LegReads
      (HeadCuts.placesLegs E sL sR ρL ρR hρL hρR hcross hcommL hcommR hrightL hrightR hmem hnodup) where
  Λ _ := placeΛ sL sR
  fintypeΛ _ := placeΛ.instFintype sL sR
  decEqΛ _ := placeΛ.instDecidableEq sL sR
  img _ := placeImg sL sR
  act := placeAct sL sR ρL ρR
  cut_eq _ _ := rfl

end ExtendedReaders

end Places

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
