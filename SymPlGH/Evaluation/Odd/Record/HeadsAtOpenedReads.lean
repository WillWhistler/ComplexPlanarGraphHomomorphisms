module

public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActPRefined
public import SymPlGH.Evaluation.Odd.Record.HeadCoactionActual
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers on the legs of the head cuts at the copied points are actual

Lemmas 13.19, 13.27 and 15.17.

At the head cuts of the copied points of the two old codes (`RNatCell.HeadsAtOpened`) the legs of the cuts are the old
sorts `s_L`, `s_R`, whose coordinates are the elements of the two codes, carried by the lines `(s, h)` of the merged
frame (`ExtendedReaders.placeReadImg`, `RNatCell.HeadsAtOpened.readImg`). On the line `(s_o, y)` the reader of a
refined fused letter is the adjoint slice `(B_(r_o y) ⊗ I)ᴴ` of the head action, read on the coordinates of the fused
letter: the other legs have other sorts. Its coaction is `c_0^* (I ⊗ e_(r_o))` beside the wire of the second letter,
a member (Section 15), so the readers on the legs of the cut are actual (`RNatCell.HeadsAtOpened.legActual`), and the
readers of the refined fused letters are actual when those of the fused letters are
(`RNatCell.HeadsAtOpened.refinedReadersActual`, at the readers of the comparison codes
`FrobNewCodes.Placement.refinedReadersActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames.MergedFrame

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} {MF : MergedFrame σ slots k} {Y : Type}
  [Fintype Y] [DecidableEq Y]

/-- **The line reader of a word of distinct sorts at a line of the sort of a position** is the line reader of that
position: the lines of the other positions have other sorts. -/
theorem wordLineReaders_eq_single {w : List σ} {Λ : Fin w.length → Type} {_ : ∀ t, Fintype (Λ t)}
    {img : ∀ t, Fin (slots (w.get t)) → Λ t → Fin k → ℂ} (rd : ∀ t, MF.ReadImg (w.get t) (img t))
    (act : ∀ t, Λ t → Matrix Y Y ℂ) (hw : w.Nodup) (t₀ : Fin w.length) (c : MF.P) (hc : MF.sortP c = w.get t₀) :
    MF.wordLineReaders rd act c = MF.readLineReaders (rd t₀) (act t₀) c := by
  unfold wordLineReaders
  refine Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun x _ =>
    ite_eq_right_iff.mpr fun e => (ht ?_).elim) (fun h => absurd (Finset.mem_univ _) h)
  have h1 : w.get t = w.get t₀ := by rw [← hc, e, (rd t).line_sort]
  exact hw.get_inj_iff.mp h1

variable {l1 l2 : List σ} {A : Fin l1.length → Type} {B : Fin l2.length → Type} [∀ t, Fintype (A t)]
  [∀ t, Fintype (B t)] {fA : ∀ t, Fin (slots (l1.get t)) → A t → Fin k → ℂ}
  {fB : ∀ t, Fin (slots (l2.get t)) → B t → Fin k → ℂ}

/-- **The line reader along a concatenation at a position of the second list** is the line reader there. -/
theorem readLineReaders_append_right {β : Type} (aA : ∀ t, A t → β) (aB : ∀ t, B t → β) (φ : β → Matrix Y Y ℂ)
    (rdA : ∀ t, MF.ReadImg (l1.get t) (fA t)) (rdB : ∀ t, MF.ReadImg (l2.get t) (fB t)) (u : Fin l2.length)
    (c : MF.P) :
    MF.readLineReaders (ReadImg.append rdA rdB (ReaderSystem.rightIdx u))
        (fun x => φ (ReaderSystem.appendAct aA aB (ReaderSystem.rightIdx u) x)) c =
      MF.readLineReaders (rdB u) (fun x => φ (aB u x)) c := by
  unfold readLineReaders
  refine Fintype.sum_equiv (Equiv.cast (ReaderSystem.appendTy_right u)) _ _ fun x => ?_
  rw [ReadImg.append_line_right]
  dsimp only
  rw [ReaderSystem.appendAct_right]
  rfl

/-- **The line reader along a concatenation at a position of the first list** is the line reader there. -/
theorem readLineReaders_append_left {β : Type} (aA : ∀ t, A t → β) (aB : ∀ t, B t → β) (φ : β → Matrix Y Y ℂ)
    (rdA : ∀ t, MF.ReadImg (l1.get t) (fA t)) (rdB : ∀ t, MF.ReadImg (l2.get t) (fB t)) (u : Fin l1.length)
    (c : MF.P) :
    MF.readLineReaders (ReadImg.append rdA rdB (ReaderSystem.leftIdx u))
        (fun x => φ (ReaderSystem.appendAct aA aB (ReaderSystem.leftIdx u) x)) c =
      MF.readLineReaders (rdA u) (fun x => φ (aA u x)) c := by
  unfold readLineReaders
  refine Fintype.sum_equiv (Equiv.cast (ReaderSystem.appendTy_left u)) _ _ fun x => ?_
  rw [ReadImg.append_line_left]
  dsimp only
  rw [ReaderSystem.appendAct_left]
  rfl

end SymPlGH.Evaluation.Frames.MergedFrame

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The line reader of the copy images on a line of their sort** is the matrix of the coordinate of the line. -/
theorem readLineReaders_copyReadImg (s : σ) (φ : (F.code s).H → Matrix Y Y ℂ) (y : (F.code s).H) :
    R.toMergedFrameFull.readLineReaders (R.copyReadImg s) φ (⟨s, y⟩ : F.LineP) = φ y := by
  refine (Finset.sum_eq_single y (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun e => hx (eq_of_heq (Sigma.mk.inj e).2).symm)
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record SymPlGH.Evaluation.Frames.CodeFamily
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp Notation.cw

section Places

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X ((openedNewCodes Dt L).letterSort a))) →
    Matrix (Fin k' × Fin q) (Fin k' × Fin q) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort lrd)
  (sL sR : Bool ⊕ (openedNewCodes Dt L).τ)

/-- **The read images of the place cuts** at the legs `s_L`, `s_R`: the element `h` of the code of a leg is carried by
the line `(s, h)` of the merged frame. -/
def ResolvedChargedData.ExtendedReaders.placeReadImg :
    ∀ t, R'.toMergedFrameFull.ReadImg ([sL, sR].get t) (placeImg (X := X) sL sR t)
  | ⟨0, _⟩ => R'.copyReadImg sL
  | ⟨1, _⟩ => R'.copyReadImg sR
  | ⟨_ + 2, _⟩ =>
    { line := fun h => PEmpty.elim h, line_sort := fun h => PEmpty.elim h, join := fun _ h => PEmpty.elim h }

/-- **The images of the place cuts lie in the field** when the copy images of the codes do. -/
theorem ResolvedChargedData.ExtendedReaders.placeImg_mem
    (hcopy : ∀ s i (x : ((openedNewCodes Dt L).family.code s).H) r,
      R'.copyImage s i x r ∈ X.L.complexEmbedding.range) :
    ∀ t i x r, placeImg (X := X) sL sR t i x r ∈ X.L.complexEmbedding.range
  | ⟨0, _⟩, i, x, r => hcopy _ i x r
  | ⟨1, _⟩, i, x, r => hcopy _ i x r
  | ⟨_ + 2, _⟩, _, x, _ => PEmpty.elim x

/-- **The read images of the place cut of one more sort**: the element `h` of its code is carried by the line
`(s, h)` of the merged frame. -/
def ResolvedChargedData.ExtendedReaders.singleReadImg (s : Bool ⊕ (openedNewCodes Dt L).τ) :
    ∀ t, R'.toMergedFrameFull.ReadImg ([s].get t) (HeadCuts.singleImg (X := X) (s := s) (R'.copyImage s) t)
  | ⟨0, _⟩ => R'.copyReadImg s
  | ⟨_ + 1, h⟩ => absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _)))

/-- **The images of the place cut of one more sort lie in the field** when the copy images of the codes do. -/
theorem ResolvedChargedData.ExtendedReaders.singleImg_mem (s : Bool ⊕ (openedNewCodes Dt L).τ)
    (hcopy : ∀ s i (x : ((openedNewCodes Dt L).family.code s).H) r,
      R'.copyImage s i x r ∈ X.L.complexEmbedding.range) :
    ∀ t i x r, HeadCuts.singleImg (X := X) (s := s) (R'.copyImage s) t i x r ∈ X.L.complexEmbedding.range
  | ⟨0, _⟩, i, x, r => hcopy _ i x r
  | ⟨_ + 1, h⟩, _, _, _ => absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.zero_le _)))

end Places

variable [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

section Heads

variable {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

/-- The read images of the three legs of the head cuts: the two old sorts and the centre. -/
abbrev legsReadImg : ∀ t, R'.toMergedFrameFull.ReadImg
    ((([Sum.inl false, Sum.inl true] : List (Bool ⊕ (openedNewCodes Dt L).τ)) ++
      ([Sum.inr RNatSort.centre] : List (Bool ⊕ (openedNewCodes Dt L).τ))).get t)
    (ReaderSystem.appendImg (placeImg (X := X) (Sum.inl false) (Sum.inl true))
      (HeadCuts.singleImg (X := X) (s := Sum.inr RNatSort.centre) (R'.copyImage (Sum.inr RNatSort.centre))) t) :=
  MergedFrame.ReadImg.append (placeReadImg R' X (Sum.inl false) (Sum.inl true))
    (singleReadImg R' X (Sum.inr RNatSort.centre))

/-- The read images on the legs of the head cuts exist, heterogeneously equal to the read images of the legs at the
copied points. -/
theorem nonempty_readImg (h : cell.HeadsAtOpened rfl R' X E H HL LR) :
    Nonempty {rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((HL.w j).get t) (LR.img j t) //
      HEq rd (fun _ : Fin 2 => legsReadImg (R' := R') (X := X))} := by
  obtain ⟨_, _, _, _, _, _, _, _, hH₀, _, hHL₀, _, hLR₀, _, _, _, _, _, _, _, _, _, _, rfl, hHL, hLR⟩ := h
  obtain rfl := hH₀
  obtain rfl := eq_of_heq hHL₀
  obtain rfl := eq_of_heq hLR₀
  obtain rfl := eq_of_heq hHL
  obtain rfl := eq_of_heq hLR
  exact ⟨⟨fun _ => legsReadImg (R' := R') (X := X), HEq.rfl⟩⟩

/-- **The coordinates on the legs of the head cuts are read by the lines of the merged frame** (Lemma 13.19): the
element `h` of the code of an old sort or of the centre is carried by the line `(s, h)`. -/
def readImg (h : cell.HeadsAtOpened rfl R' X E H HL LR) :
    ∀ j t, R'.toMergedFrameFull.ReadImg ((HL.w j).get t) (LR.img j t) :=
  h.nonempty_readImg.some.1

/-- The chosen read images are heterogeneously equal to the read images of the legs at the copied points. -/
theorem readImg_heq (h : cell.HeadsAtOpened rfl R' X E H HL LR) :
    HEq h.readImg (fun _ : Fin 2 => legsReadImg (R' := R') (X := X)) :=
  h.nonempty_readImg.some.2

/-- The sorts of the legs of the readers and of the head cuts are distinct. -/
theorem nodup (_h : cell.HeadsAtOpened rfl R' X E H HL LR) (j : Fin 2) : ((E.rs j).w ++ HL.w j).Nodup :=
  HL.nodup j

/-- **The images on the legs of the head cuts lie in the field** when the copy images of the codes do. -/
theorem img_mem (h : cell.HeadsAtOpened rfl R' X E H HL LR)
    (hcopy : ∀ s i (x : ((openedNewCodes Dt L).family.code s).H) r,
      R'.copyImage s i x r ∈ X.L.complexEmbedding.range) :
    ∀ j t i x r, LR.img j t i x r ∈ X.L.complexEmbedding.range := by
  obtain ⟨_, _, _, _, _, _, _, _, hH₀, _, hHL₀, _, hLR₀, _, _, _, _, _, _, _, _, _, _, rfl, hHL, hLR⟩ := h
  obtain rfl := hH₀
  obtain rfl := eq_of_heq hHL₀
  obtain rfl := eq_of_heq hLR₀
  obtain rfl := eq_of_heq hHL
  obtain rfl := eq_of_heq hLR
  intro j t i x r
  show ReaderSystem.appendImg (placeImg (X := X) (Sum.inl false) (Sum.inl true))
    (HeadCuts.singleImg (X := X) (s := Sum.inr RNatSort.centre) (R'.copyImage (Sum.inr RNatSort.centre))) t i x r ∈ _
  unfold ReaderSystem.appendImg
  split
  · exact placeImg_mem R' X (Sum.inl false) (Sum.inl true) hcopy _ _ _ r
  · exact singleImg_mem R' X (Sum.inr RNatSort.centre) hcopy _ _ _ r

end RNatCell.HeadsAtOpened

end Heads

section Actual

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ Y.palette.leftOrder} {hr : (Lp).rightOrder ∣ Y.palette.rightOrder}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (Np : (openedNewCodes Dt L).Placement)
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))

section Line

variable (finite : C.HasFiniteRawType)

include finite

/-- **The reader on the line of an old sort at its copied point is actual** (Lemma 15.17): a line reader of
a fused letter whose value on the line `(s_o, y)` is the adjoint slice `(B_(r_o y) ⊗ I)ᴴ` of the head action, read on
the coordinates of the fused letter, is actual at the old sort: its coaction is `c_0^* (I ⊗ e_(r_o))` beside the wire
of the second letter. -/
theorem FrobNewCodes.Placement.headLineActual (E' : X.ExtendedReaders) (a : Fin 2) (o : Bool)
    (M : (openedNewCodes Dt L).family.LineP →
      Matrix (Fin ((X.fusedDatum E').letterDim a)) (Fin ((X.fusedDatum E').letterDim a)) ℂ)
    (hM : ∀ y, M ⟨Sum.inl o, y⟩ = ((placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) o a) y)ᴴ).submatrix
      (X.fusedCoord E' a) (X.fusedCoord E' a)) :
    (Np.familyRanges xfer roots C conj keep).LineActual Cd R' X E' a (Sum.inl o) M := by
  have r := (Lp).currentCodeMapBank_recastCuts (Np.headCoactionAdj xfer roots C conj keep finite o a)
    rfl rfl rfl rfl rfl rfl (X.fusedCoord E' a) ((Equiv.refl _).prodCongr (X.fusedCoord E' a))
    (A' := X.fusedChart E' a)
    (B' := orderedProductChart ((Np.familyRanges xfer roots C conj keep).codeChart (Sum.inl o)) (X.fusedChart E' a))
    (by ext z y; rfl) (by ext z ⟨c, y⟩; rfl)
  unfold CodeRanges.LineActual
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨c, y'⟩ y
  rw [show M ⟨Sum.inl o, (c, y').1⟩ = _ from hM c]
  have key : ∀ {α β : Type} [DecidableEq β] (A : Matrix α α ℂ) (u v : α × β),
      star (A u.1 v.1 * (1 : Matrix β β ℂ) u.2 v.2) = star (A u.1 v.1) * (1 : Matrix β β ℂ) v.2 u.2 := by
    intro α β _ A u v
    rw [star_mul', Matrix.one_apply, Matrix.one_apply]
    by_cases h : u.2 = v.2
    · simp [h]
    · simp [h, Ne.symm h]
  cases o <;>
  exact (key (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a).pass
    (Sum.inl _)) (copiedPt S _) c) (X.fusedCoord E' a y) (X.fusedCoord E' a y')).symm

/-- **A reader at a leg of an old sort is actual** when its value on the lines `(s_o, y)` is the adjoint slice of the
head action. -/
theorem FrobNewCodes.Placement.legActual_of_line (E' : X.ExtendedReaders)
    (rd' : ∀ j t, R'.toMergedFrameFull.ReadImg ((E'.rs j).w.get t) (E'.img j t)) (a : Fin 2)
    (t : Fin (E'.rs a).w.length) (o : Bool) (hsort : (E'.rs a).w.get t = Sum.inl o)
    (hline : ∀ y, X.fusedLineReaders R' E' rd' a ⟨Sum.inl o, y⟩ =
      ((placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) o a) y)ᴴ).submatrix (X.fusedCoord E' a)
        (X.fusedCoord E' a)) :
    (Np.familyRanges xfer roots C conj keep).FusedLegActual Cd R' X E' rd' a t :=
  (Np.familyRanges xfer roots C conj keep).lineActual_sort Cd R' X hsort.symm
    (Np.headLineActual xfer roots C conj keep R' X finite E' a o _ hline)

end Line

/-- The code of the centre, as a sort of the new codes. -/
abbrev centreNew {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} : (openedNewCodes Dt L).τ := RNatSort.centre

/-- **The adjoint of an action of the code of the centre is actual** (Lemma 15.17; a reader and its adjoint are
actual): the coaction of the adjoint slices of the action on the pair word is a member from the pin chart of the pair
to the chart of the placed code of the centre and the pin chart of the pair. -/
def FrobNewCodes.Placement.CentreActualAdj
    (ρZ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ) : Prop :=
  ∀ j, (fun (cy : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
        (placeSlice (ρZ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
    (Fin.append (shores (Np.amb (centreNew (L := L)))) (shores (cw (chargedPair period j))))
    (currents (cw (chargedPair period j)))
    (Fin.append (currents (Np.amb (centreNew (L := L))))
      (currents (cw (chargedPair period j))))
    (pairPinChart D period j)
    (orderedProductChart (Np.ambChart (centreNew (L := L)) *
      Np.emb (centreNew (L := L))) (pairPinChart D period j))

/-- **The reader on the line of the centre is actual** (Lemma 15.17): a line reader of a fused letter whose value on
the line `(s_Z, y)` is the adjoint slice of an action of the code of the centre with actual adjoint coaction, read on
the coordinates of the fused letter, is actual at the centre. -/
theorem FrobNewCodes.Placement.centreLineActual (E' : X.ExtendedReaders) (a : Fin 2)
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hZ : Np.CentreActualAdj ρZ)
    (M : (openedNewCodes Dt L).family.LineP →
      Matrix (Fin ((X.fusedDatum E').letterDim a)) (Fin ((X.fusedDatum E').letterDim a)) ℂ)
    (hM : ∀ y, M ⟨Sum.inr RNatSort.centre, y⟩ = ((placeSlice (ρZ a) y)ᴴ).submatrix (X.fusedCoord E' a)
      (X.fusedCoord E' a)) :
    (Np.familyRanges xfer roots C conj keep).LineActual Cd R' X E' a (Sum.inr RNatSort.centre) M := by
  have r := (Lp).currentCodeMapBank_recastCuts (hZ a) rfl rfl rfl rfl rfl rfl
    (X.fusedCoord E' a) ((Equiv.refl _).prodCongr (X.fusedCoord E' a))
    (A' := X.fusedChart E' a)
    (B' := orderedProductChart (Np.ambChart (centreNew (L := L)) *
      Np.emb (centreNew (L := L))) (X.fusedChart E' a))
    (by ext z y; rfl) (by ext z ⟨c, y⟩; rfl)
  unfold CodeRanges.LineActual
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨c, y'⟩ y
  exact (congrFun (congrFun (hM c) y') y).symm

/-- **A reader at a leg of the centre is actual** when its value on the lines `(s_Z, y)` is the adjoint slice of an
action of the code of the centre with actual adjoint coaction. -/
theorem FrobNewCodes.Placement.legActual_of_centreLine (E' : X.ExtendedReaders)
    (rd' : ∀ j t, R'.toMergedFrameFull.ReadImg ((E'.rs j).w.get t) (E'.img j t)) (a : Fin 2)
    (t : Fin (E'.rs a).w.length) (hsort : (E'.rs a).w.get t = Sum.inr RNatSort.centre)
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hZ : Np.CentreActualAdj ρZ)
    (hline : ∀ y, X.fusedLineReaders R' E' rd' a ⟨Sum.inr RNatSort.centre, y⟩ =
      ((placeSlice (ρZ a) y)ᴴ).submatrix (X.fusedCoord E' a) (X.fusedCoord E' a)) :
    (Np.familyRanges xfer roots C conj keep).FusedLegActual Cd R' X E' rd' a t :=
  (Np.familyRanges xfer roots C conj keep).lineActual_sort Cd R' X hsort.symm
    (Np.centreLineActual xfer roots C conj keep R' X E' a ρZ hZ _ hline)

variable {finite : C.HasFiniteRawType} {cell : RNatCell S C finite} {E : X.ExtendedReaders} {H : E.HeadCuts}
  {HL : H.Legs} {LR : H.LegReads HL}

/-- **The readers on the legs of the head cuts are actual** (Lemma 15.17) at the placement of the cell:
on the line `(s_o, y)` of the leg of an old sort, the reader of a refined fused letter is the adjoint slice of the
head
action, and on the line `(s_Z, y)` of the leg of the centre the adjoint slice of the action of the centre (the other
legs have other sorts), both actual. -/
theorem RNatCell.HeadsAtOpened.legActual (hHA : cell.HeadsAtOpened rfl R' X E H HL LR)
    (hNp : Np = cellPlacement cell Dt L)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t)) (a : Fin 2) (t : Fin (HL.w a).length) :
    (Np.familyRanges xfer roots C conj keep).FusedLegActual Cd R' X (H.refinedExtended HL LR)
      (ResolvedChargedData.refinedReadImg R' X LR rd hHA.readImg) a (ReaderSystem.rightIdx t) := by
  have hs := hHA.readImg_heq
  generalize hHA.readImg = rdL at hs ⊢
  obtain ⟨_, _, _, _, _, _, _, _, hH₀, _, hHL₀, _, hLR₀, ρZ, _, _, _, _, _, _, _, hnodupZ, hactZ, rfl, hHL, hLR⟩ := hHA
  obtain rfl := hH₀
  obtain rfl := eq_of_heq hHL₀
  obtain rfl := eq_of_heq hLR₀
  obtain rfl := eq_of_heq hHL
  obtain rfl := eq_of_heq hLR
  obtain rfl := eq_of_heq hs
  have hZ : Np.CentreActualAdj ρZ := by
    subst hNp
    exact fun j => hactZ j
  rcases t with ⟨_ | _ | _ | n, ht⟩
  · refine Np.legActual_of_line xfer roots C conj keep R' X finite _ _ a _ false (ReaderSystem.get_rightIdx _)
      fun y => ?_
    unfold ResolvedChargedData.fusedLineReaders
    dsimp only
    refine (MergedFrame.wordLineReaders_eq_single _ _ (hnodupZ a) (ReaderSystem.rightIdx ⟨0, ht⟩) _
      (by rw [ReaderSystem.get_rightIdx]; rfl)).trans ?_
    refine (MergedFrame.readLineReaders_append_right _ _
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a)) (rd a) _ _ _).trans ?_
    refine (MergedFrame.readLineReaders_append_left (MF := R'.toMergedFrameFull)
      (placeAct (X := X) (Sum.inl false) (Sum.inl true) (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j) a)
      (fun (_ : Fin ([Sum.inr RNatSort.centre] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length) h =>
        (placeSlice (ρZ a) h)ᴴ)
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a))
      (placeReadImg R' X (Sum.inl false) (Sum.inl true)) (singleReadImg R' X (Sum.inr RNatSort.centre))
      (⟨0, Nat.zero_lt_two⟩ : Fin ([Sum.inl false, Sum.inl true] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length)
      _).trans ?_
    exact R'.readLineReaders_copyReadImg _ _ y
  · refine Np.legActual_of_line xfer roots C conj keep R' X finite _ _ a _ true (ReaderSystem.get_rightIdx _)
      fun y => ?_
    unfold ResolvedChargedData.fusedLineReaders
    dsimp only
    refine (MergedFrame.wordLineReaders_eq_single _ _ (hnodupZ a) (ReaderSystem.rightIdx ⟨1, ht⟩) _
      (by rw [ReaderSystem.get_rightIdx]; rfl)).trans ?_
    refine (MergedFrame.readLineReaders_append_right _ _
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a)) (rd a) _ _ _).trans ?_
    refine (MergedFrame.readLineReaders_append_left (MF := R'.toMergedFrameFull)
      (placeAct (X := X) (Sum.inl false) (Sum.inl true) (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j) a)
      (fun (_ : Fin ([Sum.inr RNatSort.centre] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length) h =>
        (placeSlice (ρZ a) h)ᴴ)
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a))
      (placeReadImg R' X (Sum.inl false) (Sum.inl true)) (singleReadImg R' X (Sum.inr RNatSort.centre))
      (⟨1, Nat.one_lt_two⟩ : Fin ([Sum.inl false, Sum.inl true] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length)
      _).trans ?_
    exact R'.readLineReaders_copyReadImg _ _ y
  · refine Np.legActual_of_centreLine xfer roots C conj keep R' X _ _ a _
      (ReaderSystem.get_rightIdx _) ρZ hZ fun y => ?_
    unfold ResolvedChargedData.fusedLineReaders
    dsimp only
    refine (MergedFrame.wordLineReaders_eq_single _ _ (hnodupZ a) (ReaderSystem.rightIdx ⟨2, ht⟩) _
      (by rw [ReaderSystem.get_rightIdx]; rfl)).trans ?_
    refine (MergedFrame.readLineReaders_append_right _ _
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a)) (rd a) _ _ _).trans ?_
    refine (MergedFrame.readLineReaders_append_right (MF := R'.toMergedFrameFull)
      (placeAct (X := X) (Sum.inl false) (Sum.inl true) (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j) a)
      (fun (_ : Fin ([Sum.inr RNatSort.centre] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length) h =>
        (placeSlice (ρZ a) h)ᴴ)
      (fun M : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ =>
        M.submatrix (X.fusedCoord E a) (X.fusedCoord E a))
      (placeReadImg R' X (Sum.inl false) (Sum.inl true)) (singleReadImg R' X (Sum.inr RNatSort.centre))
      (⟨0, Nat.zero_lt_one⟩ : Fin ([Sum.inr RNatSort.centre] : List (Bool ⊕ (openedNewCodes Dt L).τ)).length)
      _).trans ?_
    exact R'.readLineReaders_copyReadImg _ _ y
  · exact absurd (show n + 3 < 3 from ht) (by omega)

/-- **The readers of the refined fused letters at the head cuts are actual** (Lemma 15.17) at the placement of the
cell, when those of the fused letters are. -/
theorem RNatCell.HeadsAtOpened.refinedReadersActual (hHA : cell.HeadsAtOpened rfl R' X E H HL LR)
    (hNp : Np = cellPlacement cell Dt L)
    (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
    (hδ₀ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd) :
    (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (H.refinedExtended HL LR)
      (ResolvedChargedData.refinedReadImg R' X LR rd hHA.readImg) :=
  (Np.familyRanges xfer roots C conj keep).fusedReadersActual_refined Cd R' X LR rd hHA.readImg HL.nodup hδ₀
    (hHA.legActual Np xfer roots C conj keep R' X hNp rd)

/-- **The readers of the refined fused letters at the readers of the comparison codes are actual** (Lemma 15.17):
at the head cuts of the readers of the action `J`, from the actuality of the adjoint of the action of `J`
(`jReadersActual`) and of the readers on the legs of the cut, at the placement of the cell. -/
theorem FrobNewCodes.Placement.refinedReadersActual (J : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J))
    (hactAdj : Np.JActualAdj J) {H : (X.extendedReadersOfOpened J hmem hright).HeadCuts} {HL : H.Legs}
    {LR : H.LegReads HL} (hHA : cell.HeadsAtOpened rfl R' X (X.extendedReadersOfOpened J hmem hright) H HL LR)
    (hNp : Np = cellPlacement cell Dt L) :
    (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (H.refinedExtended HL LR)
      (ResolvedChargedData.refinedReadImg R' X LR (jReadImg R') hHA.readImg) :=
  hHA.refinedReadersActual Np xfer roots C conj keep R' X hNp (jReadImg R')
    (Np.jReadersActual R' X J hmem hright xfer roots C conj keep hactAdj)

end Actual

end SymPlGH.Evaluation.Odd.Record
