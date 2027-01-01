module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberWordPassage
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotRdHolds

/-!
# The labelled reader of a letter, as a member

Lemma 13.19 (the coaction of a reader puts the point of the letter on a new leg), Section 15 (the reader `ρ_c`
of a letter at the point `c`), Lemma 15.19.

At a placement of a member frame, a coaction `δ` of the lines of a sort on a word (from the word to the lines beside
the word) that is a member gives a member from a reference with its block beside the word to the reference with one
more line beside the word (`LinePlacement.blockCoact_mem`): the frame and the lines pass, the new line is the line of
`δ`. For a letter `a` of the member frame of a merged frame, with its coaction `δ_a (c, y') y = ρ_c y' y` a member at
the letter chart, this is the labelled reader `mergedRdPB` (`LinePlacement.placement_rd`), the field `rd` of the
members at the placement. At the placement of a code family it is `slotRdPB` (`SlotPlacementData.placement_rd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Fine
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace LineCoords

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} (Lc : LineCoords D sortP) (T : Type) [Fintype T] [DecidableEq T]

/-- **A coaction on a block**: the frame and the lines pass, the last line of the new block is read by `δ`. -/
def blockCoactMat {Y : Type} {p : ℕ} (τ' : Fin (p + 1) → D.sorts) (δ : Matrix (Lc.LineX (τ' (Fin.last p)) × Y) Y ℂ) :
    Matrix (Fin (Fintype.card (SlotPB D sortP (T := T) τ')) × Y)
      (Fin (Fintype.card (SlotPB D sortP (T := T) (Fin.init τ'))) × Y) ℂ :=
  fun a b => if (slotPB D sortP τ' a.1).1 = (slotPB D sortP (Fin.init τ') b.1).1 ∧
      (slotPB D sortP (Fin.init τ') b.1).2.1 = Fin.init (slotPB D sortP τ' a.1).2.1 then
    δ (Lc.pointsLines τ' (slotPB D sortP τ' a.1).2 (Fin.last p), a.2) b.2 else 0

end LineCoords

section Blocks

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr}

/-- **A member out of a reference beside a word is a member out of the reference of equal sorts beside the word**,
reindexed by the coordinates. -/
theorem lineBankMem_resource_tensor {Z Y : Word (BlockLetter D.sorts D.letters)} {p : ℕ} {τ₁ τ₂ : Fin p → D.sorts}
    (h : τ₁ = τ₂) (pl : BankLetters (lineDimAlphabet D sortP T) Rp)
    {M : Mat (lineDim D sortP T) (.tensor (.letter (.inl ⟨p, τ₁⟩)) Z) Y}
    (hM : lineBankMem D sortP T pl (.tensor (.letter (.inl ⟨p, τ₁⟩)) Z) Y M) :
    lineBankMem D sortP T pl (.tensor (.letter (.inl ⟨p, τ₂⟩)) Z) Y
      (M.submatrix id (Prod.map (lineBlockCongr D sortP T h).symm id)) := by
  subst h
  rw [lineBlockCongr_rfl]
  exact hM

end Blocks

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {P : Type} [Fintype P] [DecidableEq P]
  {sortP : P → D.sorts} {T : Type} [Fintype T] [DecidableEq T] {qP : ℕ} {Pr : Presentation qP qP}
  {Rp : ResiduePalette Pr} (Lp : LinePlacement D sortP T (Rp := Rp)) {Y : Type} [Fintype Y] [DecidableEq Y]
  {Yw : Word (Letter Rp)} {χY : Matrix (Fin (len Yw) → Fin qP ⊕ Fin qP) Y ℂ}

/-- **A coaction on a block is a member** when the coaction is a member at the line chart beside the chart of the
word. -/
theorem blockCoact_mem {p : ℕ} (τ' : Fin (p + 1) → D.sorts) (δ : Matrix (Lp.LineX (τ' (Fin.last p)) × Y) Y ℂ)
    (hδ : δ ∈ Rp.currentCodeMapBank (shores Yw) (Fin.append (shores (Lp.lineWord (τ' (Fin.last p)))) (shores Yw))
      (currents Yw) (Fin.append (currents (Lp.lineWord (τ' (Fin.last p)))) (currents Yw)) χY
      (orderedProductChart (Lp.lineChart (τ' (Fin.last p))) χY)) :
    Lp.blockCoactMat T τ' δ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (Lp.blockWord (Fin.init τ'))) (shores Yw))
      (Fin.append (shores (Lp.blockWord τ')) (shores Yw))
      (Fin.append (currents (Lp.blockWord (Fin.init τ'))) (currents Yw))
      (Fin.append (currents (Lp.blockWord τ')) (currents Yw))
      (orderedProductChart (Lp.blockChart (Fin.init τ')) χY) (orderedProductChart (Lp.blockChart τ') χY) := by
  have N1 := Rp.currentCodeMapBank_assocOutputLeft
    (Rp.currentCodeMapBank_parallel (Lp.linesChart_wire (Fin.init τ')) hδ)
  have K := Rp.currentCodeMapBank_assocOutputLeft (Rp.currentCodeMapBank_assocInputLeft
    (Rp.currentCodeMapBank_parallel Lp.frame_wire N1))
  have r := Rp.currentCodeMapBank_recastCuts
    (u' := Fin.append (shores (Lp.blockWord (Fin.init τ'))) (shores Yw))
    (v' := Fin.append (shores (Lp.blockWord τ')) (shores Yw))
    (p' := Fin.append (currents (Lp.blockWord (Fin.init τ'))) (currents Yw))
    (q' := Fin.append (currents (Lp.blockWord τ')) (currents Yw))
    (A' := orderedProductChart (Lp.blockChart (Fin.init τ')) χY)
    (B' := orderedProductChart (Lp.blockChart τ') χY) K rfl rfl
    (congrArg (fun w => Fin.append w (shores Yw)) (shores_tensor _ _).symm)
    (congrArg (fun w => Fin.append w (shores Yw))
      ((congrArg (Fin.append (shores Lp.frameWord))
        (shores_tensor (Lp.linesWord (Fin.init τ')) (Lp.lineWord (τ' (Fin.last p)))).symm).trans
        (shores_tensor Lp.frameWord (.tensor (Lp.linesWord (Fin.init τ')) (Lp.lineWord (τ' (Fin.last p))))).symm))
    (congrArg (fun w => Fin.append w (currents Yw)) (currents_tensor _ _).symm)
    (congrArg (fun w => Fin.append w (currents Yw))
      ((congrArg (Fin.append (currents Lp.frameWord))
        (currents_tensor (Lp.linesWord (Fin.init τ')) (Lp.lineWord (τ' (Fin.last p)))).symm).trans
        (currents_tensor Lp.frameWord (.tensor (Lp.linesWord (Fin.init τ')) (Lp.lineWord (τ' (Fin.last p))))).symm))
    ((Lp.blockEquiv (Fin.init τ')).prodCongr (Equiv.refl Y))
    (((Lp.blockEquiv τ').trans ((Equiv.refl _).prodCongr (Lp.snocLines τ'))).prodCongr (Equiv.refl Y))
    (by ext z x; rfl) (by ext z x; rfl)
  refine (congrArg (· ∈ _) ?_).mpr r
  ext ⟨i, y'⟩ ⟨j, y⟩
  simp only [LineCoords.blockCoactMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.trans_apply, Equiv.refl_apply,
    Matrix.one_apply, id, blockEquiv_fst, blockEquiv_snd, LineCoords.snocLines_fst, LineCoords.snocLines_snd]
  by_cases h1 : (slotPB D sortP τ' i).1 = (slotPB D sortP (Fin.init τ') j).1
  · by_cases h2 : (slotPB D sortP (Fin.init τ') j).2.1 = Fin.init (slotPB D sortP τ' i).2.1
    · have h2' := ((Lp.init_pointsLines_iff τ' _ _).mp h2).symm
      simp [h1, h2, h2']
    · have h2' : ¬ Fin.init (Lp.pointsLines τ' (slotPB D sortP τ' i).2) =
          Lp.pointsLines (Fin.init τ') (slotPB D sortP (Fin.init τ') j).2 :=
        fun e => h2 ((Lp.init_pointsLines_iff τ' _ _).mpr e.symm)
      simp only [h1, h2, and_false, ite_false, ite_true, one_mul]
      split_ifs with h3
      · exact absurd h3 h2'
      · rw [zero_mul]
  · simp [h1]

end LinePlacement

namespace LinePlacement

variable {L : ExactFieldPresentation} {D : RecordDatum L} {slots : D.sorts → ℕ}
  (MF : MergedFrame D.sorts slots D.rdim) (slotOf : Fin D.slotWidth → MF.Q)
  (typed : ∀ s v, v ∈ slotLegs D s → MF.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D MF.sortP (T := MF.T) x.2)) D.letterDim) X' Y' → Prop)
  {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} (Lp : LinePlacement D MF.sortP MF.T (Rp := Rp))
  (a : Fin D.letters) (ρa : MF.P → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)
  (hδ : (fun (cy : Lp.LineX (D.letterSort a) × Fin (D.letterDim a)) y => ρa (Lp.linePt cy.1) cy.2 y) ∈
    Rp.currentCodeMapBank (shores (Lp.letterWord a))
      (Fin.append (shores (Lp.lineWord (D.letterSort a))) (shores (Lp.letterWord a))) (currents (Lp.letterWord a))
      (Fin.append (currents (Lp.lineWord (D.letterSort a))) (currents (Lp.letterWord a))) (Lp.letterChart a)
      (orderedProductChart (Lp.lineChart (D.letterSort a)) (Lp.letterChart a)))

local notation "MMF" => mergedMemberFrame D MF slotOf typed hslot Mem

end LinePlacement

/-! ## The reader at the placement of a code family -/

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  (sort : Fin (n + 2) → D.sorts) {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  (S : SlotPlacementData D F (Rp := Rp))

/-- **A coaction on a block**: the frame and the lines pass, the last point of the new block is read by `δ`. -/
def blockCoactMat {Y : Type} {p : ℕ} (τ' : Fin (p + 1) → D.sorts) (δ : Matrix (F.X (τ' (Fin.last p)) × Y) Y ℂ) :
    Matrix (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) τ')) × Y)
      (Fin (Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) (Fin.init τ'))) × Y) ℂ :=
  fun a b => if (slotPB D (Sigma.fst : F.Pt → D.sorts) τ' a.1).1 =
      (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.init τ') b.1).1 ∧
      (slotPB D (Sigma.fst : F.Pt → D.sorts) (Fin.init τ') b.1).2.1 =
        Fin.init (slotPB D (Sigma.fst : F.Pt → D.sorts) τ' a.1).2.1 then
    δ (typedPointsEquiv D F τ' (slotPB D (Sigma.fst : F.Pt → D.sorts) τ' a.1).2 (Fin.last p), a.2) b.2 else 0

namespace SlotPlacementData

variable {Y : Type} [Fintype Y] [DecidableEq Y] {Yw : Word (Letter Rp)}
  {χY : Matrix (Fin (len Yw) → Fin qP ⊕ Fin qP) Y ℂ}

/-- **A coaction on a block is a member** when the coaction is a member at the code chart beside the chart of the
word. -/
theorem blockCoact_mem {p : ℕ} (τ' : Fin (p + 1) → D.sorts) (δ : Matrix (F.X (τ' (Fin.last p)) × Y) Y ℂ)
    (hδ : δ ∈ Rp.currentCodeMapBank (shores Yw) (Fin.append (shores (S.codeWord (τ' (Fin.last p)))) (shores Yw))
      (currents Yw) (Fin.append (currents (S.codeWord (τ' (Fin.last p)))) (currents Yw)) χY
      (orderedProductChart (S.codeChart (τ' (Fin.last p))) χY)) :
    blockCoactMat sort τ' δ ∈ Rp.currentCodeMapBank
      (Fin.append (shores (S.blockWord sort (Fin.init τ'))) (shores Yw))
      (Fin.append (shores (S.blockWord sort τ')) (shores Yw))
      (Fin.append (currents (S.blockWord sort (Fin.init τ'))) (currents Yw))
      (Fin.append (currents (S.blockWord sort τ')) (currents Yw))
      (orderedProductChart (S.blockChart sort (Fin.init τ')) χY) (orderedProductChart (S.blockChart sort τ') χY) :=
  (S.toLine sort).blockCoact_mem τ' δ hδ

end SlotPlacementData

variable (R : F.SlotResolution sort D.rdim)
  (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s)) (slotOf : Fin D.slotWidth → Fin (n + 2))
  (typed : ∀ s v, v ∈ slotLegs D s → sort (slotOf v) = s) (hslot : Function.Injective slotOf)
  (Mem : ∀ X' Y' : Word (BlockLetter D.sorts D.letters),
    Mat (blockLetterDim (fun x => Fintype.card (SlotPB D (Sigma.fst : F.Pt → D.sorts) (T := F.Tup sort) x.2))
      D.letterDim) X' Y' → Prop)
  (a : Fin D.letters) (ρa : F.Pt → Matrix (Fin (D.letterDim a)) (Fin (D.letterDim a)) ℂ)

local notation "MF" => resMemberFrame D F R full slotOf typed hslot Mem

namespace SlotPlacementData

end SlotPlacementData

end SymPlGH.Evaluation.Odd.Record
