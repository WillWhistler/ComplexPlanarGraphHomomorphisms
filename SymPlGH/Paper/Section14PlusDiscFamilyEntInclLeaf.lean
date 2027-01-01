module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks

/-! # Typed entries at a rotation inclusion and its adjoint -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {sp : RotSide P} {M o i v : ℕ} {ρ l : H} {c : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0
local notation "𝐈" w:arg => Cat.idPorts ws (Section14Composite.leafPorts Cat ws w)

/-- The reader of the inclusion places the dual bank letter at its output. -/
theorem entInclLeaf (h : EntBankLaws Cat T) (hM : Cat.bank M) (hf : RotInclForm Cat ws sp)
    (hs : sp.incl.src = [(M,true)]) (hp : PosAtL 𝐨 ρ c sp.incl.expr o i v l) :
    𝐄 (o,1) (T.lo l (P.X.letterOf (M,true))) := by
  obtain ⟨a, k, ha, he⟩ := hf
  have hay : a = (M,true) := (List.cons.inj (ha.symm.trans hs)).1
  subst a
  rw [he] at hp
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hp.compL)
  apply leafEntry_tgt (fun _ => rfl) l _ o 0
  · rfl
  · simp [outLettersC, portWordAt, Cat.word_emptyAddr ws, h.sigma_neg hM,
      permLift, LiftedLetters.word]

/-- The output of the adjoint is the identity at its fifth leaf. -/
theorem entAdjLeaf (h : EntBankLaws Cat T) (hM : Cat.bank M) (hf : RotAdjForm Cat ws sp)
    (hs : sp.adj.tgt = [(M,true)]) (hp : PosAtL 𝐨 ρ c sp.adj.expr o i v l) :
    𝐄 (o+4,0) (T.lo l (P.X.letterOf (M,true))) := by
  have hm : (M,true) ∈ Cat.letters := Cat.letters_dual _ (h.bank _ hM)
  obtain ⟨a, k, ha, he⟩ := hf
  have hay : a = (M,true) := (List.cons.inj (ha.symm.trans hs)).1
  subst a
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hp)
  apply leafEntry_tgt (fun _ => rfl) l _ o 0
  · simp [he, runTgt, leafCount, lettersAt, portWordAt, Cat.word_leafAddr ws _ hm,
      Cat.word_emptyAddr ws]
  · simp [he, outLettersC, portWordAt, Cat.word_leafAddr ws _ hm, Cat.word_emptyAddr ws,
      h.sigma_neg hM, permLift, LiftedLetters.word]

theorem entOut_sideColours (ws : WordProgram)
    (hσc : ∀ s b, T.σ (P.X.letterOf (Cat.colourLetter s b)) = 1) (oL : Option (RotSide P)) :
    𝐨 (𝐈 (rotSideColours Cat oL)) = 1 := by
  rw [rotOut_id T P.X (show Cat.Listed (rotSideColours Cat oL) by
    cases oL <;> simp [rotSideColours, colourPair])]
  cases oL <;> simp [rotSideColours, colourPair, hσc]

theorem entOut_bank (ws : WordProgram) (h : EntBankLaws Cat T) (hM : Cat.bank M) :
    𝐨 (𝐈 [(M,true)]) = 1 := by
  have hm : (M,true) ∈ Cat.letters := Cat.letters_dual _ (h.bank _ hM)
  rw [rotOut_id T P.X (show Cat.Listed [(M,true)] by simp [hm])]
  simp [h.sigma_neg hM]


end SymPlGH.Paper.Section14Record
