module

public import SymPlGH.Paper.Section14PlusDetachedTopParts
public import SymPlGH.Paper.Section14PlusDiscFamilyEntFront
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCrossTab

/-! # Output words and unmarked colour identities of detached trees -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {s b : Bool} {Y : List (ℕ × Bool)} {incl one tm two : CExpr P.R.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws

private theorem entDet_col (Cat : PlusCatalogue P) (ws : WordProgram) (s b : Bool) :
    portWordAt 𝐖 (Cat.colourPort ws s b) = [Cat.colourLetter s b] := by
  simp [PlusCatalogue.colourPort, portWordAt, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s b)]

private theorem entDet_crossIn (hps : ∀ q ∈ Y, q.1 < Cat.n1 ws) :
    inLettersC P.X 𝐖 (Cat.crossLeftRev ws s b Y) =
      (Cat.pws ws Y.reverse).map P.X.letterOf ++ [P.X.letterOf (Cat.colourLetter s b)] := by
  cases Y with
  | nil =>
    simp [PlusCatalogue.crossLeftRev, inLettersC, entDet_col, PlusCatalogue.pws]
  | cons q Y =>
    have hq := hps q (by simp)
    have he : portWordAt 𝐖 (Cat.catAddr ws q.1 q.2 s b true, false) =
        portWordAt 𝐖 q ++ [Cat.colourLetter s b] := by
      change (𝐖).word _ = _
      rw [Cat.word_catAddr ws q.1 hq, ite_eq_left rfl, word_portNode hq]
    rw [PlusCatalogue.crossLeftRev, inLettersC, inLettersC, (rot_idPorts_letters Cat ws _).1,
      PlusCatalogue.crossLeft1, PlusCatalogue.crossProgram, inLettersC, he]
    simp [PlusCatalogue.pws]

/-- Cancel the unchanged colour identities at the seam immediately
before the crossing to read the output word of the subtree. -/
theorem entDetOut
    (ht : LetTyped P.X 𝐖 (detachedE Cat ws s Y incl one tm two))
    (hps : ∀ q ∈ Y.reverse, q.1 < Cat.n1 ws) :
    outLettersC P.X 𝐖 tm = (Cat.pws ws Y).map P.X.letterOf := by
  have he := ht.2.1.2.2
  simp only [outLettersC, inLettersC, PlusCatalogue.crossLeft, entDet_crossIn hps,
    List.reverse_reverse, entDet_col, List.map_cons, List.map_nil] at he
  exact List.append_cancel_right (List.append_cancel_left he)

variable {K : RecordKit} {r : Record}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {cands : Bool → List Letter}
  {ext : ExtLetterEs} {extMap : ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ → Option (ℕ × ℕ)}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {U : ℕ × ℕ → Prop} {Δr : Disc Letter (Section14Composite.Piece P)} {o : ℕ} {l : H}

/-- The colour identity has no other letter to check. -/
theorem entDetNoId (hu : ¬ U (o,0)) :
    Record.EntSim Cat K r leg cands ext extMap T (inPC T P.X (Cat.plusProgram r.program))
      (outPC T P.X (Cat.plusProgram r.program)) P.X U Δr
      (.identity (Cat.colourPort r.program s b)) o l := by
  intro x a hx he
  obtain ⟨j, hj, -⟩ := idPorts_entry Cat r.program (ps := [Cat.colourPort r.program s b]) he
  simp only [PlusCatalogue.idPorts, runTgt, entDet_col, List.length_singleton] at hj
  obtain ⟨hlt, rfl⟩ := lettersAt_place hj
  obtain rfl : j = 0 := by omega
  exact (hu hx).elim


end SymPlGH.Paper.Section14Record
