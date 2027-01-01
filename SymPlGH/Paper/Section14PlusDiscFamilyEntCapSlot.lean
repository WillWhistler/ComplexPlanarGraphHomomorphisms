module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandCap
public import SymPlGH.Paper.Section14PlusDiscFamilyBandFront
public import SymPlGH.Paper.Section14PlusDiscFamilyEntTarget
public import SymPlGH.Paper.Section14PlusDiscFamilyRotPortWords

/-! # The letter read at one cap of the flattened pairing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {c : CExpr P.R.signature} {ρ l : H} {o i v j : ℕ} {w : Word} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐪" => Section14Composite.leafPorts Cat ws w

/-- The right lift at a single cap is the lift past the remaining letters. -/
theorem capSlotLift_leafPorts (T : LiftedLetters RT P.R.letters H) (ws : WordProgram)
    (hw : Cat.Listed w) (l : H) (j : ℕ) :
    capSlotLift Cat ws 𝐨 l 𝐪 j = leftLift T.σ ((w.drop (j + 1)).map P.X.letterOf) l := by
  have hd : Cat.Listed (w.drop (j + 1)) := fun x hx => hw x (List.mem_of_mem_drop hx)
  have hq : Cat.pws ws (𝐪.drop (j + 1)) = w.drop (j + 1) := by
    simp only [Section14Composite.leafPorts, ← List.map_drop]
    exact pws_leafPorts _ hd
  rw [capSlotLift]
  split
  · rename_i he
    rw [he] at hq
    rw [← hq]
    simp [PlusCatalogue.pws]
  · rw [outPC, (rot_idPorts_letters Cat ws _).2, hq]
    rfl

/-- In the source of the primitive cap, the second letter is the original
letter with the lift through the suffix starting at that letter. -/
theorem capSlot_entry (hw : Cat.Listed w)
    (hp : PosAtL 𝐨 ρ c (Cat.capPorts ws 𝐪) o i v l)
    (ha : (T.word (w.map P.X.letterOf) (leftLift T.σ (w.map P.X.letterOf) l))[j]? = some a) :
    LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0 (o + capSlotBase Cat ws 𝐪 j, 0) a := by
  have hj : j < w.length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  have ht : j < 𝐪.length := by simpa only [Section14Composite.leafPorts, List.length_map] using hj
  obtain ⟨_, hc⟩ := hp.bandCap j ht
  have hwj : portWordAt 𝐖 𝐪[j] = [w[j]] := by
    simp [Section14Composite.leafPorts, portWordAt, Cat.word_leafAddr ws _ (hw _ (List.getElem_mem hj))]
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hc)
  refine ⟨_, List.mem_singleton_self _, 1, .inl ⟨?_, ?_⟩⟩
  · simp [runSrc, hwj, lettersAt]
  · have hletter := band_word_get T P.X.letterOf [dualLetter w[j], w[j]]
        (capSlotLift Cat ws 𝐨 l 𝐪 j) (i := 1) (x := w[j]) rfl
    rw [band_word_get T P.X.letterOf w l (List.getElem?_eq_getElem hj),
      List.drop_eq_getElem_cons hj, List.map_cons] at ha
    have hl : leftLift T.σ (P.X.letterOf w[j] :: (w.drop (j+1)).map P.X.letterOf) l =
        leftLift T.σ [P.X.letterOf w[j]] (capSlotLift Cat ws 𝐨 l 𝐪 j) := by
      rw [capSlotLift_leafPorts T ws hw, ← leftLift_append]
      rfl
    rw [hl] at ha
    simp only [inPC, inLettersC, hwj]
    exact hletter.trans ha


end SymPlGH.Paper.Section14Record
