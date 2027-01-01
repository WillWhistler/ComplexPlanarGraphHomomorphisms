module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntTarget
public import SymPlGH.Paper.Section14PlusDiscFamilyEntCup
public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! # Typed letters at the individual cup leaves of a rotation wrap -/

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
  (hσ : ∀ y : Letter, T.σ (P.X.letterOf (dualLetter y)) = (T.σ (P.X.letterOf y))⁻¹)
  (hdualL : ∀ (m : H) (y : Letter),
    T.lo (T.σ (P.X.letterOf y) * m) (P.X.letterOf (dualLetter y)) = RT.dual (T.lo m (P.X.letterOf y)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐂" w:arg => Cat.cupPorts ws (Section14Composite.leafPorts Cat ws w)
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0
local notation "𝐩" y:arg => (Cat.leafAddr ws y, false)

include hσ

/-- Descending one level of the nested cups advances the right lift by the
current letter. Two leaves are skipped, the cup and its left identity. -/
private theorem cupSlot_at (hw : Cat.Listed w)
    (hp : PosAtL 𝐨 ρ c (𝐂 w) o i v l)
    (ha : (T.word (w.map P.X.letterOf) l)[j]? = some a) :
    ∃ (x : Letter) (m : H) (t b : ℕ), x ∈ Cat.letters ∧
      PosAtL 𝐨 ρ c (.cup (𝐩 x)) (o + 2*j) t b m ∧ T.lo m (P.X.letterOf x) = a := by
  induction w generalizing l o i v j with
  | nil => simp [LiftedLetters.word] at ha
  | cons y w ih =>
    have hy : y ∈ Cat.letters := hw y (by simp)
    cases j with
    | zero =>
      simp only [List.map_cons, LiftedLetters.word, List.getElem?_cons_zero, Option.some.injEq] at ha
      cases w with
      | nil => exact ⟨y, l, _, _, hy, hp, ha⟩
      | cons z w => exact ⟨y, l, _, _, hy, hp.compL, ha⟩
    | succ j =>
      simp only [List.map_cons, LiftedLetters.word, List.getElem?_cons_succ] at ha
      cases w with
      | nil => simp [LiftedLetters.word] at ha
      | cons z w =>
        have hf : permLift (𝐨 (.identity (Cat.leafAddr ws y, true))) l = T.σ (P.X.letterOf y) * l := by
          simp [outPC, outLettersC, portWordAt, Cat.word_leafAddr ws y hy, WordNode.dualWord,
            wordPerm_cons, permLift, hσ]
        simp only [Section14Composite.leafPorts, List.map_cons, PlusCatalogue.cupPorts] at hp
        have ht := hp.compR.tens_r.tens_l
        rw [show (!false) = true from rfl, hf] at ht
        rw [show o + 2 * (j + 1) = o + 1 + 1 + 2 * j by omega]
        exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) ht ha

/-- The primitive cup has both letters at the same leaf and place.
The first output is exactly the typed letter of the nested cup word. -/
theorem cupSlot_entry (hw : Cat.Listed w)
    (hp : PosAtL 𝐨 ρ c (𝐂 w) o i v l)
    (ha : (T.word (w.map P.X.letterOf) l)[j]? = some a) :
    𝐄 (o + 2*j, 0) a := by
  obtain ⟨x, m, t, b, hx, hc, rfl⟩ := cupSlot_at hσ hw hp ha
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hc)
  have ho : 𝐨 (.cup (𝐩 x)) = 1 := wordPerm_append_dualWord T.σ P.X.letterOf hσ _
  apply leafEntry_tgt (fun _ => rfl) m _ _ 0
  · simp [runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws x hx]
  · unfold outPC at ho
    rw [ho]
    simp [permLift, outLettersC, portWordAt, Cat.word_leafAddr ws x hx, LiftedLetters.word]

include hdualL in
/-- The right output is its typed dual. -/
theorem cupSlot_entry_right (hw : Cat.Listed w)
    (hp : PosAtL 𝐨 ρ c (𝐂 w) o i v l)
    (ha : (T.word (w.map P.X.letterOf) l)[j]? = some a) :
    𝐄 (o + 2*j, 0) (RT.dual a) := by
  obtain ⟨x, m, t, b, hx, hc, rfl⟩ := cupSlot_at hσ hw hp ha
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hc)
  have ho : 𝐨 (.cup (𝐩 x)) = 1 := wordPerm_append_dualWord T.σ P.X.letterOf hσ _
  apply leafEntry_tgt (fun _ => rfl) m _ _ 1
  · simp [runTgt, lettersAt, portWordAt, Cat.word_leafAddr ws x hx]
  · unfold outPC at ho
    rw [ho]
    simp [permLift, outLettersC, portWordAt, Cat.word_leafAddr ws x hx, WordNode.dualWord,
      LiftedLetters.word, hdualL]

variable {oR oL : Option (RotSide P)} {q : ℕ × Bool} {Δ : Disc Letter (Section14Composite.Piece P)}
local notation "𝐘" => Cat.pws ws [q]
local notation "𝐩₀" => rotSideColours Cat oR ++ rotSideColours Cat oL
local notation "𝐢₀" => Cat.idPorts ws (Section14Composite.leafPorts Cat ws 𝐩₀)
local notation "𝐅" => flatten Cat ws ((rotWrap Cat ws oR oL q Δ).term (plusKinds Cat ws))

/-- The exact letter at the coordinate used in the first half of rotImages_split. -/
theorem rotCupSlot_entry (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 ρ c 𝐅 o i v l)
    (ha : (T.word ((portWordAt 𝐖 q).map P.X.letterOf) l)[j]? = some a) :
    𝐄 (o + leafCount 𝐢₀ + 2*j, 0) a := by
  have hw : Cat.Listed 𝐘 := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  apply cupSlot_entry hσ hw hp.compL.tens_r
  simpa [PlusCatalogue.pws] using ha

include hdualL hds in
/-- Reading the right arm instead gives a letter of the very same sort. -/
theorem rotCupSlot_entry_right (hW : Cat.WordsListed ws)
    (hp : PosAtL 𝐨 ρ c 𝐅 o i v l)
    (ha : (T.word ((portWordAt 𝐖 q).map P.X.letterOf) l)[j]? = some a) :
    ∃ b, 𝐄 (o + leafCount 𝐢₀ + 2*j, 0) b ∧ RT.letterSort b = RT.letterSort a := by
  have hw : Cat.Listed 𝐘 := by
    simpa only [PlusCatalogue.pws, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      PlusCatalogue.Listed] using PlusCatalogue.portWordAt_listed hW q
  refine ⟨RT.dual a, cupSlot_entry_right hσ hdualL hw hp.compL.tens_r ?_, hds a⟩
  simpa [PlusCatalogue.pws] using ha


end SymPlGH.Paper.Section14Record
