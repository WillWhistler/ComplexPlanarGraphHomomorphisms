module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntShift
public import SymPlGH.Paper.Section14PlusDiscNodeTyping
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxSlotFollowsStripEnd

/-! # Typed leaves at old positions of the output of a moved disc or body -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}
  {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
  {c f : CExpr P.R.signature} {ρ l : H} {o i v j : ℕ} {x : ℕ × ℕ} {a : Fin RT.letters} {σ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws
local notation "𝐊" => plusKinds Cat ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐭" w:arg => T.word (List.map P.X.letterOf w) (leftLift T.σ (List.map P.X.letterOf w) l)
local notation "𝐅" δ:arg => flatten Cat ws ((δ).term 𝐊)
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖 ρ c 0

theorem posAtL_typed_target {w : Word}
    (hp : PosAtL 𝐨 ρ c f o i v l)
    (ho : outLettersC P.X 𝐖 f = w.map P.X.letterOf)
    (hm : ((runTgt 𝐖 f o)[j]?).map Prod.fst = some x)
    (ha : (𝐭 w)[j]? = some a) : 𝐄 x a := by
  apply LeafEntry.mono (leafInfo_sub_of_posAtL hp)
  apply leafEntry_tgt (fun _ => rfl) l f o j hm
  rw [ho]
  exact ha

theorem typed_target_of_discInsAt
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Disc Letter (Section14Composite.Piece P)} (hi : DiscInsAt 𝐊 d F σ)
    (hpiece : PieceHyps Cat ws dimE) (hv : F.Valid 𝐊) (hd : PartsDen Cat ws (F.term 𝐊))
    (hp : PosAtL 𝐨 ρ c (𝐅 F) o i v l)
    (hm : ((runTgt 𝐖 (𝐅 F) o)[σ j]?).map Prod.fst = some x)
    (ha : (𝐭 (d.front 𝐊))[j]? = some a) : 𝐄 x a := by
  have hj : j < (d.front 𝐊).length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨ht, -, hf⟩ := Disc.term_typed 𝐊 F hv
  have ho := (flatten_letters hpiece ht hd).2
  rw [hf] at ho
  exact posAtL_typed_target hp ho hm ((hi.typed_slot T P.X.letterOf hσ l hj).trans ha)


theorem typed_target_of_bodyInsAt
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    {d F : Body Letter (Section14Composite.Piece P)} (hi : BodyInsAt 𝐊 d F σ)
    (hpiece : PieceHyps Cat ws dimE) (hv : F.Valid 𝐊) (hd : PartsDen Cat ws (F.term 𝐊))
    (hp : PosAtL 𝐨 ρ c (𝐅 F) o i v l)
    (hm : ((runTgt 𝐖 (𝐅 F) o)[σ j]?).map Prod.fst = some x)
    (ha : (𝐭 (d.front 𝐊))[j]? = some a) : 𝐄 x a := by
  have hj : j < (d.front 𝐊).length := by
    simpa only [LiftedLetters.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  obtain ⟨ht, -, hf⟩ := Body.term_typed 𝐊 F hv
  have ho := (flatten_letters hpiece ht hd).2
  rw [hf] at ho
  exact posAtL_typed_target hp ho hm ((hi.typed_slot T P.X.letterOf hσ l hj).trans ha)


end SymPlGH.Paper.Section14Record
