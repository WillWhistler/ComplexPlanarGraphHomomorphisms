module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntMarks
public import SymPlGH.Paper.Section14PlusDiscRotSidesPorts
public import SymPlGH.Paper.Section14PlusDiscFamilyEntWord

/-! # The port marks of the side from the dual cup -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
    {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)
    (R : ℕ × ℕ → Fin RT.letters → Prop)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐢" => inPC T P.X 𝐖
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐯" w:arg => List.map P.X.letterOf w
local notation "𝐩" q:arg => portWordAt 𝐖 q
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (𝐯 (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐄" => LeafEntry T 𝐢 𝐨 P.X 𝐖

variable {Cat ws T R} {c₁ c₂ : List Item} {l : H} {oD : ℕ}
    {oR oL : Option (RotSide P)} {ss : List (Option (RotSide P) × Option (RotSide P))}
    {dJ : Disc Letter (Section14Composite.Piece P)}

local notation "𝐏" => Cat.ports ws c₁
local notation "𝐃" => dualPorts 𝐏
local notation "𝐀" => 𝐯 (Cat.pws ws 𝐃)
local notation "𝐥" => permLift (𝐨 (Cat.idPorts ws 𝐏)) l
local notation "𝐅" => flatten Cat ws (Disc.term (plusKinds Cat ws) (rotDisc' Cat ws oR oL ss c₁ c₂ dJ))

variable (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
include hσ

theorem entLift_all : 𝐋 𝐥 𝐃 = l := by
  rw [outPC, (rot_idPorts_letters Cat ws _).2, pws_dualPorts, rotOut_dual T P.X hσ]
  simp only [permLift, inv_inv, mul_inv_cancel_left]

theorem entLift_drop (m : ℕ) :
    𝐋 𝐥 (𝐃.drop m) = permLift ((𝐩𝐞 (𝐃.take m))⁻¹) l := by
  have heq : 𝐩𝐞 𝐃 = 𝐩𝐞 (𝐃.drop m) * 𝐩𝐞 (𝐃.take m) := by
    rw [← wordPerm_append, ← List.map_append]
    simp only [PlusCatalogue.pws, ← List.flatMap_append, List.take_append_drop]
  calc
    𝐋 𝐥 (𝐃.drop m) = permLift ((𝐩𝐞 (𝐃.take m))⁻¹) (𝐋 𝐥 𝐃) := by
      rw [heq]
      simp only [permLift, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    _ = _ := by rw [entLift_all hσ]

theorem entMarks_PI
    (h₁ : ∀ (j : ℕ) a, (T.word 𝐀 l)[j]? = some a →
      R (rotCupImage Cat ws oR oL ss dJ c₁ c₂ oD j) a) :
    EntPortMarks Cat ws T R
      (fun u v => readTarget (𝐅) oD (rotSidesPI oR oL ss 𝐃.length u v)) 𝐃 0 𝐥 := by
  intro pre q suf hs j a ha
  have hj : j < (𝐩 q).length := by
    simpa only [T.length_word, List.length_map] using (List.getElem?_eq_some_iff.mp ha).1
  have hsplit : 𝐀 = 𝐯 (Cat.pws ws pre) ++ (𝐯 (𝐩 q) ++ 𝐯 (Cat.pws ws suf)) := by
    rw [hs]
    simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.map_append]
  have hw : (T.word 𝐀 l)[(Cat.pws ws pre).length + j]? = some a := by
    rw [← entLift_all (Cat := Cat) (ws := ws) (c₁ := c₁) (l := l) hσ, permLift_wordPerm, hsplit,
      T.word_append, wordPerm_mul_leftLift_append, T.word_append,
      List.getElem?_append_right (by rw [T.length_word, List.length_map]; omega),
      T.length_word, List.length_map, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [T.length_word, List.length_map]; exact hj), leftLift_append]
    exact ha
  have hk : (Cat.pws ws pre).length + j < (cupGroupLens 𝐖 𝐃).sum := by
    have ht := (List.getElem?_eq_some_iff.mp hw).1
    rw [T.length_word, List.length_map] at ht
    rw [cupGroupLens_sum]
    exact ht
  have he := rotSidesPI_key Cat ws oR oL ss hk
  rw [lensSplit_cup Cat ws hs hj] at he
  dsimp only at he ⊢
  rw [Nat.zero_add, he]
  exact h₁ _ _ hw


end SymPlGH.Paper.Section14Record
