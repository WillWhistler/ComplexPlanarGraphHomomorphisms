module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAt
public import SymPlGH.Paper.Section14PlusDiscFamilyBandFront
public import SymPlGH.Paper.Section14PlusDiscFrontVarsPlus

/-! # Typed letters at the old front positions survive insertions of cups -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {N : ℕ} {H : Type} [Group H]
  (T : LiftedLetters RT N H) (fa : Letter → Fin N)
  {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {σ : ℕ → ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat ws
local notation "𝐭" F:arg => T.word (List.map fa F) (leftLift T.σ (List.map fa F) l)

theorem insShift_suffix_perm
    (hσ : ∀ a : Letter, T.σ (fa (dualLetter a)) = (T.σ (fa a))⁻¹)
    (F X : Word) (n j : ℕ) (hn : n ≤ F.length) :
    wordPerm T.σ (((F.take n ++ (X ++ dualStr 𝐊 X) ++ F.drop n).drop
        (insShift n (2 * X.length) j)).map fa) = wordPerm T.σ ((F.drop j).map fa) := by
  have hlen : (F.take n).length = n := by rw [List.length_take, Nat.min_eq_left hn]
  unfold insShift
  split
  · rename_i hj
    have hp : wordPerm T.σ ((X ++ dualStr 𝐊 X).map fa) = 1 := by
      rw [dualStr_eq]
      exact wordPerm_append_dualWord T.σ fa hσ X
    rw [List.drop_append_of_le_length (by rw [List.length_append]; omega),
      List.drop_append_of_le_length (by omega), List.map_append, List.map_append, wordPerm_append,
      wordPerm_append, hp]
    have h := congrArg (List.drop j) (List.take_append_drop n F)
    rw [List.drop_append_of_le_length (by omega)] at h
    rw [← h, List.map_append, wordPerm_append]
    simp
  · rename_i hj
    rw [show j + 2 * X.length = (F.take n ++ (X ++ dualStr 𝐊 X)).length + (j-n) by
          simp only [List.length_append, hlen, len_dualStr]; omega,
      ← List.drop_drop, List.drop_left, List.drop_drop, Nat.add_sub_of_le (Nat.le_of_not_lt hj)]

theorem insShift_typed
    (hσ : ∀ a : Letter, T.σ (fa (dualLetter a)) = (T.σ (fa a))⁻¹)
    (l : H) (F X : Word) (n j : ℕ) (hn : n ≤ F.length) (hj : j < F.length) :
    (𝐭 (F.take n ++ (X ++ dualStr 𝐊 X) ++ F.drop n))[insShift n (2 * X.length) j]? = (𝐭 F)[j]? := by
  have he := List.getElem?_eq_getElem hj
  have he' := (insShift_get 𝐊 F X n j hj).trans he
  rw [band_word_get T fa _ l he', band_word_get T fa _ l he]
  unfold leftLift
  rw [insShift_suffix_perm T fa hσ _ X n j hn]

theorem DiscInsAt.typed_slot
    (hσ : ∀ a : Letter, T.σ (fa (dualLetter a)) = (T.σ (fa a))⁻¹)
    {d F : Disc Letter (Section14Composite.Piece P)} (hi : DiscInsAt 𝐊 d F σ) (l : H)
    {j : ℕ} (hj : j < (d.front 𝐊).length) :
    (𝐭 (F.front 𝐊))[σ j]? = (𝐭 (d.front 𝐊))[j]? := by
  induction hi with
  | refl => rfl
  | cup n X his hp hn _ ih =>
    rw [Disc.front_insertCup _ n X hp, Function.comp_apply]
    exact (insShift_typed (Cat := Cat) (ws := ws) T fa hσ l _ X n _ hn (his.slot hj).1).trans ih

theorem BodyInsAt.typed_slot
    (hσ : ∀ a : Letter, T.σ (fa (dualLetter a)) = (T.σ (fa a))⁻¹)
    {b B : Body Letter (Section14Composite.Piece P)} (hi : BodyInsAt 𝐊 b B σ) (l : H)
    {j : ℕ} (hj : j < (b.front 𝐊).length) :
    (𝐭 (B.front 𝐊))[σ j]? = (𝐭 (b.front 𝐊))[j]? := by
  induction hi with
  | refl => rfl
  | cup n X his hp hn _ ih =>
    rw [Body.front_insertCup _ n X hp, Function.comp_apply]
    exact (insShift_typed (Cat := Cat) (ws := ws) T fa hσ l _ X n _ hn (his.slot hj).1).trans ih


end SymPlGH.Paper.Section14Composite
