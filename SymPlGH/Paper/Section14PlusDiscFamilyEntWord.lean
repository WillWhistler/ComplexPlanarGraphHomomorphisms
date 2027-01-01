module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotKeys

/-! Locate letters of the rotated word at the selected port, for lifts given at either end. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {RT : RecordDatum P.L} {H : Type} [Group H]
  (T : LiftedLetters RT P.R.letters H) (Cat : PlusCatalogue P) (ws : WordProgram)
  (c₁ : List Item) {l : H} {k : ℕ} {a : Fin RT.letters}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐃" => dualPorts (Cat.ports ws c₁)
local notation "𝐀" ps:arg => ((Cat.pws ws ps).map P.X.letterOf)
local notation "𝐁" q:arg => ((portWordAt (𝐖) q).map P.X.letterOf)

private theorem rot_ent_split {pre suf : List (ℕ × Bool)} {q : ℕ × Bool}
    (hs : rotPorts Cat ws c₁ = pre ++ q :: suf) :
    𝐀 (𝐃) = 𝐀 pre ++ (𝐁 q ++ 𝐀 suf) := by
  rw [← rot_pws_rotPorts, hs]
  simp only [PlusCatalogue.pws, List.flatMap_append, List.flatMap_cons, List.map_append]

/-- Starting at a left lift, the prefix transports it to the selected port. -/
theorem rot_ent_word (ha : (T.word (𝐀 (𝐃)) l)[k]? = some a) :
    ∃ pre q suf j, rotPorts Cat ws c₁ = pre ++ q :: suf ∧ j < (portWordAt (𝐖) q).length ∧
      k = (Cat.pws ws pre).length + j ∧
      (T.word (𝐁 q) (permLift ((wordPerm T.σ (𝐀 pre))⁻¹) l))[j]? = some a := by
  have hk := (List.getElem?_eq_some_iff.mp ha).1
  rw [T.length_word, List.length_map, ← rot_pws_rotPorts] at hk
  have hk' : k < (cupGroupLens (𝐖) (rotPorts Cat ws c₁)).sum := by
    rw [cupGroupLens_sum]
    exact hk
  obtain ⟨pre, q, suf, j, hs, hj, he, _⟩ := lensSplit_cup_active Cat ws hk'
  refine ⟨pre, q, suf, j, hs, hj, he, ?_⟩
  rw [rot_ent_split Cat ws c₁ hs, T.word_append, T.word_append, he,
    List.getElem?_append_right (by rw [T.length_word, List.length_map]; omega),
    T.length_word, List.length_map, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [T.length_word, List.length_map]; exact hj)] at ha
  rw [permLift, inv_inv]
  exact ha

/-- Starting at a right lift, the suffix gives the right lift of the selected port. -/
theorem rot_ent_word_leftLift
    (ha : (T.word (𝐀 (𝐃)) (leftLift T.σ (𝐀 (𝐃)) l))[k]? = some a) :
    ∃ pre q suf j, rotPorts Cat ws c₁ = pre ++ q :: suf ∧ j < (portWordAt (𝐖) q).length ∧
      k = (Cat.pws ws pre).length + j ∧
      (T.word (𝐁 q) (leftLift T.σ (𝐁 q) (permLift (wordPerm T.σ (𝐀 suf)) l)))[j]? = some a := by
  obtain ⟨pre, q, suf, j, hs, hj, he, hu⟩ := rot_ent_word T Cat ws c₁ ha
  refine ⟨pre, q, suf, j, hs, hj, he, ?_⟩
  rw [rot_ent_split Cat ws c₁ hs, permLift, inv_inv, wordPerm_mul_leftLift_append,
    leftLift_append] at hu
  exact hu


end SymPlGH.Paper.Section14Record
