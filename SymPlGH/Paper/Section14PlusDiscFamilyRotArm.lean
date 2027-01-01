module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotWrapLeft
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-!
# The arm move at an individual wrap (Lemma 14.47)

The dual port string is split as a prefix, one port, and the suffix
wrapped inside it. In the child of that wrap only the suffix still
conjugates the output of the original child. Its action cancels the
extra suffix lift in the lookup of the typed letter.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐚" => armMove T code act (𝐢) (𝐨) X ws
local notation "𝐭" => topCL code act (𝐢) (𝐨)
local notation "𝐏" => wordPerm T.σ


theorem rotArm_letter (u w v : List (Fin R₀.letters)) (a : H) {j : ℕ} (hj : j < w.length) :
    (T.word (u ++ w ++ v) (permLift (𝐏 (u ++ w ++ v)) a))[u.length + j]? =
    (T.word w (permLift (𝐏 w) (permLift (𝐏 v) a)))[j]? := by
  rw [List.append_assoc, T.word_append, List.getElem?_append_right (by rw [T.length_word]; omega),
    T.length_word, Nat.add_sub_cancel_left, T.word_append,
    List.getElem?_append_left (by rw [T.length_word]; exact hj)]
  congr 2
  simp [permLift, wordPerm_append, mul_assoc]

theorem rotArm_lift (a b v t l : H) :
    permLift v (permLift ((v*b*a)⁻¹*t) l) =
      permLift (b⁻¹ * (v⁻¹ * t * v)) (permLift (a⁻¹) l) := by
  simp [permLift, mul_assoc]

variable {Q J P A B D : CExpr R₀.signature} {l l' : H} {j vb vb' : ℕ} {y y' : List (Fin d)}
  {u w v : List (Fin R₀.letters)}

theorem rotArm_eq (hact : ∀ t, act t 1 = 1)
    (hQ : inLettersC X ws Q = u ++ w ++ v) (hA : inLettersC X ws A = w)
    (hP : 𝐨 P = (𝐏 v * 𝐏 w * 𝐏 u)⁻¹) (hD : 𝐨 D = (𝐏 w)⁻¹)
    (hB : 𝐨 B = (𝐏 v)⁻¹ * 𝐨 J * 𝐏 v) (hl : l' = permLift ((𝐏 u)⁻¹) l)
    (hp : OccFree P = true) (hd : OccFree D = true) (hj : j < w.length)
    (htop : 𝐭 J ((y.drop (vb+nVars Q)).take (nVars J)) (permLift (𝐨 P) l) =
      𝐭 B ((y'.drop (vb'+nVars A)).take (nVars B)) (permLift (𝐨 D) l')) :
    𝐚 Q (.tensor J P) l y vb (u.length+j) = 𝐚 A (.tensor B D) l' y' vb' j := by
  have hL : nVars J ≤ nVars (.tensor J P) := by
    simp only [nVars, CExpr.varKinds, List.length_append, Nat.le_add_right]
  have hR : nVars B ≤ nVars (.tensor B D) := by
    simp only [nVars, CExpr.varKinds, List.length_append, Nat.le_add_right]
  unfold armMove
  rw [topCL_tensor_free_right code act (𝐢) (𝐨) hact J P hp,
    topCL_tensor_free_right code act (𝐢) (𝐨) hact B D hd, List.take_take, min_eq_left hL,
    List.take_take, min_eq_left hR, htop, outPC_tensor, outPC_tensor]
  congr 1
  simp only [inPC, hQ, hA]
  rw [rotArm_letter T u w v _ hj, hP, hD, hB, hl, rotArm_lift]

end SymPlGH.Paper.Section14Record
