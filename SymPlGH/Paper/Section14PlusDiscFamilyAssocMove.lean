module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14RecordPlusEntryValuesFollow
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandTopCLTree

/-! # Regrouping the arms of a tensor on the disc side -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d}
  {act : H → RT.Perms → RT.Perms} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {M : H → Matrix RT.Reg RT.Reg L.K} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T M act readers hreaders τ)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐭" => topCL code act 𝐢 𝐨
local notation "𝐬" => srcMoves T code act 𝐢 𝐨 X ws
local notation "𝐡" => InsAgree T code act X ws
local notation "𝐏" => wordPerm T.σ
local notation "𝐋" => inLettersC X ws
local notation "𝐀" => armMove T code act 𝐢 𝐨 X ws

theorem moveAtEquiv_prod (f g : RT.Perms) (a : Fin RT.letters) :
    moveAtEquiv (f * g) a = moveAtEquiv f a * moveAtEquiv g a := by
  ext n
  change RT.moveAt (f * g) a n = RT.moveAt f a (RT.moveAt g a n)
  unfold RecordDatum.moveAt
  by_cases h : n < RT.readerCount a
  · simp only [dite_eq_left h, RecordDatum.readerAct_mul, Fin.isLt, ↓reduceDIte]
  · simp [h]

variable [RT.PrincipalReaders]

include hτ

/-- The change of lift in the top label has exactly the effect of changing
    the lift of the letter. Both sides also fix positions outside the slots. -/
theorem moveAtEquiv_twisted (g : RT.Perms) (t l : H) (a : Fin R₀.letters) :
    moveAtEquiv (act t g) (T.lo (l * t⁻¹) a) = moveAtEquiv g (T.lo l a) := by
  ext n
  by_cases hn : n < RT.slots (RT.letterSort (T.lo l a))
  · have h₁ := (follows_moveAtEquiv g (T.lo l a)).mul (follows_twist hτ t l a)
    have h₂ := (follows_twist hτ t l a).mul (follows_moveAtEquiv (act t g) (T.lo (l * t⁻¹) a))
    rw [hτ.act, one_mul] at h₁
    rw [mul_one] at h₂
    exact congrArg (fun z : Σ s, Fin (RT.slots s) => z.2.val)
      ((h₂ n hn).choose_spec.symm.trans (h₁ n hn).choose_spec)
  · change RT.moveAt (act t g) (T.lo (l * t⁻¹) a) n = RT.moveAt g (T.lo l a) n
    rw [← RT.readerCount_eq_slots, hreaders] at hn
    simp [RecordDatum.moveAt, hreaders, hn]

omit hτ [RT.PrincipalReaders] in
private theorem leftShift (p i b b' c l : H) :
    p * permLift i (permLift (c * b') l) =
      p * permLift (b * i) (permLift c l) * (permTwist b b' (permLift c l))⁻¹ := by
  simp only [permTwist, permLift, mul_inv_rev, inv_inv]
  group

private theorem firstArm (A B C : CExpr R₀.signature) (l : H)
    (y : List (Fin d)) (vb j : ℕ) (hj : j < inLen ws A) :
    𝐀 A (.tensor B C) l y vb j =
      𝐀 A B (permLift (𝐨 C) l) y vb j * 𝐀 (.tensor A B) C l y vb j := by
  have hj' : j < (𝐋 A).length := by rwa [length_inLettersC]
  let a := (𝐋 A)[j]
  have ha : (𝐋 A)[j]? = some a := List.getElem?_eq_getElem hj'
  have hab : (𝐋 (.tensor A B))[j]? = some a := by
    rw [inLettersC, List.getElem?_append_left hj']
    exact ha
  rw [armMove_eq T code act 𝐢 𝐨 X ws _ _ _ _ _ _ ha,
    armMove_eq T code act 𝐢 𝐨 X ws A B _ _ _ _ ha,
    armMove_eq T code act 𝐢 𝐨 X ws _ _ _ _ _ _ hab]
  simp only [EvenProg.nVars_tensor, topCL_tensor_eq, List.take_take,
    min_eq_left (show nVars B ≤ nVars B + nVars C by omega),
    List.drop_take, Nat.add_sub_cancel_left, List.drop_drop, Nat.add_assoc,
    moveAtEquiv_prod]
  rw [inPC_tensor, outPC_tensor, show 𝐋 (.tensor A B) = 𝐋 A ++ 𝐋 B from rfl,
    List.take_append_of_le_length hj'.le, leftShift, moveAtEquiv_twisted hτ]
  rw [← leftShift, permLift_mul (𝐨 B) (𝐨 C)]

omit hτ [RT.PrincipalReaders] in
private theorem middleArm (A B C : CExpr R₀.signature) (l : H)
    (y : List (Fin d)) (vb j : ℕ) (hj : inLen ws A ≤ j) (hj' : j < inLen ws A + inLen ws B) :
    𝐀 (.tensor A B) C l y vb j = 𝐀 B C l y (vb + nVars A) (j - inLen ws A) := by
  simp only [armMove, EvenProg.nVars_tensor, Nat.add_assoc]
  congr 1
  have h : j - inLen ws A < (𝐋 B).length := by rw [length_inLettersC]; omega
  unfold inPC
  rw [show 𝐋 (.tensor A B) = 𝐋 A ++ 𝐋 B from rfl]
  simpa only [List.append_nil, wordPerm_nil, permLift_mul, mul_one, length_inLettersC, Nat.add_sub_of_le hj]
    using rotArm_letter T (𝐋 A) (𝐋 B) [] (permLift (𝐨 C) l) h

theorem movesPerm_srcMoves_assocD (A B C : CExpr R₀.signature) (l : H)
    (y : List (Fin d)) (vb j : ℕ) :
    movesPerm (𝐬 l (.tensor (.tensor A B) C) vb y j) =
      movesPerm (𝐬 l (.tensor A (.tensor B C)) vb y j) := by
  have hab : inLen ws (.tensor A B) = inLen ws A + inLen ws B := rfl
  by_cases h : j < inLen ws A
  · rw [movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l _ _ _ _ _ (show j < inLen ws (.tensor A B) by omega),
        movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws _ A B _ _ _ h,
        movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws _ A (.tensor B C) _ _ _ h,
        firstArm hτ A B C l y vb j h, mul_assoc, outPC_tensor, permLift_mul]
  rw [srcMoves_tensor_right l A (.tensor B C) vb y (Nat.le_of_not_lt h)]
  by_cases h' : j < inLen ws (.tensor A B)
  · rw [movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l _ _ _ _ _ h',
        srcMoves_tensor_right _ A B vb y (Nat.le_of_not_lt h),
        movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l B C _ _ _ (by omega),
        middleArm A B C l y vb j (by omega) (by omega)]
  rw [srcMoves_tensor_right l (.tensor A B) C vb y (by omega),
      srcMoves_tensor_right l B C _ y (by omega), EvenProg.nVars_tensor, hab, Nat.add_assoc,
      Nat.sub_sub]



end SymPlGH.Paper.Section14Record
