module

public import SymPlGH.Paper.Section14PlusDiscFamilyEntCurLeaf
public import SymPlGH.Paper.Section14PlusDiscFamilyEntTf

/-! # Typed marks on the three layers of a transport with bent current legs -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.Decorations
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}
    {RT : RecordDatum P.L} {H : Type} [Group H] {T : LiftedLetters RT P.R.letters H}
    {α : Type} {R : α → Fin RT.letters → Prop}
    {pI : ℕ → ℕ → α} {sI : ℕ → α} {D : List (ℕ × Bool)}
    {o M : ℕ} {l : H}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐖" => Cat.plusProgram ws
local notation "𝐨" => outPC T P.X 𝐖
local notation "𝐩𝐞" ps:arg => wordPerm T.σ (List.map P.X.letterOf (Cat.pws ws ps))
local notation "𝐋" l:arg ps:arg => permLift (𝐩𝐞 ps) l
local notation "𝐦" => EntMarks Cat ws T R
local notation "𝐩𝐦" => EntPortMarks Cat ws T R pI
local notation "𝐬𝐦" => EntCurrMarks Cat ws T R sI
local notation "𝐍" => Cat.trF ws D M

theorem entOut_sideTE (h : EntBankLaws Cat T) (hM : Cat.bank M) (_hne : D ≠ []) :
    𝐨 (sideTE Cat ws D 𝐍 M) = 𝐩𝐞 D := by
  change 𝐨 (.tensor (.cap (Cat.leafAddr ws (𝐍, false), false))
    (.tensor (Cat.idPorts ws D) (.identity (Cat.leafAddr ws (M, true), false)))) = _
  rw [outPC_tensor, outPC_tensor, entOut_curId h hM, entOut_idPorts, one_mul,
    show 𝐨 (.cap (Cat.leafAddr ws (𝐍, false), false)) = 1 from rfl, mul_one]

local macro "ent_side_img" : tactic =>
  `(tactic| (intro x hx hy
             simp only [leafCount] at hx hy
             simp only [sideImgT]
             split_ifs <;> first | rfl | (exfalso; omega)))

set_option maxHeartbeats 1400000 in
theorem entMarks_sideTE (h : EntBankLaws Cat T) (hq : ∀ q ∈ D, q.1 < Cat.n1 ws)
    (hM : Cat.bank M) (hne : D ≠ []) (hd : ∀ y a, R y a → R y (RT.dual a))
    (hp : 𝐩𝐦 D 0 l) (hs : 𝐬𝐦 D M 0 l) :
    𝐦 (sideImgT Cat (ws := ws) pI sI D o) (sideTE Cat ws D 𝐍 M) o l := by
  have hN : Cat.bank 𝐍 := h.trF D hM
  have h0 : R (sI 0) (T.lo (𝐋 l D) (P.X.letterOf (𝐍, false))) := by
    simpa only [List.drop_zero] using hs 0 (Nat.zero_le _)
  have hn : R (sI D.length) (T.lo l (P.X.letterOf (M, false))) := by
    simpa only [Nat.zero_add, List.drop_length, PlusCatalogue.pws, List.flatMap_nil,
      List.map_nil, wordPerm_nil, permLift, inv_one, one_mul, PlusCatalogue.trF] using hs D.length le_rfl
  have hi := leafCount_idPorts_ne Cat (ws := ws) hne
  have ht := leafCount_transF Cat ws D M
  have h1 : 1 + (D.length + 1) = D.length + 2 := by omega
  have h2 : 1 + (sideTfLeaves D + 1) = sideTfLeaves D + 2 := by omega
  unfold sideTE
  apply EntMarks.comp
  · apply EntMarks.tensor
    · rw [outPC_tensor, entOut_curCup h hM, entOut_idPorts, one_mul]
      refine (entMarks_curId h hN hd h0 true).congr ?_
      ent_side_img
    · apply EntMarks.tensor
      · rw [entOut_curCup h hM, show permLift 1 l = l by simp [permLift]]
        refine (entMarks_idPorts hp).congr ?_
        intro x hx hy
        simp only [hi, leafCount] at hx hy
        rw [sideImgT, ite_eq_right (by omega), ite_eq_left hy]
        rfl
      · rw [hi]
        refine (entMarks_curCup h hM hd hn).congr ?_
        ent_side_img
  · simp only [lc_tensor, lc_identity, lc_cup, hi, h1]
    apply EntMarks.comp
    · apply EntMarks.tensor
      · rw [outPC_tensor, entOut_curId h hM, entOut_transF h hq hM hne, one_mul]
        refine (entMarks_curId h hN hd h0 true).congr ?_
        ent_side_img
      · apply EntMarks.tensor
        · rw [entOut_curId h hM, show permLift 1 l = l by simp [permLift]]
          refine (entMarks_transF h hq hM hne hp hs).congr ?_
          intro x hx hy
          simp only [ht, leafCount] at hx hy
          simp only [sideImgT]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [ht]
          refine (entMarks_curId h hM hd hn true).congr ?_
          ent_side_img
    · simp only [lc_tensor, lc_identity, ht, h2]
      apply EntMarks.tensor
      · rw [outPC_tensor, entOut_curId h hM, entOut_idPorts, one_mul]
        refine (entMarks_curCap h hN hd h0).congr ?_
        ent_side_img
      · apply EntMarks.tensor
        · rw [entOut_curId h hM, show permLift 1 l = l by simp [permLift]]
          refine (entMarks_idPorts hp).congr ?_
          intro x hx hy
          simp only [hi, leafCount] at hx hy
          simp only [sideImgT]
          split_ifs <;> first | rfl | (exfalso; omega)
        · rw [hi]
          refine (entMarks_curId h hM hd hn true).congr ?_
          ent_side_img


end SymPlGH.Paper.Section14Record
