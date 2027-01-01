module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsAgree

/-! # Composition and tensor preserve agreement under insertion in a front. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
    {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
    {X : CompressedExpansion R₀.signature} {ws : WordProgram} {f g r s : CExpr R₀.signature}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐢" => inPC T X ws
local notation "𝐨" => outPC T X ws
local notation "𝐡" => InsAgree T code act X ws

private theorem insJoin_take {α : Type} (y : List α) (m n : ℕ) :
    (y.take (m+n)).take m = y.take m := by
  rw [List.take_take, min_eq_left (by omega)]

private theorem insJoin_drop {α : Type} (y : List α) (m n : ℕ) :
    (y.take (m+n)).drop m = (y.drop m).take n := by
  rw [List.drop_take, Nat.add_sub_cancel_left]

theorem InsAgree.comp (hf : 𝐡 f g) (hr : 𝐡 r s) : 𝐡 (.comp f r) (.comp g s) where
  input := hf.input
  output := hr.output
  vars := by rw [CExpr.varKinds, CExpr.varKinds, hf.vars, hr.vars]
  top y l := by
    simp only [topCL, EvenProg.nVars_comp, insJoin_take, insJoin_drop]
    rw [hf.top, hf.nv, hr.top, hf.output, hr.output]
  src l vb y j hj := hf.src l vb y j hj

theorem InsAgree.tensor (hf : 𝐡 f g) (hr : 𝐡 r s) : 𝐡 (.tensor f r) (.tensor g s) where
  input := by rw [inLettersC, inLettersC, hf.input, hr.input]
  output := by rw [outPC_tensor, outPC_tensor, hf.output, hr.output]
  vars := by rw [CExpr.varKinds, CExpr.varKinds, hf.vars, hr.vars]
  top y l := by
    simp only [topCL, EvenProg.nVars_tensor, insJoin_take, insJoin_drop]
    rw [hf.top, hf.nv, hr.top, hf.ip, hf.output, hr.output]
  src l vb y j hj := by
    rw [inLen] at hj
    by_cases h : j < inLen ws f
    · have h' : j < inLen ws g := hf.len ▸ h
      rw [movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l f r vb y j h,
        movesPerm_srcMoves_tensor T code act 𝐢 𝐨 X ws l g s vb y j h',
        hf.src _ _ _ _ h, armMove, armMove, hr.top, hf.nv, hf.input, hf.ip, hr.output]
    · have h' : ¬ j < inLen ws g := hf.len ▸ h
      rw [srcMoves, ite_eq_right h, srcMoves, ite_eq_right h', ← hf.nv, ← hf.len]
      exact hr.src l _ y _ (by omega)


end SymPlGH.Paper.Section14Record
