module

public import SymPlGH.Paper.Section14PlusDiscFamilyAssocMove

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

theorem InsAgree.symm {f g : CExpr R₀.signature} (h : 𝐡 f g) : 𝐡 g f where
  input := h.input.symm
  output := h.output.symm
  vars := h.vars.symm
  top y l := (h.top y l).symm
  src l vb y j hj := (h.src l vb y j (by rwa [h.len])).symm

variable [RT.PrincipalReaders]
  (hactMul : ∀ t g h, act t (g * h) = act t g * act t h)
  (hactComp : ∀ s t g, act (s * t) g = act s (act t g))

include hτ hactMul hactComp

theorem InsAgree.assocD (A B C : CExpr R₀.signature) :
    𝐡 (.tensor (.tensor A B) C) (.tensor A (.tensor B C)) where
  input := by simp only [inLettersC, List.append_assoc]
  vars := by simp only [CExpr.varKinds, List.append_assoc]
  output := by simp only [outPC_tensor, mul_assoc]
  top y l := by
    rw [topCL_tensor_assoc code act 𝐢 𝐨 hactMul hactComp A B C (inPC_tensor _ _)
      (outPC_tensor _ _) (outPC_tensor _ _)]
    simp only [EvenProg.nVars_tensor, Nat.add_assoc]
  src l vb y j _ := movesPerm_srcMoves_assocD hτ A B C l y vb j

variable {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {c c' : CExpr R₀.signature}
  {y y' : List (Fin d)}

local notation "𝐒" => NodeSimS T code act 𝐢 𝐨 X ws passes lm U c c' y y'
local notation "𝐍" => NodeSim T code act 𝐢 𝐨 X ws passes lm U c c' y y'

theorem NodeSimS.assocD (σ : ℕ → ℕ) (tT A B C : CExpr R₀.signature)
    (oT oD vbT vbD : ℕ) (lT lD : H) :
    𝐒 σ tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔
    𝐒 σ tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD := by
  have ha := InsAgree.assocD (code := code) (X := X) (ws := ws) hτ hactMul hactComp A B C
  have hs : runSrc ws (.tensor (.tensor A B) C) oD = runSrc ws (.tensor A (.tensor B C)) oD := by
    simp only [runSrc, leafCount, List.append_assoc, Nat.add_assoc]
  have ht : runTgt ws (.tensor (.tensor A B) C) oD = runTgt ws (.tensor A (.tensor B C)) oD := by
    simp only [runTgt, leafCount, List.append_assoc, Nat.add_assoc]
  exact ⟨fun h => h.transfer (by rw [hs]) (fun _ => by rw [ht]) ha,
    fun h => h.transfer (by rw [hs]) (fun _ => by rw [ht]) ha.symm⟩

theorem NodeSim.assocD (tT A B C : CExpr R₀.signature)
    (oT oD vbT vbD : ℕ) (lT lD : H) :
    𝐍 tT (.tensor (.tensor A B) C) oT oD vbT vbD lT lD ↔
    𝐍 tT (.tensor A (.tensor B C)) oT oD vbT vbD lT lD := by
  have ha := NodeSimS.assocD (code := code) (X := X) (ws := ws) (passes := passes) (lm := lm)
    (U := U) (c := c) (c' := c') (y := y) (y' := y') hτ hactMul hactComp id tT A B C oT oD vbT vbD lT lD
  exact ⟨fun h => (ha.mp h.toS).toSim, fun h => (ha.mpr h.toS).toSim⟩


end SymPlGH.Paper.Section14Record
