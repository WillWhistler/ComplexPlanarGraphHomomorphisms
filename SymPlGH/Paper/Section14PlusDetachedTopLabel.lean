module

public import SymPlGH.Paper.Section14PlusDetachedTopSim

/-!
# The top labels of a detached tree and of its disc (Section 14.10, Lemma 14.47)

The top label of the expansion `incl ; (1_{A^∨} ⊗ (one ; φ) ⊗ 1_A) ; (1_{A^∨} ⊗ χ_Y) ; (two ⊗ 1_Y)` is that of `φ`
times the labels of `one` and `incl` moved by their twists, where `two` carries the label `1` and the permutations of
the layers around `χ_Y` agree (`topCL_detachedE`); that of the written-out disc `T_top ; (D_φ ⊗ 1)` is that of `D_φ`
times the labels of `one` and `incl` moved by the twist of `T_top` (`topCL_detTop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {RT : RecordDatum P.L} {H : Type} [Group H]
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H}

set_option quotPrecheck false
set_option hygiene false

theorem detNVars_comp (f g : CExpr P.R.signature) : nVars (.comp f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem detNVars_tensor (f g : CExpr P.R.signature) : nVars (.tensor f g) = nVars f + nVars g := by
  simp [nVars, CExpr.varKinds]

theorem detNVars_identity (p : ℕ × Bool) : nVars (CExpr.identity (S := P.R.signature) p) = 0 := rfl

theorem detNVars_cup (p : ℕ × Bool) : nVars (CExpr.cup (S := P.R.signature) p) = 0 := rfl

local notation "𝐭𝐜" => topCL code act inProgram outP

variable {s : Bool} {Y : List (ℕ × Bool)} {incl one tm two dF E0 : CExpr P.R.signature}

local notation "𝐢𝐀" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s true)
local notation "𝐢𝐁" => CExpr.identity (S := P.R.signature) (Cat.colourPort ws s false)
local notation "𝐌𝟏" => CExpr.tensor 𝐢𝐀 (.tensor (.comp one tm) 𝐢𝐁)
local notation "𝐌𝟐𝟑" => CExpr.comp (.tensor 𝐢𝐀 (Cat.crossLeft ws s false Y)) (.tensor two (Cat.idPorts ws Y))

/-- **The top label of the expansion of a detached tree.** -/
theorem topCL_detachedE (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hiA : inProgram 𝐢𝐀 = outP 𝐢𝐀) (hoB : outP 𝐢𝐁 = 1) (hM : outP 𝐌𝟏 = outP 𝐌𝟐𝟑)
    (y : List (Fin d)) (l : H)
    (htwo : ∀ ρ, 𝐭𝐜 two ((y.drop (nVars incl + nVars one + nVars tm)).take (nVars two)) ρ = 1) :
    𝐭𝐜 (detachedE Cat ws s Y incl one tm two) y l =
      𝐭𝐜 tm ((y.drop (nVars incl + nVars one)).take (nVars tm)) l *
        act (permTwist (outP one) (outP tm) l) (𝐭𝐜 one ((y.drop (nVars incl)).take (nVars one)) l) *
        act (permTwist (outP incl) (outP (.comp 𝐌𝟏 𝐌𝟐𝟑)) l) (𝐭𝐜 incl (y.take (nVars incl)) l) := by
  have hfCL : OccFree (Cat.crossLeft ws s false Y) = true := occFree_crossLeftRev Cat ws s false Y.reverse
  have hfIY : OccFree (Cat.idPorts ws Y) = true := occFree_idPorts Cat ws Y
  have hfA : OccFree 𝐢𝐀 = true := rfl
  have hfB : OccFree 𝐢𝐁 = true := rfl
  unfold detachedE
  rw [topCL_comp_eq, topCL_comp_eq, hM, permTwist_self, hone,
    topCL_comp_free_left code act inProgram outP hact _ _ (by simp [OccFree, hfCL]),
    topCL_tensor_free_right code act inProgram outP hact _ _ hfIY,
    topCL_tensor_free_left code act inProgram outP hone hact _ _ hfA hiA,
    topCL_tensor_free_right code act inProgram outP hact _ _ hfB, hoB, topCL_comp_eq]
  have e1 : permLift (1 : H) l = l := by simp [permLift]
  rw [e1]
  have hNCL : nVars (Cat.crossLeft ws s false Y) = 0 :=
    nVars_of_cexprNoVars _ (cexprNoVars_crossLeft Cat ws s false Y)
  simp only [detNVars_comp, detNVars_tensor, detNVars_identity, List.drop_drop, List.take_take, List.drop_take,
    Nat.zero_add, Nat.add_zero, hNCL, Nat.sub_zero, min_self, Nat.add_sub_cancel_left,
    Nat.min_eq_left (Nat.le_add_right (nVars one) (nVars tm))]
  rw [show nVars incl + (nVars one + nVars tm) = nVars incl + nVars one + nVars tm by omega, htwo, one_mul]

local notation "𝐍𝟏" => CExpr.tensor 𝐢𝐀 (.tensor one 𝐢𝐁)
local notation "𝐍𝟐𝟑" => CExpr.tensor (.comp (.tensor 𝐢𝐀 (.cup (Cat.colourPort ws s false))) (.tensor two 𝐢𝐀))
  (.tensor 𝐢𝐁 𝐢𝐁)

/-- **The top label of the written-out disc of a detached tree.** -/
theorem topCL_detTop (hact : ∀ t, act t 1 = 1) (hone : ∀ a, act 1 a = a)
    (hiA : inProgram 𝐢𝐀 = outP 𝐢𝐀) (hoB : outP 𝐢𝐁 = 1) (hfE : OccFree E0 = true) (hoE : outP E0 = 1)
    (hIQ : outP incl = outP (.comp 𝐍𝟏 𝐍𝟐𝟑)) (hN : outP 𝐍𝟏 = outP 𝐍𝟐𝟑)
    (y : List (Fin d)) (l : H)
    (htwo : ∀ ρ, 𝐭𝐜 two ((y.drop (nVars incl + nVars one)).take (nVars two)) ρ = 1) :
    𝐭𝐜 (.comp (detTopE Cat ws s incl one two) (.tensor dF E0)) y l =
      𝐭𝐜 dF ((y.drop (nVars (detTopE Cat ws s incl one two))).take (nVars dF)) l *
        act (permTwist (outP (detTopE Cat ws s incl one two)) (outP (.tensor dF E0)) l)
          (𝐭𝐜 one ((y.drop (nVars incl)).take (nVars one)) l * 𝐭𝐜 incl (y.take (nVars incl)) l) := by
  have hfA : OccFree 𝐢𝐀 = true := rfl
  have hfB : OccFree 𝐢𝐁 = true := rfl
  have e1 : permLift (1 : H) l = l := by simp [permLift]
  rw [topCL_comp_eq, topCL_tensor_free_right code act inProgram outP hact _ _ hfE, hoE, e1]
  congr 2
  · unfold detTopE
    rw [topCL_comp_eq, hIQ, permTwist_self, hone, topCL_comp_eq, hN, permTwist_self, hone,
      topCL_tensor_free_right code act inProgram outP hact _ _ (by rfl),
      topCL_comp_free_left code act inProgram outP hact _ _ (by rfl),
      topCL_tensor_free_right code act inProgram outP hact _ _ hfA,
      topCL_tensor_free_left code act inProgram outP hone hact _ _ hfA hiA,
      topCL_tensor_free_right code act inProgram outP hact _ _ hfB, hoB, e1]
    simp only [detNVars_comp, detNVars_tensor, detNVars_identity, detNVars_cup, List.drop_drop, List.take_take,
      List.drop_take, Nat.zero_add, Nat.add_zero, Nat.sub_zero, min_self, Nat.add_sub_cancel_left]
    rw [htwo, one_mul, Nat.min_eq_left (Nat.le_add_right (nVars one) (nVars two)), min_self,
      Nat.min_eq_left (Nat.le_add_right (nVars incl) _)]

end SymPlGH.Paper.Section14Record
