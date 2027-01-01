module

public import SymPlGH.Paper.Section14PlusDiscFamilyWireSim

/-!
# Bands from the adjoints of the sides into the disc of the rotated map

The body of a local disc is the child tensored with the empty identity.
Entering the child through this tensor preserves its source move. When both
adjoints occur, the left adjoint first feeds the identity beside the right
adjoint, changing the index by the difference between its input and output widths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {ρ l : H} {c : CExpr R₀.signature}
  {y : List (Fin d)} {a dJ nil f g : CExpr R₀.signature} {o vb j : ℕ} {x z : ℕ × ℕ}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐁" => WireBands T code act inProgram outP X ws passes ρ c y
local notation "𝐰" => WireMove T code act inProgram outP X ws passes ρ c y
local notation "𝐬" => srcMoves T code act inProgram outP X ws

/-- Descend through the local disc without changing the lift. -/
theorem WireBands.rotUnder (h : 𝐁 l (.comp a (.tensor dJ nil)) o vb) (hn : outP nil = 1) :
    𝐁 l dJ (o + leafCount a) (vb + nVars a) := by
  simpa only [permLift, hn, inv_one, one_mul] using h.comp_right.tensor_left

/-- A target letter of the local tensor enters the child with the child's source move.
The source lookup supplies the bound on the index. -/
theorem WireBands.rotInto (h : 𝐁 l (.comp a (.tensor dJ nil)) o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (ha : ((runTgt ws a o).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws dJ (o + leafCount a)).map Prod.fst)[j]? = some z) :
    𝐰 x z (movesPerm (𝐬 l dJ (vb + nVars a) y j)) := by
  have hj := (List.getElem?_eq_some_iff.mp hb).1
  have hw := h.here ha (b := z) (by
    rw [runSrc, List.map_append, List.getElem?_append_left hj]
    exact hb)
  rw [List.length_map, length_runSrc] at hj
  rw [movesPerm_srcMoves_tensor T code act inProgram outP X ws l dJ nil _ _ _ hj,
    armMove, topCL_occFree code act inProgram outP hact nil hfree, moveAtOpt_one, mul_one] at hw
  simpa only [permLift, hn, inv_one, one_mul] using hw

/-- An output of the first tensor arm (the right adjoint) enters the child directly. -/
theorem WireBands.rotIntoFirst (h : 𝐁 l (.comp (.tensor f g) (.tensor dJ nil)) o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (ha : ((runTgt ws f o).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws dJ (o + leafCount (CExpr.tensor f g))).map Prod.fst)[j]? = some z) :
    𝐰 x z (movesPerm (𝐬 l dJ (vb + nVars (CExpr.tensor f g)) y j)) := by
  apply h.rotInto hact hfree hn _ hb
  rw [runTgt, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
  exact ha

/-- An output of the second arm enters the child after the first arm's target. -/
theorem WireBands.rotIntoSecond (h : 𝐁 l (.comp (.tensor f g) (.tensor dJ nil)) o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (ha : ((runTgt ws g (o + leafCount f)).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws dJ (o + leafCount (CExpr.tensor f g))).map Prod.fst)[(runTgt ws f o).length + j]? = some z) :
    𝐰 x z (movesPerm (𝐬 l dJ (vb + nVars (CExpr.tensor f g)) y ((runTgt ws f o).length + j))) := by
  apply h.rotInto hact hfree hn _ hb
  rw [runTgt, List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
    List.length_map, Nat.add_sub_cancel_left]
  exact ha

variable {idR aL aR idL : CExpr R₀.signature}

local notation "𝐀" => CExpr.tensor idR aL
local notation "𝐁₂" => CExpr.tensor aR idL
local notation "𝐨" => o + leafCount 𝐀
local notation "𝐯" => vb + nVars 𝐀
local notation "𝐑" => CExpr.comp 𝐁₂ (CExpr.tensor dJ nil)
local notation "𝐃" => CExpr.comp 𝐀 (CExpr.tensor 𝐑 nil)

/-- When both sides are present the right adjoint feeds the first slots of the child. -/
theorem WireBands.rotAdjRight (h : 𝐁 l 𝐃 o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (ha : ((runTgt ws aR 𝐨).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws dJ (𝐨 + leafCount 𝐁₂)).map Prod.fst)[j]? = some z) :
    𝐰 x z (movesPerm (𝐬 l dJ (𝐯 + nVars 𝐁₂) y j)) :=
  (h.rotUnder hn).rotIntoFirst hact hfree hn ha hb

/-- The band from the left adjoint to the identity beside the right adjoint is trivial. -/
theorem WireBands.rotAdjAcross (h : 𝐁 l 𝐃 o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (hi : OccFree idL = true) (hw : (runTgt ws idR o).length = inLen ws aR)
    (ha : ((runTgt ws aL (o + leafCount idR)).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws idL (𝐨 + leafCount aR)).map Prod.fst)[j]? = some z) :
    𝐰 x z 1 := by
  have hs : ((runSrc ws 𝐑 𝐨).map Prod.fst)[(runTgt ws idR o).length + j]? = some z := by
    rw [runSrc, runSrc, List.map_append,
      List.getElem?_append_right (by rw [List.length_map, length_runSrc, hw]; omega),
      List.length_map, length_runSrc, hw, Nat.add_sub_cancel_left]
    exact hb
  have hm := h.rotIntoSecond hact hfree hn ha hs
  rw [srcMoves, srcMoves, hw, ite_eq_right (by omega),
    movesPerm_srcMoves_occFree T code act inProgram outP X ws hact idL hi] at hm
  exact hm

/-- The left adjoint feeds the slots after the right adjoint's target. The intervening
identity is traversed at its own index, even if the right adjoint changes width. -/
theorem WireBands.rotAdjLeft (h : 𝐁 l 𝐃 o vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree nil = true) (hn : outP nil = 1)
    (hi : OccFree idL = true) (hw : (runTgt ws idR o).length = inLen ws aR)
    (hid : ∀ b, runSrc ws idL b = runTgt ws idL b) (hj : j < inLen ws idL)
    (ha : ((runTgt ws aL (o + leafCount idR)).map Prod.fst)[j]? = some x)
    (hb : ((runSrc ws dJ (𝐨 + leafCount 𝐁₂)).map Prod.fst)[(runTgt ws aR 𝐨).length + j]? = some z) :
    𝐰 x z (movesPerm (𝐬 l dJ (𝐯 + nVars 𝐁₂) y ((runTgt ws aR 𝐨).length + j))) := by
  have hj' : j < ((runSrc ws idL (𝐨 + leafCount aR)).map Prod.fst).length := by
    rwa [List.length_map, length_runSrc]
  have hslot := List.getElem?_eq_getElem hj'
  have hm := h.rotAdjAcross hact hfree hn hi hw ha hslot
  have hslot' : ((runTgt ws idL (𝐨 + leafCount aR)).map Prod.fst)[j]? = _ :=
    (congrArg (fun s => (s.map Prod.fst)[j]?) (hid (𝐨 + leafCount aR)).symm).trans hslot
  exact hm.trans_one_left ((h.rotUnder hn).rotIntoSecond hact hfree hn hslot' hb)


end SymPlGH.Paper.Section14Record
