module

public import SymPlGH.Paper.Section14PlusDiscNodeSimS
public import SymPlGH.Paper.Section14PlusDiscRotHalves

/-! # The two rotation halves with independently reindexed child and parent targets -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr R₀.signature} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓" => TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐍" => NodeSimS T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X ws

/-- **A node simulation matches the steps of its part.** -/
theorem NodeSimS.toTSide {σ : ℕ → ℕ} {tT tD : CExpr R₀.signature} {oT oD vbT vbD : ℕ} {lT lD : H}
    (h : NodeSimS T code act inProgram outP X ws passes lm U cT cD yT yD σ tT tD oT oD vbT vbD lT lD) :
    𝐓 tT oT vbT lT :=
  ⟨h.bands, h.leaves⟩

/-- **A node simulation from the steps of its part**, its boundary and its top label. -/
theorem NodeSimS.ofTSide {σ : ℕ → ℕ} {tT tD : CExpr R₀.signature} {oT oD vbT vbD : ℕ} {lT lD : H} (h : 𝐓 tT oT vbT lT)
    (hsrc : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws tT oT)[j]? = some x → U x.1 →
      ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧ 𝐰 z (lm x.1) 1 ∧
        movesPerm (srcMoves T code act inProgram outP X ws lT tT vbT yT j) =
          movesPerm (srcMoves T code act inProgram outP X ws lD tD vbD yD j))
    (htgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws tT oT)[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws tD oD)[σ k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1)
    (htop : topCL code act inProgram outP tT ((yT.drop vbT).take (CExpr.varKinds tT).length) lT =
      topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD) :
    NodeSimS T code act inProgram outP X ws passes lm U cT cD yT yD σ tT tD oT oD vbT vbD lT lD :=
  ⟨hsrc, htgt, htop, h.bands, h.leaves⟩


end

section

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms)
  (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop) (lm : ℕ × ℕ → ℕ × ℕ) (U : ℕ × ℕ → Prop)
  (cT cD : CExpr R₀.signature) (yT yD : List (Fin d))
  (S Cq G P₁ Q J P Dd tD : CExpr R₀.signature) (o vb oD vbD : ℕ) (l lD : H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓" => TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐍" => NodeSimS T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X ws
/-- The expansion of the node. -/
local notation "𝐄" => CExpr.comp (.tensor S Cq) (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd))
/-- The leaf of `G ⊗ 1_P`. -/
local notation "𝐨𝐁" => o + leafCount (CExpr.tensor S Cq)
/-- The leaf of `1_Q ⊗ (x_J ⊗ 1_P)`. -/
local notation "𝐨𝐂" => o + leafCount (CExpr.tensor S Cq) + leafCount (CExpr.tensor G P₁)
/-- The first variable of `1_Q ⊗ (x_J ⊗ 1_P)`. -/
local notation "𝐯𝐂" => vb + nVars (CExpr.tensor S Cq) + nVars (CExpr.tensor G P₁)

/-- As in `RotPortsHalf`, reading the target of the parent through `σ`. -/
structure RotPortsHalfS (σ : ℕ → ℕ) : Prop where
  cups : 𝐓 Cq (o + leafCount S) (vb + nVars S) l
  ports₁ : 𝐓 P₁ (𝐨𝐁 + leafCount G) (vb + nVars (CExpr.tensor S Cq) + nVars G) l
  q : 𝐓 Q 𝐨𝐂 𝐯𝐂 (permLift (outP (.tensor J P)) l)
  p : 𝐓 P (𝐨𝐂 + leafCount Q + leafCount J) (𝐯𝐂 + nVars Q + nVars J) l
  caps : 𝐓 Dd (𝐨𝐂 + leafCount (CExpr.tensor Q (.tensor J P))) (𝐯𝐂 + nVars (CExpr.tensor Q (.tensor J P))) l
  band1 : ∀ (k : ℕ) (a b : ℕ × ℕ), (runTgt ws S o).length ≤ k →
    ((runTgt ws (.tensor S Cq) o).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) 𝐨𝐁).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b)
      (movesPerm (𝐬 l (.comp (.tensor G P₁) (.comp (.tensor Q (.tensor J P)) Dd)) (vb + nVars (CExpr.tensor S Cq)) yT k))
  band2 : ∀ (k : ℕ) (a b : ℕ × ℕ),
    (k < (runSrc ws Q 𝐨𝐂).length ∨ (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length ≤ k) →
    ((runTgt ws (.tensor G P₁) 𝐨𝐁).map Prod.fst)[k]? = some a →
    ((runSrc ws (.comp (.tensor Q (.tensor J P)) Dd) 𝐨𝐂).map Prod.fst)[k]? = some b →
    U a → U b → 𝐰 (lm a) (lm b) (movesPerm (𝐬 l (.comp (.tensor Q (.tensor J P)) Dd) 𝐯𝐂 yT k))
  band3 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt ws (.tensor Q (.tensor J P)) 𝐨𝐂).map Prod.fst)[k]? = some a →
    ((runSrc ws Dd (𝐨𝐂 + leafCount (CExpr.tensor Q (.tensor J P)))).map Prod.fst)[k]? = some b → U a → U b →
    𝐰 (lm a) (lm b) (movesPerm (𝐬 l Dd (𝐯𝐂 + nVars (CExpr.tensor Q (.tensor J P))) yT k))
  tgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool), (runTgt ws 𝐄 o)[k]? = some x → U x.1 →
    ∃ z, ((runTgt ws tD oD)[σ k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1
  top : topCL code act inProgram outP 𝐄 ((yT.drop vb).take (CExpr.varKinds 𝐄).length) l =
    topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD

variable {T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD}

/-- **The map of a rotated form simulated by its disc, from the two halves** and the simulation of the map of the
form. -/
theorem NodeSimS.rotHalves {σJ σ : ℕ → ℕ} {dJ : CExpr R₀.signature} {oJD vbJD : ℕ} {lJD : H}
    (hJ : 𝐍 σJ J dJ (𝐨𝐂 + leafCount Q) oJD (𝐯𝐂 + nVars Q) vbJD (permLift (outP P) l) lJD)
    (hS : RotSidesHalf T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD)
    (hP : RotPortsHalfS T code act inProgram outP X ws passes lm U cT cD yT yD S Cq G P₁ Q J P Dd tD o vb oD vbD l lD σ) :
    𝐍 σ 𝐄 tD o oD vb vbD l lD := by
  have hJP := TSideSim.tensor hJ.toTSide hP.p
  have hC := TSideSim.tensor hP.q hJP
  have hR2 := TSideSim.comp hC hP.caps hP.band3
  refine NodeSimS.ofTSide (TSideSim.comp (TSideSim.tensor hS.sides hP.cups)
    (TSideSim.comp (TSideSim.tensor hS.g hP.ports₁) hR2 ?_) ?_) hS.src hP.tgt hP.top
  swap
  · intro k a b ha hb hua hub
    by_cases hk : k < (runTgt ws S o).length
    · exact hS.band1 k a b hk ha hb hua hub
    · exact hP.band1 k a b (by omega) ha hb hua hub
  · intro k a b ha hb hua hub
    by_cases hk : (runSrc ws Q 𝐨𝐂).length ≤ k ∧
        k < (runSrc ws Q 𝐨𝐂).length + (runSrc ws J (𝐨𝐂 + leafCount Q)).length
    · exact hS.band2 k a b hk.1 hk.2 ha hb hua hub
    · exact hP.band2 k a b (by omega) ha hb hua hub


end

end SymPlGH.Paper.Section14Record
