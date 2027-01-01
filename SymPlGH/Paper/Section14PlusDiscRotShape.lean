module

public import SymPlGH.Paper.Section14PlusDiscTSide

/-!
# The simulation at the shape of the expansion of the map of a rotated form (Section 14.10, Lemma 14.47)

The expansion of the map of a rotated form `.rotMap tR tL j k` is `A ; (B ; ((1_Q ⊗ (x_J ⊗ 1_P)) ; D))`: the cups of
the dual ports beside the identities of the sources of the sides (`A`), the sides with the identities of the ports
(`B`), the map of the form `x_J` between the identities of the dual ports and of the ports, and the caps of the ports
beside the identities of the rest of the target (`D`). When the steps of the parts `A`, `B`, `1_Q`, `1_P`, `D` are
matched in the disc, the map of the form is simulated by its disc, the bands between the layers are matched with their
moves, and the boundary and the top label agree, the node is simulated by its disc (`nodeSim_rotShape`).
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
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {cT cD : CExpr R₀.signature} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓" => TSideSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD
local notation "𝐰" => WireMove T code act inProgram outP X ws passes 1 cD yD
local notation "𝐬" => srcMoves T code act inProgram outP X ws

/-- **The map of a rotated form simulated by its disc, from its parts.** -/
theorem nodeSim_rotShape {A B Q J P Dd dJ tD : CExpr R₀.signature} {o vb oD vbD oJD vbJD : ℕ} {l lD lJD : H}
    (hA : 𝐓 A o vb l) (hB : 𝐓 B (o + leafCount A) (vb + nVars A) l)
    (hQ : 𝐓 Q (o + leafCount A + leafCount B) (vb + nVars A + nVars B) (permLift (outP (.tensor J P)) l))
    (hJ : 𝐍 J dJ (o + leafCount A + leafCount B + leafCount Q) oJD (vb + nVars A + nVars B + nVars Q) vbJD
      (permLift (outP P) l) lJD)
    (hP : 𝐓 P (o + leafCount A + leafCount B + leafCount Q + leafCount J)
      (vb + nVars A + nVars B + nVars Q + nVars J) l)
    (hD : 𝐓 Dd (o + leafCount A + leafCount B + leafCount (.tensor Q (.tensor J P)))
      (vb + nVars A + nVars B + nVars (.tensor Q (.tensor J P))) l)
    (hb1 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt ws A o).map Prod.fst)[k]? = some a →
      ((runSrc ws (.comp B (.comp (.tensor Q (.tensor J P)) Dd)) (o + leafCount A)).map Prod.fst)[k]? = some b →
      U a → U b → 𝐰 (lm a) (lm b)
        (movesPerm (𝐬 l (.comp B (.comp (.tensor Q (.tensor J P)) Dd)) (vb + nVars A) yT k)))
    (hb2 : ∀ (k : ℕ) (a b : ℕ × ℕ), ((runTgt ws B (o + leafCount A)).map Prod.fst)[k]? = some a →
      ((runSrc ws (.comp (.tensor Q (.tensor J P)) Dd) (o + leafCount A + leafCount B)).map Prod.fst)[k]? = some b →
      U a → U b → 𝐰 (lm a) (lm b)
        (movesPerm (𝐬 l (.comp (.tensor Q (.tensor J P)) Dd) (vb + nVars A + nVars B) yT k)))
    (hb3 : ∀ (k : ℕ) (a b : ℕ × ℕ),
      ((runTgt ws (.tensor Q (.tensor J P)) (o + leafCount A + leafCount B)).map Prod.fst)[k]? = some a →
      ((runSrc ws Dd (o + leafCount A + leafCount B + leafCount (.tensor Q (.tensor J P)))).map Prod.fst)[k]? =
        some b → U a → U b →
      𝐰 (lm a) (lm b) (movesPerm (𝐬 l Dd (vb + nVars A + nVars B + nVars (.tensor Q (.tensor J P))) yT k)))
    (hsrc : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool),
      (runSrc ws (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd))) o)[j]? = some x → U x.1 →
      ∃ z, ((runSrc ws tD oD)[j]?).map Prod.fst = some z ∧ 𝐰 z (lm x.1) 1 ∧
        movesPerm (𝐬 l (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd))) vb yT j) =
          movesPerm (𝐬 lD tD vbD yD j))
    (htgt : ∀ (k : ℕ) (x : (ℕ × ℕ) × Bool),
      (runTgt ws (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd))) o)[k]? = some x → U x.1 →
      ∃ z, ((runTgt ws tD oD)[k]?).map Prod.fst = some z ∧ 𝐰 (lm x.1) z 1)
    (htop : topCL code act inProgram outP (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd)))
        ((yT.drop vb).take (CExpr.varKinds (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd)))).length) l =
      topCL code act inProgram outP tD ((yD.drop vbD).take (CExpr.varKinds tD).length) lD) :
    𝐍 (.comp A (.comp B (.comp (.tensor Q (.tensor J P)) Dd))) tD o oD vb vbD l lD := by
  have hJP : 𝐓 (.tensor J P) (o + leafCount A + leafCount B + leafCount Q) (vb + nVars A + nVars B + nVars Q) l :=
    TSideSim.tensor hJ.toTSide hP
  have hC : 𝐓 (.tensor Q (.tensor J P)) (o + leafCount A + leafCount B) (vb + nVars A + nVars B) l :=
    TSideSim.tensor hQ hJP
  have hR2 : 𝐓 (.comp (.tensor Q (.tensor J P)) Dd) (o + leafCount A + leafCount B) (vb + nVars A + nVars B) l :=
    TSideSim.comp hC hD hb3
  have hR1 : 𝐓 (.comp B (.comp (.tensor Q (.tensor J P)) Dd)) (o + leafCount A) (vb + nVars A) l :=
    TSideSim.comp hB hR2 hb2
  exact NodeSim.ofTSide (TSideSim.comp hA hR1 hb1) hsrc htgt htop

end SymPlGH.Paper.Section14Record
