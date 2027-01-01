module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeJoin
public import SymPlGH.Paper.Section14PlusDiscRotTgt
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigAlg
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandStripRoot

/-!
# The matching of juxtapositions and tensor products of nodes (Section 14.10, Lemma 14.47)

The disc of a juxtaposition or of a tensor product of two nodes is the local disc around the two discs, whose term is
`T_{Δ_a} ⊗ (T_{Δ_b} ⊗ 1)`, the last factor the identity of the empty string; the local tensor in the port of a tensor
product of maps is the tensor product of the two. The expansion `D⁺` has `x ⊗ y` at both.

* `NodeSim.tensorFreeR`: a second arm of the part of `cD` without occurrences and variables changes nothing,
  the part of `cD` before it being matched at the lift past it;
* `NodeSim.juxtDisc`: the disc of a juxtaposition or of a tensor product of maps from the matchings of the discs of
  the two nodes;
* `NodeSim.mtensorPort`: the local tensor in the port of a tensor product of maps from those of the two nodes;
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr R₀.signature → H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {g g' E : CExpr R₀.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U c c' y y'

/-- **A second arm without occurrences and variables on the side of `cD`**: a matching of `g` with `g'` at
the lift of `g'` past `E` is a matching of `g` with `g' ⊗ E`. -/
theorem NodeSim.tensorFreeR (hact : ∀ t, act t 1 = 1) (hfree : OccFree E = true) (hnv : nVars E = 0)
    (hg : 𝐍 g g' o o' vb vb' l (permLift (outP E) l')) :
    𝐍 g (.tensor g' E) o o' vb vb' l l' where
  src j x hx hu := by
    obtain ⟨z, hz, hw, hm⟩ := hg.src j x hx hu
    have hj : j < (runSrc ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, ?_, hw, ?_⟩
    · rw [runSrc, List.getElem?_append_left hj]
      exact hz
    · rw [hm, movesPerm_srcMoves_tensor T code act inProgram outP X ws l' g' E vb' y' j
        (by rwa [length_runSrc] at hj), armMove_occFree T code act inProgram outP X ws hact g' E hfree, mul_one]
  tgt k x hx hu := by
    obtain ⟨z, hz, hw⟩ := hg.tgt k x hx hu
    have hk : k < (runTgt ws g' o').length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hz
      cases hz
    refine ⟨z, ?_, hw⟩
    rw [runTgt, List.getElem?_append_left hk]
    exact hz
  top := by
    have h := hg.top
    have hnv' : (CExpr.varKinds E).length = 0 := hnv
    simp only [topCL, CExpr.varKinds, List.length_append, hnv', Nat.add_zero, List.take_take, min_self,
      topCL_occFree code act inProgram outP hact E hfree, hact, mul_one]
    exact h
  bands := hg.bands
  leaves := hg.leaves

end Generic

section Plus

variable {P : PlusData} {Cat : PlusCatalogue P} {ws₀ : WordProgram}
  {RT : RecordDatum P.L} {H : Type} [Group H]
  {T : LiftedLetters RT P.R.letters H} {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms}
  {inProgram outP : CExpr P.R.signature → H} {X : CompressedExpansion P.R.signature}
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {c c' : CExpr P.R.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop}
  {x x' z z' : CExpr P.R.signature} {o o' vb vb' : ℕ} {y y' : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐖" => Cat.plusProgram ws₀
local notation "𝐍" => NodeSim T code act inProgram outP X 𝐖 passes lm U c c' y y'
local notation "𝐞" => Cat.idPorts ws₀ []

/-- **The disc of a juxtaposition or of a tensor product of maps**: `x ⊗ z` of `D⁺` matched with the term
`x' ⊗ (z' ⊗ 1)` of the disc, the last factor the identity of the empty string, from the matchings of `x` with `x'` and
of `z` with `z'` at the lifts of the tensor product (`NodeSim.wireTensor`). -/
theorem NodeSim.juxtDisc (hact : ∀ t, act t 1 = 1)
    (hx : 𝐍 x x' o o' vb vb' (permLift (outP z) l) (permLift (outP (.tensor z' 𝐞)) l'))
    (hz : 𝐍 z z' (o + leafCount x) (o' + leafCount x') (vb + nVars x) (vb' + nVars x') l (permLift (outP 𝐞) l'))
    (hletters : inLettersC X 𝐖 x = inLettersC X 𝐖 x')
    (hout : (outLettersC X 𝐖 x).length = (outLettersC X 𝐖 x').length)
    (hlift : permLift (inProgram x) (permLift (outP z) l) =
      permLift (inProgram x') (permLift (outP (.tensor z' 𝐞)) l'))
    (htwist : permTwist (inProgram x) (outP x) (permLift (outP z) l) =
      permTwist (inProgram x') (outP x') (permLift (outP (.tensor z' 𝐞)) l')) :
    𝐍 (.tensor x z) (.tensor x' (.tensor z' 𝐞)) o o' vb vb' l l' := by
  refine NodeSim.wireTensor hx ?_ hletters hout hlift htwist
  exact NodeSim.tensorFreeR hact (occFree_idPorts Cat ws₀ []) (by simp [nVars])
    hz

/-- **The local tensor in the port of a tensor product of maps**: `x ⊗ z` matched with `x' ⊗ z'` from the matchings of
the two arms (`NodeSim.wireTensor`). -/
theorem NodeSim.mtensorPort
    (hx : 𝐍 x x' o o' vb vb' (permLift (outP z) l) (permLift (outP z') l'))
    (hz : 𝐍 z z' (o + leafCount x) (o' + leafCount x') (vb + nVars x) (vb' + nVars x') l l')
    (hletters : inLettersC X 𝐖 x = inLettersC X 𝐖 x')
    (hout : (outLettersC X 𝐖 x).length = (outLettersC X 𝐖 x').length)
    (hlift : permLift (inProgram x) (permLift (outP z) l) = permLift (inProgram x') (permLift (outP z') l'))
    (htwist : permTwist (inProgram x) (outP x) (permLift (outP z) l) =
      permTwist (inProgram x') (outP x') (permLift (outP z') l')) :
    𝐍 (.tensor x z) (.tensor x' z') o o' vb vb' l l' :=
  NodeSim.wireTensor hx hz hletters hout hlift htwist

end Plus

end SymPlGH.Paper.Section14Record
