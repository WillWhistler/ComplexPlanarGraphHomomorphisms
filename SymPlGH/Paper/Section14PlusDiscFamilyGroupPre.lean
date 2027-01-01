module

public import SymPlGH.Paper.Section14PlusDiscFamilyNodeJoin
public import SymPlGH.Paper.Section14PlusDiscFamilyNodeLeaves

/-!
# Simulating an initial identity at a port

The initial identity on the expansion side is represented by the actual
source letters of the following expression on the disc side.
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
  {passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop} {l l' : H} {cT cD : CExpr R₀.signature}
  {lm : ℕ × ℕ → ℕ × ℕ} {U : ℕ × ℕ → Prop} {p : ℕ × Bool}
  {f f' : CExpr R₀.signature} {o o' vb vb' i : ℕ} {yT yD : List (Fin d)}

set_option quotPrecheck false
set_option hygiene false

local notation "𝐍" => NodeSim T code act inProgram outP X ws passes lm U cT cD yT yD

/-- Removing an initial identity from a port uses its source lookup for the new band. -/
theorem NodeSim.wirePreIdent (hf : 𝐍 f f' (o + 1) o' vb vb' l l')
    (ht : PosAt cT (.comp (.identity p) f) o i vb)
    (hact : ∀ t, act t 1 = 1) (hfree : OccFree f = true) (hfree' : OccFree f' = true)
    (hmap : ∀ (j : ℕ) (x : (ℕ × ℕ) × Bool), (runSrc ws (.identity p : CExpr R₀.signature) o)[j]? = some x → U x.1 →
      ((runSrc ws f' o')[j]?).map Prod.fst = some (lm x.1)) :
    𝐍 (.comp (.identity p) f) f' o o' vb vb' l l' where
  src j x hx hu := by
    refine ⟨lm x.1, hmap j x hx hu, WireMove.refl _, ?_⟩
    rw [movesPerm_srcMoves_occFree T code act inProgram outP X ws hact f' hfree']
    rfl
  tgt j x hx hu := hf.tgt j x hx hu
  top := by
    rw [topCL_occFree code act inProgram outP hact _ (by simp [OccFree, hfree]),
      topCL_occFree code act inProgram outP hact f' hfree']
  bands n A B k a b hi ha hb hua hub := by
    cases n with
    | zero =>
      simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [List.getElem?_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨b', hb', hw, -⟩ := hf.src k z hz hub
      rw [hmap k x hx hua, Option.some.injEq] at hb'
      rw [compMoves, List.getD_cons_zero,
        movesPerm_srcMoves_occFree T code act inProgram outP X ws hact f hfree, hb']
      exact hw
    | succ n =>
      rw [compPairs, List.getElem?_cons_succ] at hi
      rw [compMoves, List.getD_cons_succ]
      exact hf.bands n A B k a b hi ha hb hua hub
  leaves st x z hs hn hlo hhi hx hz := by
    by_cases h : x.1 < o + 1
    · exact (noLeafStepAt ht.compL (by simp [leavesFrom]) hs hn hlo h).elim
    · simp only [leafCount] at hhi
      exact hf.leaves st x z hs hn (by omega) (by omega) hx hz


end SymPlGH.Paper.Section14Record
