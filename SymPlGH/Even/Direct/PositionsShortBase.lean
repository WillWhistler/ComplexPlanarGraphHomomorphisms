module

public import SymPlGH.Even.Direct.PositionsShortElim
public import SymPlGH.Even.Direct.PositionsShortFlow
public import SymPlGH.Even.Direct.Replay.ReplayOracleFinal
public import SymPlGH.Even.Direct.Replay.ReplayOracleAssemble

/-!
# The short forms at the start of the elimination and at its end

Lemma 14.34. When every member of every node of a state has a
structural short form within `S0` (`ShortForm`), the nodes ranked as in the oracle of the state (`NodeRankAbsR`), the
instrumented elimination starts with short members (`nodeShort_nodesFrom`): an entering run is its own frame or a read
unit, a leaving run reads only frames of entering runs of smaller rank, whose heights lie below the potential of its
rank as soon as the potential counts the ranks of its node, and an oracle value lies at a band at most `H`. The
elimination keeps this (`nodesShort_eliminateW`), so every member of every oracle value of the compiled expression has
a representative free of frames of size at most `c H + M` (`finalW_members_short`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Short forms as bands -/

section Bands

variable {h : ℕ → ℕ} {c : ℕ}

/-- A shifted structural short form is a structural short form of the shifted term. -/
theorem ShortForm.shiftFrame {S : ℕ} {m : AccTerm} (hm : ShortForm S m) (b : ℕ) :
    ShortForm S (AccTerm.shiftFrame b m) := by
  obtain ⟨U, ε, hU, he, hs, hf⟩ := hm
  refine ⟨U, ε.map (· + b), hU, fun leaf fr => ?_, hs, ?_⟩
  · rw [AccTerm.eval_shiftFrame, he leaf, eval_frameFree hU leaf (fun j => fr (j + b)) fr]
    cases ε <;> rfl
  · rw [frames_shiftFrame, hf]
    cases ε <;> rfl

/-- **A structural short form is short at every band above the heights of the frames of the term.** -/
theorem ShortForm.short {S M top : ℕ} {m : AccTerm} (hm : ShortForm S m) (hS : S ≤ M)
    (htop : ∀ j ∈ AccTerm.frames m, h j ≤ top) : Short h c M top m := by
  obtain ⟨U, ε, hU, he, hs, hf⟩ := hm
  refine ⟨U, ε, hU, he, ?_⟩
  cases ε with
  | none => simp only [Option.elim, Nat.mul_zero]; omega
  | some j =>
      have := Nat.mul_le_mul_left c (htop j (by rw [hf]; simp))
      simp only [Option.elim]
      omega

end Bands

/-! ## The start of the elimination -/

section Start

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

variable (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (segs : ℕ → List (ℕ × Bool))

/-- **The nodes of a state are ranked with distinct frames** (the start of the instrumented elimination). -/
theorem nInv_stateNodesW (p : MacroState)
    (lens : ∀ v ∈ p.1.2.2, List.Forall₂ (fun q ms => ms.length = (segs q.1).length) v.2 (nodePorts p v))
    (hrank : ∀ v ∈ p.1.2.2, NodeRankAbsR ent rr segs rd v.2 (nodePorts p v)) :
    NInv ent rd (rankFrom (runCount nodePorts p) (fun v j => (runRanks rr segs v.2).getD j 0) 0 p.1.2.2) rr segs
      (stateNodesW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p) :=
  (nInv_nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried ent rd rr segs p
    (fun v j => (runRanks rr segs v.2).getD j 0) 0 p.1.2.2 fun v hv => by
      have lv := lens v hv
      obtain ⟨rk, bd⟩ := nodeRank_rankInv ent rr segs rd
        (x := nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) lv (hrank v hv)
      have hcnt : runTotal segs v.2 = runCount nodePorts p v := sum_lens segs lv
      exact ⟨lv, rk, fun ms hms m hm f hf => hcnt ▸ bd ms hms m hm f hf⟩).1

variable (pot : ℕ → ℕ) (c : ℕ)

variable (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)

end Start

end SymPlGH.Record.Direct
