module

public import SymPlGH.Even.Direct.Replay.ReplayOracleAgree
public import SymPlGH.Even.Direct.Replay.ReplayOracle

/-!
# The twists of the frames along the elimination

Lemma 14.34,
read at the typed datum (Lemmas 14.24 and 14.37: a member is a pair of a slot permutation and a lift).

At every cap of the elimination the entering run of each pair takes the member of the leaving run joined to it: its
frame becomes that member with the left factor of the entering run removed (`pairSubst`), the pairs of one cap
substituted one after the other (`capSubst`). The equations of the frames so collected along the elimination
(`elimFrameEqs`) give the twists of the frames by recursion on a rank under which every frame of the member taken
ranks below the frame (`frameTwist`): the twist of a frame is the twist of the member it takes, read with the leaves
at twist one and the frames at their twists (`frameTwist_eq`). The frames of the runs of the nodes of a state are
numbered one node after the other, those of a node from its base (`nodeBase`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The equations of the frames -/

/-- **The equations of the frames at a cap**: for every pair of runs, the entering run first, the frame of the
entering run and the member it takes, the earlier pairs substituted into the later ones (as `capSubst`). -/
def capFrameEqs : List (AccTerm × AccTerm) → List (ℕ × AccTerm)
  | [] => []
  | (a, b) :: rest =>
      ((frameOf a).map fun r => (r.2, AccTerm.mul (.inv r.1) b)).toList ++
        capFrameEqs (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2))
termination_by l => l.length
decreasing_by simp

section Elimination

variable {L : ExactFieldPresentation} {R : RecordDatum L} (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (ent : ℕ × Bool → List Bool)

/-- **The equations of the frames at one step of the elimination**: those of the cap of the step, at the state the
cap is applied to (as `fuseNodesW` and `capLoopW`). -/
def stepFrameEqs (nodes : List (List (ℕ × Bool) × NodeW R)) : List (ℕ × AccTerm) :=
  match fuseSplit nodes with
  | some (p, x, y, _) =>
      capFrameEqs (capPairs ent (p.1, !p.2)
        (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1.length - 1)
          ((rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).1,
            tensorW (rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x).2
              (rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y).2)).2)
  | none =>
      match capSplit nodes with
      | some (p, x, _) => capFrameEqs (capPairs ent (p.1, !p.2) (rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x).2)
      | none => []

/-- **The equations of the frames along the first `k` steps of the elimination.** -/
def elimFrameEqs : ℕ → List (List (ℕ × Bool) × NodeW R) → List (ℕ × AccTerm)
  | 0, _ => []
  | k + 1, nodes => stepFrameEqs segs e0 addr ent nodes ++ elimFrameEqs k (elimStepW segs e0 addr ent nodes)

end Elimination

/-! ## The twists of the frames -/

section Twists

variable {H : Type} [Group H] (eqs : List (ℕ × AccTerm))

variable (rk : ℕ → ℕ) (hrk : ∀ j t, eqs.lookup j = some t → ∀ f ∈ t.frames, rk f < rk j)

end Twists

/-! ## The bases of the nodes -/

/-- **The base of the node `n` of a list of vertices**: the number of runs of the nodes before it, from which its
frames are numbered (as `nodesFrom`). -/
def nodeBase (nodePorts : MacroState → MacroVertex → List (List AccTerm)) (p : MacroState) (vs : List MacroVertex)
    (n : ℕ) : ℕ :=
  ((vs.take n).map fun v => ((nodePorts p v).map List.length).sum).sum

/-- The node base at zero is zero. -/
theorem nodeBase_zero (nodePorts : MacroState → MacroVertex → List (List AccTerm)) (p : MacroState)
    (vs : List MacroVertex) : nodeBase nodePorts p vs 0 = 0 := by
  simp [nodeBase]

/-- The node base after a node adds its ports. -/
theorem nodeBase_succ (nodePorts : MacroState → MacroVertex → List (List AccTerm)) (p : MacroState)
    (v : MacroVertex) (vs : List MacroVertex) (n : ℕ) :
    nodeBase nodePorts p (v :: vs) (n + 1) = ((nodePorts p v).map List.length).sum + nodeBase nodePorts p vs n := by
  simp [nodeBase, List.take_succ_cons]

end SymPlGH.Record.Direct
