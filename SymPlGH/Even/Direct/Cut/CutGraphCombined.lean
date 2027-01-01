module

public import SymPlGH.Even.Direct.Cut.CutGraphTerminal
public import SymPlGH.Even.Direct.Replay.ReplayOracleLift

/-!
# The elimination run on the oracle, on the inputs and on the tracked prefixes together

Lemma 14.23 (the snake of the elimination), Lemmas 14.23, 14.34 and 14.37
(Section 15).

The instrumented elimination of a state is run three times on one sequence of rows: on the oracle values
(`eliminateW` with the node turns), on the inputs of the transports (`eliminateW` with the node inputs) and on the
tracked prefixes and origins (`eliminateKt`). The three runs are the projections of one run on triples
(`eliminateC`), since the steps of the elimination read the rows only (`rotKW_fst`, `rotKKt_fst`).

A substitution of the frames at a cap is an evaluation at the frames pulled back through it (`eval_capSubst`): the
frame of the entering run of every pair takes the value of `P⁻¹ b` at the pulled back frames of the later pairs
(`capPb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The frames pulled back through a cap -/

section Pullback

variable {G : Type} [Group G] (leaf : ℕ → G)

/-- **The frames pulled back through the substitution of a pair**: the frame of the entering run takes the value of
`P⁻¹ b`. -/
def pairPb (a b : AccTerm) (fr : ℕ → G) : ℕ → G :=
  match frameOf a with
  | some (P, j) => Function.update fr j ((AccTerm.mul (.inv P) b).eval leaf fr)
  | none => fr

/-- Evaluating a pair substitution is evaluating at the pulled-back frame. -/
theorem eval_pairSubst (a b c : AccTerm) (fr : ℕ → G) :
    (pairSubst a b c).eval leaf fr = c.eval leaf (pairPb leaf a b fr) := by
  unfold pairSubst pairPb
  rcases frameOf a with _ | ⟨P, j⟩
  · rfl
  · exact AccTerm.eval_subst leaf fr j _ c

/-- **The frames pulled back through the substitutions of a cap**, the pairs one after the other. -/
def capPb : List (AccTerm × AccTerm) → (ℕ → G) → ℕ → G
  | [], fr => fr
  | (a, b) :: rest, fr => pairPb leaf a b (capPb (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) fr)
termination_by l => l.length
decreasing_by simp

/-- The cap pullback of a list headed by a pair pulls back the pair after substituting it into the
rest. -/
theorem capPb_cons (a b : AccTerm) (rest : List (AccTerm × AccTerm)) (fr : ℕ → G) :
    capPb leaf ((a, b) :: rest) fr =
      pairPb leaf a b (capPb leaf (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) fr) := by
  rw [capPb]

/-- **A substitution of the frames of a cap is the evaluation at the frames pulled back through it.** -/
theorem eval_capSubst : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → ∀ (c : AccTerm) (fr : ℕ → G),
    (capSubst ps c).eval leaf fr = c.eval leaf (capPb leaf ps fr)
  | _, [], _, c, fr => by rw [capSubst_nil, capPb]; rfl
  | 0, _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, h, c, fr => by
      rw [capSubst_cons, Function.comp_apply, capPb_cons,
        eval_capSubst n _ (by simp at h ⊢; omega) (pairSubst a b c) fr, eval_pairSubst]

/-- Evaluating a cap substitution is evaluating at the cap pullback. -/
theorem eval_capSubst' (ps : List (AccTerm × AccTerm)) (c : AccTerm) (fr : ℕ → G) :
    (capSubst ps c).eval leaf fr = c.eval leaf (capPb leaf ps fr) :=
  eval_capSubst leaf ps.length ps le_rfl c fr

end Pullback

/-! ## The rows of the steps -/

section Rows

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Rotating a node with words rotates its row. -/
theorem rotKW_fst (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ) (k : ℕ)
    (x : List (ℕ × Bool) × NodeW R) : (rotKW segs e0 addr k x).1 = x.1.rotate k := by
  have h := congrArg Prod.fst (rotKW_map segs e0 addr k x)
  simp only [mapSnd] at h
  rw [h, rotK_fst]

variable (Dd : ReplayDeco) (p : MacroState) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The tracking rotation projects to the rotation. -/
theorem rotKKt_map : ∀ (k : ℕ) (x : List (ℕ × Bool) × NodeKt R),
    mapSnd Prod.fst (rotKKt e0 addr k x) = rotK e0 addr k (mapSnd Prod.fst x)
  | 0, _ => rfl
  | _ + 1, ([], _) => rfl
  | k + 1, (q :: row, c) => by
      rw [rotKKt, rotKKt_map k]
      rfl

/-- The tracking rotation rotates the row. -/
theorem rotKKt_fst (k : ℕ) (x : List (ℕ × Bool) × NodeKt R) : (rotKKt e0 addr k x).1 = x.1.rotate k := by
  have h := congrArg Prod.fst (rotKKt_map e0 addr k x)
  simp only [mapSnd] at h
  rw [h, rotK_fst]

end Rows

/-! ## The three runs together -/

section Combined

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- A node of the three runs: the oracle values, the inputs and the tracked prefixes and origins. -/
abbrev NodeC (R : RecordDatum L) := NodeW R × NodeW R × NodeKt R

variable (NT : NodeTables R.signature) (Dd : ReplayDeco) (p : MacroState) (segs : ℕ → List (ℕ × Bool))
  (ent : ℕ × Bool → List Bool) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The fusion of two nodes of the three runs. -/
def fuseC (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeC R) : List (ℕ × Bool) × NodeC R :=
  ((fuseNodesW segs e0 addr ent e b (x.1, x.2.1) (y.1, y.2.1)).1,
    ((fuseNodesW segs e0 addr ent e b (x.1, x.2.1) (y.1, y.2.1)).2,
      (fuseNodesW segs e0 addr ent e b (x.1, x.2.2.1) (y.1, y.2.2.1)).2,
      (fuseNodesKt NT Dd p e0 addr e b (x.1, x.2.2.2) (y.1, y.2.2.2)).2))

/-- The cap of a loop of the three runs. -/
def capLoopC (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeC R) : List (ℕ × Bool) × NodeC R :=
  ((capLoopW segs e0 addr ent e b (x.1, x.2.1)).1,
    ((capLoopW segs e0 addr ent e b (x.1, x.2.1)).2, (capLoopW segs e0 addr ent e b (x.1, x.2.2.1)).2,
      (capLoopKt NT Dd p e0 addr e b (x.1, x.2.2.2)).2))

/-- One step of the elimination of the three runs. -/
def elimStepC (nodes : List (List (ℕ × Bool) × NodeC R)) : List (List (ℕ × Bool) × NodeC R) :=
  match fuseSplit nodes with
  | some (q, x, y, rest) => fuseC NT Dd p segs ent e0 addr q.1 q.2 x y :: rest
  | none =>
    match capSplit nodes with
    | some (q, x, rest) => capLoopC NT Dd p segs ent e0 addr q.1 q.2 x :: rest
    | none => nodes

/-- `k` steps of the elimination of the three runs. -/
def eliminateC : ℕ → List (List (ℕ × Bool) × NodeC R) → List (List (ℕ × Bool) × NodeC R)
  | 0, nodes => nodes
  | k + 1, nodes => eliminateC k (elimStepC NT Dd p segs ent e0 addr nodes)

/-- The row of fused nodes with words, in closed form. -/
theorem fuseNodesW_fst (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeW R) :
    (fuseNodesW segs e0 addr ent e b x y).1 =
      ((x.1.rotate (x.1.idxOf (e, b) + 1) ++ y.1.rotate (y.1.idxOf (e, !b))).rotate
        ((x.1.rotate (x.1.idxOf (e, b) + 1)).length - 1)).drop 2 := by
  simp only [fuseNodesW, rotKW_fst]

/-- The row of tracked fused nodes, in closed form. -/
theorem fuseNodesKt_fst (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeKt R) :
    (fuseNodesKt NT Dd p e0 addr e b x y).1 =
      ((x.1.rotate (x.1.idxOf (e, b) + 1) ++ y.1.rotate (y.1.idxOf (e, !b))).rotate
        ((x.1.rotate (x.1.idxOf (e, b) + 1)).length - 1)).drop 2 := by
  simp only [fuseNodesKt, rotKKt_fst]

/-- Capping a loop of a node with words drops the two capped ports. -/
theorem capLoopW_fst (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeW R) :
    (capLoopW segs e0 addr ent e b x).1 = (x.1.rotate (x.1.idxOf (e, b))).drop 2 := by
  simp only [capLoopW, rotKW_fst]

/-- Capping a loop of a tracked node drops the two capped ports. -/
theorem capLoopKt_fst (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeKt R) :
    (capLoopKt NT Dd p e0 addr e b x).1 = (x.1.rotate (x.1.idxOf (e, b))).drop 2 := by
  simp only [capLoopKt, rotKKt_fst]

/-- The projection of the three runs on the oracle values. -/
abbrev projW (x : List (ℕ × Bool) × NodeC R) : List (ℕ × Bool) × NodeW R := (x.1, x.2.1)

/-- The projection of the three runs on the inputs. -/
abbrev projI (x : List (ℕ × Bool) × NodeC R) : List (ℕ × Bool) × NodeW R := (x.1, x.2.2.1)

/-- The projection of the three runs on the tracked prefixes and origins. -/
abbrev projK (x : List (ℕ × Bool) × NodeC R) : List (ℕ × Bool) × NodeKt R := (x.1, x.2.2.2)

/-- **One step of the three runs projects to one step of each run.** -/
theorem elimStepC_proj (nodes : List (List (ℕ × Bool) × NodeC R)) :
    (elimStepC NT Dd p segs ent e0 addr nodes).map projW = elimStepW segs e0 addr ent (nodes.map projW) ∧
      (elimStepC NT Dd p segs ent e0 addr nodes).map projI = elimStepW segs e0 addr ent (nodes.map projI) ∧
      (elimStepC NT Dd p segs ent e0 addr nodes).map projK = elimStepKt NT Dd p e0 addr (nodes.map projK) := by
  have hW : nodes.map projW = nodes.map (mapSnd Prod.fst) := rfl
  have hI : nodes.map projI = nodes.map (mapSnd fun c => c.2.1) := rfl
  have hK : nodes.map projK = nodes.map (mapSnd fun c => c.2.2) := rfl
  unfold elimStepC elimStepW elimStepKt
  rw [hW, hI, hK, fuseSplit_mapSnd, fuseSplit_mapSnd, fuseSplit_mapSnd]
  rcases hf : fuseSplit nodes with _ | ⟨q, x, y, rest⟩
  · simp only [Option.map_none]
    rw [capSplit_mapSnd, capSplit_mapSnd, capSplit_mapSnd]
    rcases hc : capSplit nodes with _ | ⟨q, x, rest⟩
    · simp
    · simp only [Option.map_some, List.map_cons]
      refine ⟨rfl, ?_, ?_⟩
      · congr 1
        show (_, _) = _
        refine Prod.ext ?_ rfl
        simp only [capLoopC]
        rw [capLoopW_fst, capLoopW_fst]
      · congr 1
        show (_, _) = _
        refine Prod.ext ?_ rfl
        simp only [capLoopC]
        rw [capLoopW_fst, capLoopKt_fst]
  · simp only [Option.map_some, List.map_cons]
    refine ⟨rfl, ?_, ?_⟩
    · congr 1
      show (_, _) = _
      refine Prod.ext ?_ rfl
      simp only [fuseC]
      rw [fuseNodesW_fst, fuseNodesW_fst]
    · congr 1
      show (_, _) = _
      refine Prod.ext ?_ rfl
      simp only [fuseC]
      rw [fuseNodesW_fst, fuseNodesKt_fst]

/-- **The three runs project to the three eliminations.** -/
theorem eliminateC_proj : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeC R)),
    (eliminateC NT Dd p segs ent e0 addr k nodes).map projW = eliminateW segs e0 addr ent k (nodes.map projW) ∧
      (eliminateC NT Dd p segs ent e0 addr k nodes).map projI = eliminateW segs e0 addr ent k (nodes.map projI) ∧
      (eliminateC NT Dd p segs ent e0 addr k nodes).map projK = eliminateKt NT Dd p e0 addr k (nodes.map projK)
  | 0, nodes => by
      refine ⟨?_, ?_, ?_⟩ <;> rfl
  | k + 1, nodes => by
      obtain ⟨h1, h2, h3⟩ := elimStepC_proj NT Dd p segs ent e0 addr nodes
      obtain ⟨g1, g2, g3⟩ := eliminateC_proj k (elimStepC NT Dd p segs ent e0 addr nodes)
      refine ⟨?_, ?_, ?_⟩
      · rw [eliminateC, eliminateW, g1, h1]
      · rw [eliminateC, eliminateW, g2, h2]
      · rw [eliminateC, eliminateKt, g3, h3]

end Combined

end CutGraph

end SymPlGH.Record.Direct
