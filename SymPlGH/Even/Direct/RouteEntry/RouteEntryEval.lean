module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryAt
public import SymPlGH.Evaluation.Odd.Record.LiftedFlow
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEntryLiftedP

/-!
# The facts of the evaluator at a tuple from the flow condition of the walk

Lemmas 14.34, 14.36 and 14.37, at the lifts of the letters (Section 14).

The facts of the evaluator at the lifts at a tuple (`EntryEvalFacts`) hold at the island-aware flow condition of the
walk (`FlowLI`: the condition of the walk at the lifts with every reached node good, `VisitOKLI`) and the island-aware
condition on the occurrences (`CExpr.OccReadOI`: an occurrence carries positions or is read at its output, inside an
island core a decoder is read beside the identity of its leg): the flow passes to the arms (`flowLI_comp`,
`flowLI_tensor`), reaches line words (`flowLI_line`) and keeps the selected parts where the condition on the
occurrences holds (`flowLI_keeps`), and that condition passes to the arms of the nodes read in two steps and of the
tensor products (`CExpr.occReadOI_comp`, `CExpr.occReadOI_tensor`). So the facts of the evaluator are given by the
laws of the rows, the top labels and the turn coordinates, the outputs, the bank and the leaves, the condition at the
root and the facts of the record at the root (`EntryEvalFacts.ofFlowLII`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion OExpr)
open SymPlGH.Evaluation.Summation (marginal)
open scoped BigOperators

section Flow

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (X : CompressedExpansion S)
  (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop) (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)

/-- **A node of the compressed expression is good at the lifts, island-aware**: at every lift the words of its
expansion are of line letters and, where the island-aware condition of the occurrences holds (`CExpr.OccReadOI`), its
expansion keeps the selected parts. -/
def NodeOKLI (c : CExpr S) : Prop :=
  ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
    ∀ ρ : H, Line ρ E.2.2 ∧ (CExpr.OccReadOI carries isIslandC c → Keeps ρ E.2.2)

/-- **Every node the evaluator at the lifts reaches is good**: the node itself and, at a composite read in two steps
and at a tensor product, its arms. -/
def VisitOKLI : CExpr S → Prop
  | .comp f g => NodeOKLI ws carries isIslandC X Line Keeps (.comp f g) ∧
      ((isIslandC (.comp f g) || occReadNode carries f g) = false → VisitOKLI f ∧ VisitOKLI g)
  | .tensor f g => NodeOKLI ws carries isIslandC X Line Keeps (.tensor f g) ∧ VisitOKLI f ∧ VisitOKLI g
  | c => NodeOKLI ws carries isIslandC X Line Keeps c

omit [Group H] in
/-- A node all of whose reached nodes are good is good. -/
theorem nodeOKLI_of_visitOKLI : ∀ {c : CExpr S}, VisitOKLI ws carries isIslandC X Line Keeps c →
    NodeOKLI ws carries isIslandC X Line Keeps c
  | .comp _ _, h => h.1
  | .tensor _ _, h => h.1
  | .occ _, h => h
  | .read _, h => h
  | .select _, h => h
  | .table _ _ _, h => h
  | .identity _, h => h
  | .cup _, h => h
  | .cap _, h => h

variable (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) (lift : Fin n → H)

/-- **The island-aware flow condition of the evaluator at the lifts**: the condition of the walk at the lifts, with `C`
at the blocks and `C'` along the outputs of the island cores, at a node all of whose reached nodes are good. -/
def FlowLI (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel) : Prop :=
  EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift c y off ρ h s σ ∧
    VisitOKLI ws carries isIslandC X Line Keeps c

/-- **The flow condition passes from a composite read in two steps to its arms** (`hflow_comp`). -/
theorem flowLI_comp (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (_hE : CExpr.expandVars X ws (.comp f g) = some (E, ps))
    (hi : (isIslandC (.comp f g) || occReadNode carries f g) = false)
    (hf : FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift (.comp f g) y off ρ h s σ) :
    FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift f (y.take (nVars f)) off ρ h s σ ∧
      FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift g (y.drop (nVars f))
        (off + nWord f) ρ 1 1
        (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)) := by
  obtain ⟨hfl, hv⟩ := hf
  have hv' := hv.2 hi
  rw [Bool.or_eq_false_iff] at hi
  simp only [EvenProg.FlowIL, hi.1, hi.2, Bool.false_eq_true, ↓reduceIte] at hfl
  exact ⟨⟨hfl.1, hv'.1⟩, ⟨hfl.2, hv'.2⟩⟩

/-- **The flow condition passes from a tensor product to its arms at their frames** (`hflow_tensor`). -/
theorem flowLI_tensor (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (_hE : CExpr.expandVars X ws (.tensor f g) = some (E, ps))
    (hf : FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift (.tensor f g) y off ρ h s σ) :
    FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift f (y.take (nVars f)) off
        (permLift (outP g) ρ)
        (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
        (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
      FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift g (y.drop (nVars f))
        (off + nWord f) ρ h s (AL.drop (inLen ws f) σ) := by
  obtain ⟨hfl, hv⟩ := hf
  simp only [EvenProg.FlowIL] at hfl
  exact ⟨⟨hfl.2.1, hv.2.1⟩, ⟨hfl.2.2, hv.2.2⟩⟩

/-- **At every node the flow condition reaches, the words are of line letters** (`hflow_line`). -/
theorem flowLI_line (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel)
    {E : Σ u v, OExpr S u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hf : FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift c y off ρ h s σ) :
    Line ρ E.2.2 :=
  (nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps hf.2 hE ρ).1

/-- **At every node the flow condition reaches where the island-aware condition of the occurrences holds, the
selected parts are kept** (`hkeeps`). -/
theorem flowLI_keeps (c : CExpr S) (ho : CExpr.OccReadOI carries isIslandC c) {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (E, ps)) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H)
    (σ : AL.Sel)
    (hf : FlowLI code act inProgram outP ws AL HoutL carries isIslandC X Line Keeps C C' lift c y off ρ h s σ) :
    Keeps ρ E.2.2 :=
  (nodeOKLI_of_visitOKLI ws carries isIslandC X Line Keeps hf.2 hE ρ).2 ho

end Flow

section Eval

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (T : EvenTables M hsize Λ val) (carries : Fin S.coupons → Bool)
  (island : CExpr S → Bool) (hr : ∀ a, R.readerCount a ≤ d) (hrL : ∀ a, readers a ≤ d)
  (X : CompressedExpansion S) (wp : CExpr S → List ℕ) {A : SelAlg R} (Q : CExpr S → A.Sel → Prop)
  (lift : Fin n → H)
  (Cons : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → Prop)
  (Line : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop) (Keeps : H → ∀ {u v : List (Fin n)}, Expr S u v → Prop)
  (outSelL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e →
    List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a)))
  (rowL : H → ∀ {u v : List (Fin n)} (e : Expr S u v), Expr.Labels R.Perms readers e → R.Perms → H →
    ∀ tu tv : List (Σ a : Fin n, Fin (readers a)), tu.map Sigma.fst = u → tv.map Sigma.fst = v →
      Fin M.blocks → M.FullRow)
  (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop)

end Eval

end SymPlGH.Evaluation.Odd.Record
