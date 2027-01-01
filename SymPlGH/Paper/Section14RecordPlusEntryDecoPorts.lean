module

public import SymPlGH.Even.Direct.RecordTextVariables

/-!
# The expansion read on other nodes of the same words (Section 14.10, Lemma 14.47)

A compressed expression reads its program only through the words at its ports. Renaming every port of an expression
(`CExpr.mapPorts`) to a port of another program with the same word keeps its expansion and the coordinates of its
variables (`expandVars_mapPorts`), and it keeps the kinds of its variables (`varKinds_mapPorts`). So the expansion
`D⁺` may be read over a program in which every run has a leaf of its own, the program on which the names of the
letters are given by the decorations.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n}

/-- **A compressed expression with renamed ports**: every port of a table coupon, an identity, a cup and a cap is
renamed by `r`. -/
def _root_.SymPlGH.Record.Direct.CExpr.mapPorts (r : ℕ × Bool → ℕ × Bool) : CExpr S → CExpr S
  | .occ k => .occ k
  | .read a => .read a
  | .table l s t => .table l (r s) (r t)
  | .identity w => .identity (r w)
  | .cup w => .cup (r w)
  | .cap w => .cap (r w)
  | .select ls => .select ls
  | .comp f g => .comp (f.mapPorts r) (g.mapPorts r)
  | .tensor f g => .tensor (f.mapPorts r) (g.mapPorts r)

variable (X : CompressedExpansion S) {ws ws' : WordProgram} {r : ℕ × Bool → ℕ × Bool}

/-- **Renaming the ports onto ports of the same words keeps the expansion** and the coordinates of the variables. -/
theorem expandVars_mapPorts (hr : ∀ q, portWordAt ws' (r q) = portWordAt ws q) :
    ∀ c : CExpr S, CExpr.expandVars X ws' (c.mapPorts r) = CExpr.expandVars X ws c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ s t => by
      simp only [CExpr.mapPorts, CExpr.expandVars]
      rw [hr s, hr t]
  | .identity w => by
      simp only [CExpr.mapPorts, CExpr.expandVars]
      rw [hr w]
  | .cup w => by
      simp only [CExpr.mapPorts, CExpr.expandVars]
      rw [hr w]
  | .cap w => by
      simp only [CExpr.mapPorts, CExpr.expandVars]
      rw [hr w]
  | .select _ => rfl
  | .comp f g => by
      simp only [CExpr.mapPorts, CExpr.expandVars, expandVars_mapPorts hr f, expandVars_mapPorts hr g]
  | .tensor f g => by
      simp only [CExpr.mapPorts, CExpr.expandVars, expandVars_mapPorts hr f, expandVars_mapPorts hr g]

/-- Renaming the ports keeps the kinds of the variables. -/
theorem varKinds_mapPorts (r : ℕ × Bool → ℕ × Bool) :
    ∀ c : CExpr S, CExpr.varKinds (c.mapPorts r) = CExpr.varKinds c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp f g => congrArg₂ (· ++ ·) (varKinds_mapPorts r f) (varKinds_mapPorts r g)
  | .tensor f g => congrArg₂ (· ++ ·) (varKinds_mapPorts r f) (varKinds_mapPorts r g)

/-- **A port renaming onto a program of the same words**: the renamed node of a port has the same word, a dual port
the renamed node read as its dual. -/
theorem portWordAt_of_word {f : ℕ → ℕ} (hf : ∀ i, ws'.word (f i) = ws.word i) (q : ℕ × Bool) :
    portWordAt ws' (f q.1, q.2) = portWordAt ws q := by
  unfold portWordAt
  simp only [hf]

/-- Renaming the nodes of the ports onto nodes of the same words keeps the expansion. -/
theorem expandVars_mapNodes {f : ℕ → ℕ} (hf : ∀ i, ws'.word (f i) = ws.word i) (c : CExpr S) :
    CExpr.expandVars X ws' (c.mapPorts fun q => (f q.1, q.2)) = CExpr.expandVars X ws c :=
  expandVars_mapPorts X (portWordAt_of_word hf) c

end SymPlGH.Paper.Section14Record
