module

public import SymPlGH.Paper.Section14PlusDiscFamilyVarLocal
public import SymPlGH.Paper.Section14PlusDiscFamilyVarShift
public import SymPlGH.Paper.Section14PlusDiscFamilyVarBudget

/-!
# Computing the variable indices of a C1 site from symbolic tokens

The budget for printing an interval is the list of variable kinds itself.
Every variable is contributed by a local tensor. This bound is available even
on arbitrary program inputs. No expanded ports are constructed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

open SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {P : PlusData} {I : Type} {eI : BitEncoding I}
    (ts : Program I (List (DTok P)) eI (dtoksBits P))
    (wp : Program I WordProgram eI programBits)
    (pos : Program I (List Step) eI stepsBits)

/-- The indices of the variables in the local tensor at a position of the disc. -/
def c1DiscJsP : Program I (List ℕ) eI LNB :=
  entryVarIdsP (entryVarCountsP ts wp) pos (entryVarKindsP ts wp)

variable {Cat : PlusCatalogue P} {ws : WordProgram}
    {sd : SDisc P} {d : Disc Letter (Section14Composite.Piece P)}

theorem c1DiscJsP_run (x : I) (hr : DRel Cat ws sd d)
    (ht : ts.run x = Disc.stoks Cat ws sd) (hw : wp.run x = Cat.plusProgram ws) :
    (c1DiscJsP ts wp pos).run x = entryVarIds (entryVarCounts d.family) (pos.run x) := by
  rw [c1DiscJsP, entryVarIdsP_run_total _ _ _ _ (entryVarKindsP_length ts wp x).le,
    entryVarCountsP_run ts wp x hr ht hw, discPrunedFamily_nopr]

/-- The same computation recovers all the reader and occurrence kinds of the root. -/
theorem entryVarKindsP_root (x : I) (hr : DRel Cat ws sd d)
    (ht : ts.run x = Disc.stoks Cat ws sd) (hw : wp.run x = Cat.plusProgram ws)
    (hv : d.Valid (plusKinds Cat ws)) (hs : Section14Composite.AtomShapes Cat ws (d.term (plusKinds Cat ws))) :
    (entryVarKindsP ts wp).run x = CExpr.varKinds (flatten Cat ws (d.term (plusKinds Cat ws))) := by
  rw [entryVarKindsP_run ts wp x hr ht hw, varKinds_disc Cat ws d hv hs]

variable {u : Word} {l : Term Letter (Section14Composite.Piece P)} {b : Body Letter (Section14Composite.Piece P)}
  {p : List Step} {X : CompressedExpansion P.R.signature} {s t : List (Fin P.R.letters)}
  {E : Expr P.R.signature s t} {ps : List ℕ} {a b' : List (Fin P.R.letters)}
  {el : Expr P.R.signature a b'} {qs : List ℕ}

local notation "K₀" => plusKinds Cat ws
local notation "F₀" => flatten Cat ws

/-- The exact interval used in `c1PresOf_eq`. -/
theorem c1DiscJsP_spec (x : I) (hr : DRel Cat ws sd d)
    (ht : ts.run x = Disc.stoks Cat ws sd) (hw : wp.run x = Cat.plusProgram ws)
    (hp : pos.run x = p) (hv : d.Valid K₀) (hs : Section14Composite.AtomShapes Cat ws (d.term K₀))
    (hm : (.local u (some l) b, p) ∈ d.family)
    (hE : CExpr.expandVars X (Cat.plusProgram ws) (F₀ (d.term K₀)) = some (⟨s,t,E⟩, ps))
    (hl : CExpr.expandVars X (Cat.plusProgram ws) (F₀ l) = some (⟨a,b',el⟩, qs))
    (j : Fin ps.length) :
    j.val ∈ (c1DiscJsP ts wp pos).run x ↔
      offAt E p + 1 ≤ ps.get j ∧ ps.get j < offAt E p + 1 + Expr.arity el := by
  have h₀ : VarsAt (.comp (F₀ l) (F₀ (b.term K₀))) (F₀ (d.term K₀)) p (entryVarBase (entryVarCounts d.family) p) :=
    (varPosition_disc Cat ws hv hs hm).1
  have h₁ := (varPosition_local Cat ws hv hs hm).1
  rw [c1DiscJsP_run ts wp pos x hr ht hw, hp, entryVarIds_local Cat ws hv hs hm hE j,
    h₀.leftOffset hE, h₁.arity hE hl]

/-- C1 can also work entirely in relative coordinates. The `k`-th local
variable has the printed global index and the translated label coordinate. -/
theorem c1DiscJsP_get (x : I) (hr : DRel Cat ws sd d)
    (ht : ts.run x = Disc.stoks Cat ws sd) (hw : wp.run x = Cat.plusProgram ws)
    (hp : pos.run x = p) (hv : d.Valid K₀) (hs : Section14Composite.AtomShapes Cat ws (d.term K₀))
    (hm : (.local u (some l) b, p) ∈ d.family)
    (hE : CExpr.expandVars X (Cat.plusProgram ws) (F₀ (d.term K₀)) = some (⟨s,t,E⟩, ps))
    (hl : CExpr.expandVars X (Cat.plusProgram ws) (F₀ l) = some (⟨a,b',el⟩, qs))
    (k : Fin qs.length) :
    ∃ j : Fin ps.length, ((c1DiscJsP ts wp pos).run x)[k.val]? = some j.val ∧
      ps.get j = qs.get k + (offAt E p + 1) := by
  have h₀ : VarsAt (.comp (F₀ l) (F₀ (b.term K₀))) (F₀ (d.term K₀)) p (entryVarBase (entryVarCounts d.family) p) :=
    (varPosition_disc Cat ws hv hs hm).1
  obtain ⟨h₁, hn⟩ := varPosition_local Cat ws hv hs hm
  have he := h₁.shift hE hl k
  rw [h₀.leftOffset hE, List.getElem?_eq_some_iff] at he
  obtain ⟨hj, he⟩ := he
  refine ⟨⟨_, hj⟩, ?_, he⟩
  rw [c1DiscJsP_run ts wp pos x hr ht hw, hp, entryVarIds, hn, CExpr.length_varKinds _ _ _ hl,
    List.getElem?_eq_getElem (by simp), List.getElem_range']
  simp


end SymPlGH.Paper.Section14Record
