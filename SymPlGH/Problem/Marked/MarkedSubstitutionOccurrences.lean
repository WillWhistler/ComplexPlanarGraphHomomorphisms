module

public import SymPlGH.Problem.Marked.MarkedTemplateTyping
public import PlanarHom.EdgeSubstitutionGeometry

/-!
# Literal per-vertex mark read under fixed substitution

Every template occurrence has its own private allocation. An old
vertex keeps its complete label word, and each private vertex gets
the word of its template site. A stable partition can then put
ordinary labels before the reserved tags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open scoped Classical BigOperators

private def unaryBlocks (ts : List Template) (n : ℕ) (as : List Gate) : List (List (ℕ × ℕ)) :=
  List.ofFn (fun i : Fin as.length =>
    (gateTemplate ts (as.get i)).unaries.map
      (remapUnary (gateTemplate ts (as.get i)) (gateOffset ts n as i.val) (as.get i).2))

private theorem unaryBlocks_cons (ts : List Template) (n : ℕ) (a : Gate) (as : List Gate) :
    unaryBlocks ts n (a::as) =
      ((gateTemplate ts a).unaries.map (remapUnary (gateTemplate ts a) n a.2)) ::
        unaryBlocks ts (n+(gateTemplate ts a).privateCount) as := by
  simp [unaryBlocks, List.ofFn_succ, gateOffset, Nat.add_assoc]

private theorem compile_unaries (ts : List Template) (g : MixedCode) (as : List Gate) :
    (compile ts ⟨g,as⟩).unaries = g.unaries ++ (unaryBlocks ts g.vertices as).flatten := by
  induction as generalizing g with
  | nil => simp [compile, unaryBlocks]
  | cons a as ih =>
    change (compile ts ⟨compileStep ts g a,as⟩).unaries = _
    rw [ih, unaryBlocks_cons]
    simp [compileStep, attachTemplate, List.append_assoc]

section Allocated

variable {b u : ℕ} (ts : List Template) (g : MixedCode)
    (hg : g.Valid ts.length u)
    (ht : ∀ t ∈ ts, t.code.Valid b u)
    (privatePositions : ∀ t ∈ ts, ∀ row ∈ t.unaries, t.boundary ≤ row.1)

private def privateIndex (e : Fin g.edges.length) (row : ℕ × ℕ)
    (mem : row ∈ (selected ts g e).unaries) : Fin (selected ts g e).privateCount :=
  ⟨row.1 - (selected ts g e).boundary, by
    have atPrivate := privatePositions _ (selected_mem ts g hg e) row mem
    have h := ((ht _ (selected_mem ts g hg e)).2 row mem).1
    change row.1 < (selected ts g e).boundary + (selected ts g e).privateCount at h
    omega⟩

end Allocated

end SymPlGH.TwoSorted
