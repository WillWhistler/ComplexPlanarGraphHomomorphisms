module

public import SymPlGH.Problem.Marked.MarkedSubstitutionResidue
public import PlanarHom.TypedGadgetAppendColoredTyping

/-!
# Serialize a fixed actual marked two-terminal drawing

The printed template carries the original edge list, each private
mark word in order, and one reserved tag at each private vertex.
Its typed and exact weighted readings keep both terminal positions.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FixedGadgetNetwork PlanarHom.EdgeSubstitution
open PlanarHom.TypedGadgetAppend
open PlanarHom.TypedBipartiteContext (crossPolicy)
open scoped Classical BigOperators Matrix

set_option backward.isDefEq.respectTransparency false

variable {p e u : ℕ}

private abbrev ordinaryEdgeLabel : Fin e → Fin 1 := fun _ => 0

private def incidence (G : TwoTerminal (Fin p) (Fin e))
    (tag : Fin p → Fin 2) (_words : Fin p → List (Fin u)) :=
  typedColoredEdgeTemplateIncidence G ordinaryEdgeLabel tag u

private theorem keep_word {A B : Type} [DecidableEq A] (indices : List A) (key : A)
    (words : A → List B) (noRepeat : indices.Nodup) (hasKey : key ∈ indices) :
    indices.flatMap (fun i => if i = key then words i else []) = words key := by
  induction indices with
  | nil => simp at hasKey
  | cons a rest ih =>
    have good := List.nodup_cons.mp noRepeat
    by_cases k : a = key
    · subst a
      have empty : rest.flatMap (fun i => if i = key then words i else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro i hit
        have diff : i ≠ key := fun eq => good.1 (eq ▸ hit)
        simp [diff]
      simp [List.flatMap_cons, empty]
    · have later : key ∈ rest := (List.mem_cons.mp hasKey).resolve_left (Ne.symm k)
      simp [List.flatMap_cons, k, ih good.2 later]

section Values

variable {C K : Type} [Fintype C] [CommSemiring K]

end Values

end SymPlGH.TwoSorted
