module

public import SymPlGH.Even.Direct.ReplacePlanar
public import SymPlGH.Even.Direct.StemChain
public import SymPlGH.Even.Direct.Leaf.LeafLaw

/-!
# A fringe leaf reduces to one row

Lemma 14.23. On port label rows, a chain of strips read from the
row of its first leg contracts into that row along its legs, the row gaining the `Y` ribbons of every strip on its
two sides (`leafChain`): the second `Y` ribbon before, the first after, in the reverse of the order of `leafCrossings`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Record.Direct.ReplayTable

/-- The names of the crossings read along a chain of strips from the names `ns`. -/
def crossNames (ns : List ℕ) (links : List StripLink) : List ℕ :=
  links.foldl (fun ξ l => l.2.1 :: (ξ ++ [l.1])) ns

/-- The crossing ribbons of a leaf are its crossing names reversed. -/
theorem crossNames_leafCrossings (input : ℕ) (links : List StripLink) :
    (leafCrossings input links).map Prod.fst = (crossNames [input] links).reverse := by
  unfold leafCrossings crossNames
  suffices h : ∀ (ξ : List (ℕ × Bool)) (links : List StripLink),
      (links.foldl (fun ξ l => (l.1, true) :: (ξ ++ [(l.2.1, false)])) ξ).map Prod.fst =
        (links.foldl (fun ξ l => l.2.1 :: (ξ ++ [l.1])) (ξ.map Prod.fst).reverse).reverse by
    simpa using h [(input, true)] links
  intro ξ links
  induction links generalizing ξ with
  | nil => simp
  | cons l rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp

end SymPlGH.Record.Direct
