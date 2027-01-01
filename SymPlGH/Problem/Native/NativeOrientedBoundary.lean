module

public import SymPlGH.Problem.PhasedCoreNativeSchur
public import SymPlGH.Problem.TypedBoundaryPadding

/-!
# Sort-forcing copies of the native phased interaction

The two orientations pad disjoint rectangles with zeros on the
combined colour set. On a compatible drawing, selecting the
orientation of each edge leaves every typed read unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.GHStatement PlanarHom
open PlanarHom.PrescribedDomains PlanarHom.FixedRealRootRestrictions
open SymPlGH
open scoped Classical Matrix

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- The shore tag of a colour. -/
def nativeColourTag (x : Fin (l + r)) : Fin 2 :=
  if colourSide x then 1 else 0

/-- A colour has tag `s` exactly when it lies in the domain of shore `s`. -/
theorem nativeColourTag_eq_iff (x : Fin (l+r)) (s : Fin 2) :
    nativeColourTag x = s ↔ x ∈ crossDomains l r s := by
  fin_cases s <;> cases value : colourSide x <;>
    simp [nativeColourTag,crossDomains,Bipartite.domains,value]

/-- The oriented table of a shore pair. -/
def nativeOrientedTable (s : Fin 2) : Matrix (Fin (l+r)) (Fin (l+r)) F.K :=
  fun x y => if nativeColourTag x = s ∧ nativeColourTag y = 1-s then D.nativeTable x y else 0

/-- A shore differs from the other shore. -/
theorem otherShore_ne (s : Fin 2) : s ≠ 1-s := by
  fin_cases s <;> decide

/-- A nonzero entry of the oriented table joins colours of opposite shores. -/
theorem nativeOrientedTable_support (s : Fin 2) (x y : Fin (l+r))
    (live : D.nativeOrientedTable s x y ≠ 0) :
    nativeColourTag x = s ∧ nativeColourTag y = 1-s := by
  by_contra wrong
  exact live (ite_eq_right wrong)

variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]

/-- For a graph whose edges are oriented from the shore of their label to the other shore, the
    typed boundary value with the oriented tables equals the typed boundary value with the native
    table on every edge. -/
theorem typedBoundaryGraphValue_nativeOriented
    (G : PlanarHom.MultiGraph (I ⊕ V) E) (labels : E → Fin 2) (sort : I ⊕ V → Fin 2)
    (valid : ∀ e, sort (G.src e) = labels e ∧ sort (G.dst e) = 1-labels e) :
    typedBoundaryGraphValue G (D.nativeOrientedTable ∘ labels) nativeColourTag sort =
      typedBoundaryGraphValue G (fun _ => Matrix.of D.nativeTable) nativeColourTag sort := by
  apply typedBoundaryGraphValue_congrOnSort
  intro e x y hx hy
  exact ite_eq_left ⟨hx.trans (valid e).1, hy.trans (valid e).2⟩

variable [Nonempty (crossDomains l r 0)] [Nonempty (crossDomains l r 1)]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
