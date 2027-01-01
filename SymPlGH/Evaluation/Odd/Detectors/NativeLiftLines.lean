module

public import SymPlGH.Evaluation.Odd.Detectors.NativeLifts
public import SymPlGH.Decision.Spaces.Pair.NativeLineRules

/-!
# The table on the twisted lines at the passages of the native lifts (Section 44)

Section 44 (the detectors are the lifts with their own passages; the ambient arrows are the spans of
the native diagrams; the table with these detectors; the tuple bound).

The passages through the words of the total-zero lifts read on the native span are cabled on the native span, so they
are not the passages of the lifts read as native maps; their maps are the maps of the passages of the lifts
(`TotalZeroLift.native_wordPassage_map`). Hence:

* `TwistLines.native_lineTuples_lifts`: **the tuple bound of the native table at the passages of the native lifts**
  from the tuple bound of the table at the passages of the lifts;
* `TwistLines.native_lineProj_lifts`: **the projection rule of the native table at the passages of the native lifts**
  from the projection rule of the table at the passages of the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair.TwistLines

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {D : ChainData d act} {G : BimFunctor d F} (Tl : TwistLines D G)
  {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}
  {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The tuple bound at the passages of the native lifts** (Section 44): from the tuple bound of the table
at the passages of the lifts. -/
theorem native_lineTuples_lifts {n : ℕ}
    (htup : WordPassages.LineTuples (fun x => Tl.wordPassages (m := m) (ll := ll) (lw := lw) (lst := lst)
      (fun T => (X x).wordPassage T)) n) :
    WordPassages.LineTuples (fun x => Tl.native.wordPassages (m := m) (ll := ll) (lw := lw) (lst := lst)
      (fun T => (Alpha.nativeLifts X x).wordPassage T)) n :=
  Tl.native_lineTuples_map (Xo := fun x => (X x).range) (fun x T => (Alpha.nativeLifts X x).wordPassage T)
    (fun x T => (X x).wordPassage T) (fun x T => TotalZeroLift.native_wordPassage_map _ _ (X x) T) htup

-- The recursion of the words on a variable word unfolds only without smart unfolding.

end SymPlGH.Decision.Spaces.Pair.TwistLines
