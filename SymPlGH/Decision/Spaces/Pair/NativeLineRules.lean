module

public import SymPlGH.Decision.Spaces.Pair.NativeLines

/-!
# The rules of the table on the twisted lines read on the native span (Section 44)

Section 44 (the ambient arrows are the spans of the native diagrams; the table on the twisted lines with the
detectors: the projection rule of Lemma 15.16 and the tuples of the table of columns) and Section 43.

The remaining data of the table over a realized chain datum, read on the native span over the native chain datum and
the native realization:

* `native_letterCup`, `TwistLines.native_realCup`, `TwistLines.native_slotLeaf`: the cups of the letters, the realized
  cups and the leaves of the columns are those of `D`;
* `BimFunctor.native_realizePassage_map`: a passage of the native span whose underlying map is that of a passage of
  `C` has the realized map of that passage;
* `TwistLines.native_lineProj_of`: **the projection rule transports to the native table** at passages through its words
  that are those through the words of the table conjugated by unitaries of the passed objects;
* `TwistLines.native_lineTuples_map`, `TwistLines.native_lineProj_map`: **the tuple bound and the projection rule at
  native passages with the underlying maps of passages of `D`**, from those of the table;
* `BimFunctor.NativeCoords.native`, `BimFunctor.NativeCoords.native_Native`: native coordinates of a realization read
  on the native span, native for the actual class read on the native span.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd (Structure.Passage)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

-- The match of the letters on a variable letter unfolds only without smart unfolding.

namespace BimFunctor

variable (G : BimFunctor d F)

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **A native passage with the underlying map of a passage of `C` has its realized map.** -/
theorem native_realizePassage_map {D : ChainData d act} {A : C} {T : List Bool}
    (p' : Structure.Passage (NativeSpan.dagger act) (NativeSpan.of act A) (D.native.wordObj T))
    (p : Structure.Passage d A (D.wordObj T)) (h : p'.map.1 = p.map) :
    ((G.native act).realizePassage p').map = (G.realizePassage p).map := by
  change (G.μ A (D.wordObj T)).hom ≫ G.map p'.map.1 ≫ (G.μ (D.wordObj T) A).inv =
    (G.μ A (D.wordObj T)).hom ≫ G.map p.map ≫ (G.μ (D.wordObj T) A).inv
  rw [h]
  rfl

/-- **Native coordinates of a realization read on the native span**: the coordinates of the underlying objects. -/
def NativeCoords.native {G : BimFunctor d F} (Nc : G.NativeCoords) (act : ActualClass d) :
    (G.native act).NativeCoords where
  pins Y := Nc.pins Y.obj
  fin Y := Nc.fin Y.obj
  N Y := Nc.N Y.obj
  iso Y := Nc.iso Y.obj

end BimFunctor

namespace TwistLines

variable {D : ChainData d act} {G : BimFunctor d F} (Tl : TwistLines D G)

-- The match of the letters on a variable letter unfolds only without smart unfolding.

-- The recursion of the words on a variable word unfolds only without smart unfolding.

variable {m : ℕ} {ll : Fin m → Tl.Gl} {lw : Fin m → List Bool}
  {lst : ∀ i, lineObj F (Tl.aut (ll i)) ⟶ G.obj (D.wordObj (lw i))}

-- The recursion of the words on a variable word unfolds only without smart unfolding.

-- The recursion of the words on a variable word unfolds only without smart unfolding.

variable {Ξ : Type} {Xo : Ξ → C}

-- The recursion of the words on a variable word unfolds only without smart unfolding.
set_option smartUnfolding false in
/-- **The tuple bound at native passages with the underlying maps of passages of `D`** (Lemma 42.3 and Theorem 44.4):
from the tuple bound of the table at the realized passages. -/
theorem native_lineTuples_map
    (r' : ∀ x T, Structure.Passage (NativeSpan.dagger act) (NativeSpan.of act (Xo x)) (D.native.wordObj T))
    (r : ∀ x T, Structure.Passage d (Xo x) (D.wordObj T)) (h : ∀ x T, (r' x T).map.1 = (r x T).map) {n : ℕ}
    (htup : WordPassages.LineTuples (fun x => Tl.wordPassages (m := m) (ll := ll) (lw := lw) (lst := lst) (r x)) n) :
    WordPassages.LineTuples (fun x => Tl.native.wordPassages (m := m) (ll := ll) (lw := lw) (lst := lst) (r' x)) n :=
  Tl.native_lineTuples_of (fun x => Tl.wordPassages (r x)) (fun x => Tl.native.wordPassages (r' x))
    (fun x => Iso.refl (G.obj (Xo x))) (fun x w =>
      show ((G.native act).realizePassage (r' x w)).map =
          (𝟙 (G.obj (Xo x)) ▷ G.obj (D.wordObj w)) ≫ (G.realizePassage (r x w)).map ≫
            (G.obj (D.wordObj w) ◁ 𝟙 (G.obj (Xo x))) from
        (G.native_realizePassage_map (r' x w) (r x w) (h x w)).trans (id_whisker_conj _).symm) htup

-- The recursion of the words on a variable word unfolds only without smart unfolding.

end TwistLines

end SymPlGH.Decision.Spaces.Pair
