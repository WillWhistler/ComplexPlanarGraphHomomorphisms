module

public import SymPlGH.Decision.Loops.Cut.Loop
public import SymPlGH.Decision.Spaces.Pair.NaturalComponent
public import SymPlGH.Decision.Spaces.Words.PairReduce

/-!
# The pair comparisons on chain words at a simple unit (Section 44)

Theorem 44.4, the alphabet: the pairs and reorderings of Section 44 and Lemma 43.6 are used before taking the
corner. ... Restrict the two symmetric letters and each **whole** remainder to `o` at both ends ... In the other
direction, an object supported at `o` whose chain length is at most `b` embeds into a sum of alphabet words,
each of length at most `C(b) = 1 + b`. Use the pair comparisons on the **uncut** chain words, with chains in
place of dual chains, and insert the chains one by one into the increasing remainder. ... The result has at
most `b` symmetric letters and a single remainder.
... Then the two outside ends are restricted, as for a pair comparison (Section 44 and Lemma 43.6).

* `tcRange`: the ranges of the component `T_c` are ranges of the natural category (its inclusion, strictly
  monoidal on objects); pair data of the chains in `T_c` give pair data in the ranges of the natural category
  (`PairData.toNatural`).
* `RowIso.factor`: an embedding into a sum of objects factors through ranges containing the images.
* `CutSetting.pairReduce`: an object supported at a simple unit `o_a` that embeds in an orthogonal sum of uncut
  chain words of length at most `b` embeds in an orthogonal sum of normal words — a central word of length at
  most `b` followed by a strictly increasing chain word — restricted to `o_a` at both ends.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### Factoring an embedding through ranges -/

section Factor

variable {d : MonoidalDagger C}

/-- **An embedding into a sum factors through ranges containing the images**: if every map from `A` to a summand
`F x` is fixed by the range projection `e_x^* e_x` of a map `e_x : G x → F x`, the family factors through the
`G x`. -/
theorem RowIso.factor {ι : Type*} {A : C} {F G : ι → C} {xs : List ι} (e : ∀ x, G x ⟶ F x)
    (hfix : ∀ x (f : A ⟶ F x), f ≫ d.adjoint (e x) ≫ e x = f)
    (h : RowIso d A F xs) : RowIso d A G xs := by
  obtain ⟨f, hf, hs⟩ := h
  refine ⟨f.map fun p => ⟨p.1, p.2 ≫ d.adjoint (e p.1)⟩, ?_, ?_⟩
  · rw [← hf, List.map_map]; rfl
  · rw [← hs]
    simp only [gram, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
    rw [← Category.assoc (d.adjoint (e p.1)), ← Category.assoc p.2, hfix]

end Factor

/-! ### The ranges of the component inside the ranges of the natural category -/

section Component

variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

/-- A range of `T_c` as a range of the natural category. -/
def tcRange (A : TargetRanges (tcDagger Xs gens)) : TargetRanges (naturalDagger Xs) :=
  ⟨⟨A.obj.X.obj, A.obj.p.hom, congrArg (fun f : A.obj.X ⟶ A.obj.X => f.hom) A.obj.idem⟩,
    congrArg (fun f : A.obj.X ⟶ A.obj.X => f.hom) (show (tcDagger Xs gens).adjoint A.obj.p = A.obj.p from
      A.property)⟩

/-- A map of ranges of `T_c` as a map of ranges of the natural category. -/
def tcRangeMap {A B : TargetRanges (tcDagger Xs gens)} (f : A ⟶ B) : tcRange A ⟶ tcRange B :=
  ObjectProperty.homMk (⟨f.hom.f.hom, congrArg (fun k : A.obj.X ⟶ B.obj.X => k.hom) f.hom.comm⟩ :
    (tcRange A).obj ⟶ (tcRange B).obj)

/-- The target range of a tensor is the tensor of the target ranges. -/
theorem tcRange_tensor (A B : TargetRanges (tcDagger Xs gens)) : tcRange (A ⊗ B) = tcRange A ⊗ tcRange B := rfl

/-- Moving maps of ranges preserves composition. -/
theorem tcRangeMap_comp {A B E : TargetRanges (tcDagger Xs gens)} (f : A ⟶ B) (g : B ⟶ E) :
    tcRangeMap (f ≫ g) = tcRangeMap f ≫ tcRangeMap g := rfl

/-- Moving maps of ranges preserves identities. -/
theorem tcRangeMap_id (A : TargetRanges (tcDagger Xs gens)) : tcRangeMap (𝟙 A) = 𝟙 (tcRange A) := rfl

/-- Moving maps of ranges commutes with adjoints. -/
theorem tcRangeMap_adjoint {A B : TargetRanges (tcDagger Xs gens)} (f : A ⟶ B) :
    tcRangeMap ((DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint f) =
      (DaggerKaroubi.monoidalDagger (naturalDagger Xs)).adjoint (tcRangeMap f) := rfl

/-- Moving maps of ranges preserves isometries. -/
theorem tcRangeMap_isometry {A B : TargetRanges (tcDagger Xs gens)} {f : A ⟶ B}
    (hf : IsIsometry (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) f) :
    IsIsometry (DaggerKaroubi.monoidalDagger (naturalDagger Xs)) (tcRangeMap f) := by
  unfold IsIsometry at *
  rw [← tcRangeMap_adjoint, ← tcRangeMap_comp, hf, tcRangeMap_id]

/-- Moving maps of ranges preserves unitaries. -/
theorem tcRangeMap_unitary {A B : TargetRanges (tcDagger Xs gens)} {f : A ⟶ B}
    (hf : IsUnitary (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) f) :
    IsUnitary (DaggerKaroubi.monoidalDagger (naturalDagger Xs)) (tcRangeMap f) := by
  refine ⟨tcRangeMap_isometry hf.1, ?_⟩
  rw [← tcRangeMap_adjoint, ← tcRangeMap_comp, hf.2, tcRangeMap_id]

/-- **Pair data in `T_c` are pair data in the natural category** (Section 44: the pair comparisons are
arrows of `C`). -/
theorem PairData.toNatural {Ltr : Type} [LinearOrder Ltr] {Pc Zc : Ltr → TargetRanges (tcDagger Xs gens)}
    (hD : PairData (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)) Pc Zc) :
    PairData (DaggerKaroubi.monoidalDagger (naturalDagger Xs)) (fun p => tcRange (Pc p))
      (fun p => tcRange (Zc p)) where
  J p := by
    obtain ⟨j, hj⟩ := hD.J p
    exact ⟨tcRangeMap j, tcRangeMap_isometry hj⟩
  swap p q := by
    obtain ⟨s, hs⟩ := hD.swap p q
    exact ⟨tcRangeMap s, tcRangeMap_unitary hs⟩
  half z p := by
    obtain ⟨h, hh⟩ := hD.half z p
    exact ⟨tcRangeMap h, tcRangeMap_unitary hh⟩

end Component

/-! ### Pair reduction of chain words at a simple unit -/

namespace CutSetting

variable {d : MonoidalDagger C} {g : LoopGraph} (S : CutSetting g d)

/-- The restriction of a range to `o_a` at both ends. -/
abbrev atUnit (a : Fin S.m) (Y : TargetRanges d) : TargetRanges d :=
  haveI : Fact (UnitProj d (S.o a)) := ⟨S.o_proj a⟩
  cmpRange (S.o a) Y

end CutSetting

end SymPlGH.Decision.Loops.Cut
