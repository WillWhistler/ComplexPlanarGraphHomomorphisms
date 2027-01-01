module

public import SymPlGH.Paper.Section14StepsDualStrings

/-!
# The factors of the system with a numbering adjoined (Lemmas 14.32, 14.33, 14.38)

A factor decomposed by a wire of the family (`DecomposedFactor`): a carrier `X` of the family, the
wire `L_s` that decomposes it from the left by projections of rank at most one, the decomposition
carried by projections of rank at most one, and `dim X = dim L_s` (the ranges of the squares and the
displacement wires, Lemma 14.32).

* `DecomposedFactor.parts` (**Lemma 14.32**): the numbered parts are an orthogonal resolution of
  `N ⊗ X`, one for each number, each single, and each matches the simple summands bijectively;
* `DecomposedFactor.dual_parts` (**Lemma 14.33, the duals**): the dual of each numbered part has the
  inverse matching;
* `DecomposedFactor.letter`: the numbered part with its number as a numbered letter;
* `factorString_matching`, `factorDualString_matching` (**Lemma 14.38(c)**): a pure numbered string of
  factors has the composite of the matchings, and its dual the inverse bijection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsNumberedFactors

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumberedAlgebra SymPlGH.Paper.StepsFamilyNumbering SymPlGH.Paper.StepsSingleParts
open SymPlGH.Paper.StepsFamilySingle SymPlGH.Paper.StepsNumberedPieces SymPlGH.Paper.StepsDualParts
open SymPlGH.Paper.StepsDualCarrier SymPlGH.Paper.StepsDualStrings
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (full : ∀ s, F.slotCount sort s = Fintype.card (F.X s))

/-- **A factor decomposed by a wire of the family** (the setting of Lemma 14.32): a carrier `X`, the
wire `L_s` decomposing it from the left by `θ` with projections `Q_a` of rank at most one, carried
by projections `Q'_a` of rank at most one, and `dim X = dim L_s`. -/
structure DecomposedFactor where
  X : Type
  [fX : Fintype X]
  [dX : DecidableEq X]
  P : F.Carrier X
  s : σ
  θ : Matrix X (F.X s × X) ℂ
  hθ : CodeFamily.Carrier.Hom ((F.lineCarrier s).tensor P) P θ
  herm : ∀ a, (NumWires.decQ θ a).IsHermitian
  idem : ∀ a, NumWires.decQ θ a * NumWires.decQ θ a = NumWires.decQ θ a
  sum : ∑ a, NumWires.decQ θ a = 1
  rank : ∀ a, (NumWires.decQ θ a).rank ≤ 1
  Q' : F.X s → Matrix X X ℂ
  carried : (famWires R full).IsCarried (F.compPass P sort R.ι) θ Q'
  rank' : ∀ a, (Q' a).rank ≤ 1
  card : Fintype.card X = Fintype.card (F.X s)

attribute [instance] DecomposedFactor.fX DecomposedFactor.dX

variable {R full}

/-- **Lemma 14.32 for a factor**: with a numbering adjoined the factor is the orthogonal sum of single
numbered parts, one for each number, and each numbered part matches the simple summands of `N` on
its left bijectively with those on its right. -/
theorem DecomposedFactor.parts (D : DecomposedFactor R full) (W : Wedderburn (famAlg R)) :
    ((∀ j, (famAlg R).IsMap ((famWires R full).Theta D.θ j)) ∧
      (∀ j, ((famWires R full).Theta D.θ j)ᴴ = (famWires R full).Theta D.θ j) ∧
      (∀ j j', (famWires R full).Theta D.θ j * (famWires R full).Theta D.θ j' =
        if j = j' then (famWires R full).Theta D.θ j else 0) ∧
      ∑ j, (famWires R full).Theta D.θ j = (famAlg R).O ⊗ₖ (1 : Matrix D.X D.X ℂ)) ∧
    (∀ j, IsSingle (famAlg R) W (F.compPass D.P sort R.ι)
      (LinearMap.range ((famWires R full).Theta D.θ j).mulVecLin)) ∧
    ∀ j, ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      ∀ b c, pairMult (famAlg R) W (F.compPass D.P sort R.ι)
        (LinearMap.range ((famWires R full).Theta D.θ j).mulVecLin) b c = if c = lam b then 1 else 0 :=
  fam_numberedParts_matching R full W D.s D.P D.θ D.hθ D.herm D.idem D.sum D.rank D.Q' D.carried D.rank'
    D.card

/-- **Lemma 14.33, the duals, for a factor**: every numbered part has a matching `λ`, and the dual of
the numbered part, the range of `Θ_j^∨` on `N ⊗ X^∨`, is single with the inverse matching. -/
theorem DecomposedFactor.dual_parts (D : DecomposedFactor R full) (W : Wedderburn (famAlg R))
    (j : Fin (F.slotCount sort D.s)) :
    ∃ lam : W.B ≃ W.B, (∀ b, W.size (lam b) = W.size b) ∧
      (∀ b c, pairMult (famAlg R) W (F.compPass D.P sort R.ι)
        (LinearMap.range ((famWires R full).Theta D.θ j).mulVecLin) b c = if c = lam b then 1 else 0) ∧
      ∀ c b, pairMult (famAlg R) W (F.compPass (dualCarrier D.P) sort R.ι)
        (LinearMap.range (cupMate (famAlg R) (F.compPass D.P sort R.ι)
          ((famWires R full).Theta D.θ j)).mulVecLin) c b = if b = lam.symm c then 1 else 0 :=
  fam_dual_numberedParts R full D.P W D.s D.θ D.hθ D.herm D.idem D.sum D.rank D.Q' D.carried D.rank'
    D.card j

/-- The numbered part of a factor at the number `j`, as a numbered letter. -/
def DecomposedFactor.letter (D : DecomposedFactor R full) (W : Wedderburn (famAlg R))
    (j : Fin (F.slotCount sort D.s)) : NumLetter R W :=
  numberedLetter full D.s D.P D.θ D.hθ D.herm D.idem D.sum D.rank D.Q' D.carried D.rank' D.card j

/-- A numbered letter of the system: a factor with a number. -/
structure FactorNumber (W : Wedderburn (famAlg R)) where
  D : DecomposedFactor R full
  j : Fin (F.slotCount sort D.s)

/-- The letter of a factor with a number. -/
def FactorNumber.toLetter {W : Wedderburn (famAlg R)} (f : FactorNumber (full := full) W) : NumLetter R W :=
  f.D.letter W f.j

/-- **Lemma 14.38(c), the string, for factors of the system**: the pure numbered string of the factors
`f, g₁, …, g_r` with their numbers has the composite of the matchings of its letters. -/
theorem factorString_matching {W : Wedderburn (famAlg R)} (f : FactorNumber (full := full) W)
    (L : List (FactorNumber (full := full) W)) (b c : W.B) :
    pairMult (famAlg R) W (F.compPass (numString full f.toLetter (L.map FactorNumber.toLetter)).P sort R.ι)
      (LinearMap.range (numString full f.toLetter (L.map FactorNumber.toLetter)).Θ.mulVecLin) b c =
        if c = compMatching f.toLetter (L.map FactorNumber.toLetter) b then 1 else 0 :=
  numString_matching full f.toLetter _ b c

/-- **Lemma 14.38(c), the dual, for factors of the system**: the dual of the pure numbered string, the
string of the duals of its letters in the reverse order, each with the number of its letter, has the
inverse bijection. -/
theorem factorDualString_matching {W : Wedderburn (famAlg R)} (f : FactorNumber (full := full) W)
    (L : List (FactorNumber (full := full) W)) (c b : W.B) :
    pairMult (famAlg R) W
      (F.compPass (dualNumString full f.toLetter (L.map FactorNumber.toLetter)).P sort R.ι)
      (LinearMap.range (dualNumString full f.toLetter (L.map FactorNumber.toLetter)).Θ.mulVecLin) c b =
        if b = (compMatching f.toLetter (L.map FactorNumber.toLetter)).symm c then 1 else 0 :=
  dualNumString_matching full f.toLetter _ c b

end SymPlGH.Paper.StepsNumberedFactors
