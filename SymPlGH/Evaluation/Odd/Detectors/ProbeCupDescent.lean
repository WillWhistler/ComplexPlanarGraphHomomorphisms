module

public import SymPlGH.Evaluation.Odd.Structure.ShorePairCodeLaws
public import SymPlGH.Evaluation.Odd.Detectors.PairPowerCoordinates
public import SymPlGH.Evaluation.Odd.Chains.ChainActual

/-!
# The Frobenius cup of a probe fixed by a descended map of its two letters (Lemmas 15.17 and 15.16)

Lemma 15.17 (the projection onto `vec K_D` fixes the endomorphism identity, is actual, and is carried by the lift),
Lemma 15.16 (the construction of the lift),
Lemma 15.16 (the special dagger Frobenius structure of the probe transported from `D`).

The endomorphism identity `vec 1` of a fine strand is the Frobenius cup `Δ η` of its COPY carrier. It is carried
along the openings, the cuts and the descents of Lemma 15.16:
* `Fine.opened_cup_pairMap`: the pair map of a carrier map fixing `Δ η` fixes the opened Frobenius cup;
* `Chains.positionCut_cupFix`: a pair map fixing the Frobenius cup of an algebra cuts to one fixing the Frobenius cup
  of the cut;
* `ShoreSide.cutPair_cupD`: at the position of a side, the cut of a carrier map of `D ⊗ D` fixing `Δ η` fixes the
  Frobenius cup `η m^*` of the cut probe;
* `FrobeniusProbe.descend₂_cupFix`: a map of the two letters fixing the cup of `D` descends to one fixing the cup of
  the probe `P`;
* `FrobeniusPair.cupP₂`, `FrobeniusPair.cupP₂_pairPower`, `FrobeniusPair.cupP₂_actual`: the cup of `P` read on
  `P (P 𝟙)`, fixed by the descent `pairPower`, and actual.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The Frobenius cup of a position cut -/

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

section PositionCutCup

variable (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitCommutes p Z.obj) {E : C}
  (k : E ⟶ Z.obj) (kiso : k ≫ d.adjoint k = 𝟙 E) (krange : d.adjoint k ≫ k = unitLeft p Z.obj)
  (mD : E ⊗ E ⟶ E) (hmD : mD = (k ▷ E) ≫ (Z.obj ◁ k) ≫ Z.mul ≫ d.adjoint k)
  (uD : 𝟙_ C ⟶ E) (huD : uD = Z.unit ≫ d.adjoint k)

end PositionCutCup

/-! ### The Frobenius cup of a descended probe -/

namespace EndAlgebra

namespace FrobeniusProbe

variable {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains

/-! ### The cup of the probe on its square -/

namespace SymPlGH.Evaluation.Odd.Detectors.FrobeniusPair

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {A : EndAlgebra d} {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- **The Frobenius cup of the probe, read on `P (P 𝟙)`**: the endomorphism identity of the probe. -/
def cupP₂ : 𝟙_ C ⟶ X.P ⊗ (X.P ⊗ 𝟙_ C) := X.cupP ≫ (X.P ◁ (ρ_ X.P).inv)

end SymPlGH.Evaluation.Odd.Detectors.FrobeniusPair

/-! ### The Frobenius cup of the opened letter -/

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section CupLaws

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y)
  (hμ : CodeFamily.Carrier.Hom (P.tensor P) P (coordinateCopy (C := Y))ᴴ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P (onesCol Y))
  (pU : CPass R V (CodeFamily.Carrier.unitC F)) (pP : CPass R V P) (pPP : CPass R V (P.tensor P))
  (uZ : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FO R hV hp P pP)
  (huZ : uZ = (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hu pU pP)
  (mZ : FO R hV hp P pP ⊗ FO R hV hp P pP ⟶ FO R hV hp P pP)
  (hmZ : mZ = (carrierTensorIso R P P hV hp pP pP pPP).hom ≫ carrierHom R hV hp hμ pPP pP)

end CupLaws

end SymPlGH.Evaluation.Odd.Fine

/-! ### The cut of a carrier map fixing the cup, at the position of a side -/

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted
open scoped Kronecker

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q)
  (O : OuterOpening F) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg) (i : Fin (O.n + 2))
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (hi : O.sort i = e σ.s)

end ShoreSide

end SymPlGH.Evaluation.Odd
