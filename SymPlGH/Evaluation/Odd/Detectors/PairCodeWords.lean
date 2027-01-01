module

public import SymPlGH.Evaluation.Odd.Detectors.PairPowerCoordinates
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# Coordinates of the two letters of the probe read in the word category (Section 44)

Lemma 15.16 (its inputs are read in the word category of the support pair: every map of
the inputs is a map of words with the same underlying map, and the lift `X` is constructed there).

* `PairCode.liftShoreWords`: coordinates of the two letters of the probe of a shore (`PairCode`) are coordinates of
  the two letters of the probe of that shore read in the word category of shores on one wire (`Shores.liftProbe`),
  with the same matrices and the same underlying maps, for a class `bank` of matrices whose maps are actual among the
  words; `PairCode.liftWords`: the same for a shore of the inputs of Lemma 15.16.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.ReadWords EndAlgebra.FrobeniusProbe
open scoped Matrix

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act'' : ActualClass d}
  {σ : Type} (Sh : Shores act'' σ) (s : σ) {Y : Type} [Fintype Y] [DecidableEq Y]

attribute [local simp] InducedCategory.comp_hom InducedCategory.id_hom

namespace PairCode

/-- **Coordinates of the two letters of the probe of a shore, read in the word category of the shores** (Lemma 15.16):
the same matrices, the same maps of the two letters, actual on the matrices of `bank`. -/
def liftShoreWords (K₀ : PairCode (Sh.sh s).S.X act'' Y) (act : ActualClass (dagger Sh.read d))
    (bank : Matrix (Y × Y) (Y × Y) ℂ → Prop)
    (hbank : ∀ Q (h : K₀.natural Q), bank Q →
      (hm (B := Sh.read) (X := .tensor (.letter (.D s)) (.letter (.D s)))
        (Y := .tensor (.letter (.D s)) (.letter (.D s))) (K₀.map Q h)) ∈ act.actual) :
    PairCode (Sh.liftProbe s) act Y where
  natural := K₀.natural
  bank := bank
  map Q h := hm (K₀.map Q h)
  host Q h := by
    have e := K₀.host Q h
    unfold HostComm₂ hostCable₂ at *
    ext
    exact e
  natural_mul := K₀.natural_mul
  map_mul Q R hQ hR := by
    ext
    exact K₀.map_mul Q R hQ hR
  natural_adjoint := K₀.natural_adjoint
  map_adjoint Q h := by
    ext
    exact K₀.map_adjoint Q h
  map_actual Q h hb := hbank Q h hb
  map_unit Q h fix := by
    ext
    exact K₀.map_unit Q h fix
  natural_transpose := K₀.natural_transpose
  map_cup Q h := by
    have e := K₀.map_cup Q h
    unfold nestCup cupD at *
    ext
    exact e
  natural_one := K₀.natural_one
  map_one := by
    ext
    exact K₀.map_one
  smul_natural := K₀.smul_natural
  natural_of_smul := K₀.natural_of_smul
  map_smul c Q h := by
    ext
    exact K₀.map_smul c Q h
  natural_copy := K₀.natural_copy
  map_copy Q h := by
    ext
    exact K₀.map_copy Q h

/-- **Coordinates of the two letters of the probe of a shore of the inputs, read in the word
category** (Lemma 15.16). -/
abbrev liftWords (pre : SupportPairPre d act'') (s : Bool) (K₀ : PairCode (shoreAt pre s).S.X act'' Y)
    (act : ActualClass (dagger (r195Read pre) d)) (bank : Matrix (Y × Y) (Y × Y) ℂ → Prop)
    (hbank : ∀ Q (h : K₀.natural Q), bank Q →
      (hm (B := r195Read pre) (X := .tensor (.letter (.D s)) (.letter (.D s)))
        (Y := .tensor (.letter (.D s)) (.letter (.D s))) (K₀.map Q h)) ∈ act.actual) :
    PairCode (liftProbe pre s) act Y :=
  liftShoreWords pre.toShores s K₀ act bank hbank

end PairCode

end SymPlGH.Evaluation.Odd.Detectors
