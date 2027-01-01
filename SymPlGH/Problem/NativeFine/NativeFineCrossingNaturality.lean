module

public import SymPlGH.Problem.NativeFine.NativeFineCodeInverse
public import SymPlGH.Problem.Ordinary.OrdinaryCarrierColumns
public import SymPlGH.Problem.Ordinary.OrdinaryAmbientCrossingSlides

/-!
# The paired fine code passes the original crossing

The anchored channel of the actual braid defect acts by code
coefficients. Its commutation gives the cabled naturality at the
original fine crossing and at the original reflected crossing.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.NativeNeutralProbeFamily

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {Z : Type} {V : Z → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  [∀ j, Nonempty (V j)] [Nonempty (Fin l ⊕ Fin r)]
  (F : NativeNeutralProbeFamily R V) (i : Z)

local notation "emb" => P.field.complexEmbedding
local notation "Site" => V i
local notation "J" => F.chart i
local notation "Pair" => orderedProductChart J J
local notation "word" => neutralChannelWord (F.shore i)
local notation "cross" => (NativeProbeExchange.exchange (F.exchange i i))
local notation "Id" => (1 : Matrix (V i) (V i) ℂ)

/-- Both original crossing generators are natural for the
same placed code cable through the two fine sites. -/
theorem selfCodeCrossing_natural
    {E : Matrix (Site × Site) (Site × Site) ℂ} (D : SplitExpectationModel Site E)
    (root : Fin D.blockCount) (rankOne : ∀ a, D.multiplicity a = 1)
    (uniform : ∀ a, D.size a = D.size root)
    (code : D.commutantChannel ∈ R.currentCodeMapBank word word 0 0 Pair Pair)
    (native : SupportedAnchoredExpectation (I := Site) R word 0 Pair E)
    (common : ∀ A, SupportedAnchoredExpectation (I := Site) R word 0 Pair A → E * A = E ∧ A * E = E)
    (real : ∀ x a, star (J x a) = J x a)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b)))
    (finite : (ResidueBoundaryGadget.rays R (operatorContour word word)).Finite) :
    let B := D.uniformAtomChart root
    let reverse := (Id ⊗ₖ B)ᴴ * (successiveCablePassage cross cross * (B ⊗ₖ Id))
    let pass := successiveCablePassage reverseᴴ reverseᴴ
    MatrixPassNatural pass pass cross ∧ MatrixPassNatural pass pass crossᴴ := by
  intro B reverse pass
  let X := F.exchange i i
  let next := restrictBetweenCurrentCharts B B (successiveCarrierPassage cross cross)
  obtain ⟨_,_,iso,coiso,inverse,_,reverseRead⟩ :=
    F.paid_selfCodeInverse i D root rankOne uniform code native common real M conj keep edge left right finite
  change reverse = nextᴴ at inverse
  have cIso : reverseᴴ * reverse = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,coiso]
  have cCoiso : reverse * reverseᴴ = 1 := by rw [inverse,Matrix.conjTranspose_conjTranspose,iso]
  have inclusion : MatrixPassNatural reverse (successiveCablePassage cross cross) B := reverseRead
  have cup := ordinaryHalfPassage_cup_natural_of_flip (successiveCablePassage cross cross)
    (X.cableCup M conj keep edge left right)
  have braid := F.selfBraidDefect_expectation i M conj keep edge left right real finite
  let A (a : Fin D.blockCount) := (D.atomColumnLength root)⁻¹ • D.codeAtom a
  have fixed (a : Fin D.blockCount) :
      D.commutantChannel *ᵥ entries (A a) = entries (A a) := by
    change D.commutantChannel *ᵥ ((D.atomColumnLength root)⁻¹ • entries (D.codeAtom a)) = _
    rw [Matrix.mulVec_smul,D.commutantChannel_fixes_atom]
    rfl
  have slide := ordinaryPairedPassage_hostSlide cross B A (fun _ _ => rfl) X.iso X.coiso cup
    (fun a => SupportedAnchoredExpectation.commute_unitaryHost_of_common D rankOne
      (fun Y h => (common Y h).2) (ordinaryBraidDefect cross) braid (A a) (fixed a))
  exact ordinaryAmbient_crossing_natural cross reverse cIso cCoiso
    (ordinaryRestrictedPair_hostSlide cross B reverse (D.uniformAtomChart_isometry root rankOne uniform) inclusion
        slide)

end SymPlGH.TwoSorted.NativeNeutralProbeFamily
