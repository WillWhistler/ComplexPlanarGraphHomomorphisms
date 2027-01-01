module

public import SymPlGH.Evaluation.Odd.Record.HeightFamily
public import SymPlGH.Evaluation.Odd.Record.HeightCornerAt

/-!
# The corner projection applied to a bounded map, at a member

Theorem 15.20 and Lemma 15.24: every saved basis column is one ambient projected coordinate, which gives polynomial
height directly for all matrix elements, including those at intermediate intervals; the retained vectors are
projections of individual ambient columns, by `P P_V = P`.

At a member `C` of the phase calculation over an abstract action, on a word of read pieces:

* `PhaseComp.matBound_corner_mul`: **with the actions of the class three-cycles keys of level `N = |U|`, `𝔇 v` has an
  explicit coordinate bound**: `𝔇 = |G|⁻¹ ∑_σ ∏ W_g` (`PhaseComp.stateMat_corner_eq_sum`), the products padded to
  `N + 3` factors so that all terms share one denominator (`Height.MatBound.pad`).
* `PhaseComp.stateMat_mul_chainOn_of_no_cycles`: **without class three-cycles the members of the family of a join are
  the candidates**: the class group is trivial, so the joined corner state is the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Statement
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerificationData (classThreeCycles cycleList cycleList_spec)
open VerShared (classAverageOp_eq_one)
open VerShared (opCoords classAverageOp permOp classPerms mem_classPerms one_mem_classPerms chainOn blockAverageOp
  classAverageOp_mul_average blockGroup blockGroup_subset blockGroup_nonempty)
open _root_.SymPlGH.Evaluation.Odd.Record.Height (MatBound keyDen keyNum KeyBounded sDen sNum sDen_pos)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **Without class three-cycles the members of the family of a join are the candidates**: the class group is
trivial, so the joined corner state acting as `𝔇₁ ⋆ 𝔇₂` is the corner. -/
theorem stateMat_mul_chainOn_of_no_cycles (A₁ B₁ : List (Fin V.pieces)) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin (A₁ ++ B₁).length → Cl) (hcls : ∀ i j, cls i = cls j → (A₁ ++ B₁).get i = (A₁ ++ B₁).get j)
    (hno : ∀ g, g ∉ classThreeCycles cls)
    (D : C.NMor [] (A₁ ++ B₁)) (hD : D.ω = opCoords (A₁ ++ B₁) (V.classAverageOp (A₁ ++ B₁) cls))
    (y : C.NMor [] (A₁ ++ B₁)) (hy : y.ω = opCoords (A₁ ++ B₁) (blockAverageOp A₁ B₁ cls))
    (𝔇₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × WordIdx R.letterDim (A₁.map V.base)) L.K)
    (𝔇₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × WordIdx R.letterDim (B₁.map V.base)) L.K)
    (hjoin : ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      stateMat (A₁ ++ B₁) y * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ (𝔇₁ * X₁) (𝔇₂ * X₂))
    {X₁ : Matrix (R.Reg × WordIdx R.letterDim (A₁.map V.base)) (R.Reg × Unit) L.K}
    {X₂ : Matrix (R.Reg × WordIdx R.letterDim (B₁.map V.base)) (R.Reg × Unit) L.K}
    (h₁ : R.RightLinVec laws X₁ ∧ 𝔇₁ * X₁ = X₁) (h₂ : R.RightLinVec laws X₂ ∧ 𝔇₂ * X₂ = X₂) :
    stateMat (A₁ ++ B₁) D * chainOn A₁ B₁ X₁ X₂ = chainOn A₁ B₁ X₁ X₂ := by
  have h1 : V.classAverageOp (A₁ ++ B₁) cls = 1 := classAverageOp_eq_one (A₁ ++ B₁) cls hno
  have hav := (classAverageOp_mul_average (A₁ ++ B₁) cls hcls (blockGroup A₁ B₁ cls) (blockGroup_subset A₁ B₁ cls)
    (blockGroup_nonempty A₁ B₁ cls)).1
  rw [h1, Matrix.one_mul] at hav
  have hyD : y = D := by
    apply NMor.ω_injective
    rw [hy, hD, h1]
    exact congrArg (opCoords (A₁ ++ B₁)) hav
  rw [← hyD, hjoin X₁ X₂ h₁.1 h₂.1, h₁.2, h₂.2]

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
