module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyPositionLaw

/-!
# The inputs of the copy chart law on the cuts under the position, as one record (Lemma 15.17)

Lemma 15.17 (`κ(j_i ⊗ x) = x p_i`), Section 15.

* `RecordDatum.PositionCopyData`: for a map `Φ` into the middle pair and a state `c`, the cuts `p_a` under the right
  blocks `q_(j a)` covering the position `E = R(Σ_j q_j)`, the chart `Z` of `c` fixed by `E` with
  `Z p_a = R(k_(j a)) p_a`, commuting with the reference algebra and self-adjoint;
* `RecordDatum.PositionCopyData.law`: from it and a central self-adjoint idempotent support `h`,
  `Φ ∘ c = cup ∘ r(ε)` with `ε = (Σ_j q_j)(Σ_j q_j k_j) h`, central and self-adjoint;
* `RecordDatum.cupRmul_support_centralStar`: a bimodule state `cup ∘ r(ε)` equals `cup ∘ r(ε h)` with `ε h` central
  (and self-adjoint when `R_ε` is), for the support `h` of the letter;
* `RecordDatum.star_prod_of_orthSum`: a sum of orthogonal self-adjoint idempotents is a self-adjoint idempotent
  (the premises `hhs`, `hhh` for a support made of block units).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The inputs of the copy chart law on the cuts under the position** (Section 15 and Lemma 15.17). -/
structure PositionCopyData (laws : R.Laws) {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    {H : List (Fin R.letters)} (Φ : R.OMap H [R.dual d, d]) (c : R.OMap [] H) {J : Type} [Fintype J]
    (q k : J → R.Reg → L.K) where
  /-- the index set of the cuts -/
  A : Type
  [fA : Fintype A]
  /-- the right block above each cut -/
  blk : A → J
  /-- the cuts -/
  p : A → Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K
  /-- the position -/
  E : Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K
  hcover : ∑ a, p a = E
  hpq : ∀ a, refRightMat laws d (q (blk a)) * p a = p a
  hZE : atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) * E =
    atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c))
  hk : ∀ a, atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) * p a =
    refRightMat laws d (k (blk a)) * p a
  hEq : E = refRightMat laws d (∑ j, q j)
  hRc : ∀ r ∈ refRightAlg laws d, copyChartOp laws d hdd Φ c * r = r * copyChartOp laws d hdd Φ c
  hcs : (copyChartOp laws d hdd Φ c)ᴴ = copyChartOp laws d hdd Φ c

/-- **The copy chart law from its inputs on the cuts under the position** (Lemma 15.17). -/
theorem PositionCopyData.law {laws : R.Laws} {d : Fin R.letters} {hdd : R.dual (R.dual d) = d}
    (P : CategoryTheory.ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) {H : List (Fin R.letters)}
    {Φ : R.OMap H [R.dual d, d]} (hΦ : R.OBimod laws Φ) {c : R.OMap [] H} (hc : R.OBimod laws c)
    {J : Type} [Fintype J] [DecidableEq J] {q k : J → R.Reg → L.K}
    (hqq : ∀ j j', R.prod (q j') (q j) = if j = j' then q j else 0)
    (D : PositionCopyData laws hdd Φ c q k)
    {h : R.Reg → L.K} (hh : R.IsCentral h) (hh1 : refRightMat laws d h = 1)
    (hker : ∀ m, refRightMat laws d m = 0 → R.prod m h = 0) (hhs : R.star h = h) (hhh : R.prod h h = h) :
    R.IsCentral (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h) ∧
      R.star (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h) =
        R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h ∧
      ocomp laws Φ c = ocomp laws cup (rmulO laws (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h)) :=
  letI := D.fA
  eq_cupRmul_of_position_support hdd P hε hcup hη Φ hΦ hc q k hqq D.blk D.p D.E D.hcover D.hpq D.hZE D.hk D.hEq
    D.hRc D.hcs hh hh1 hker hhs hhh

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
