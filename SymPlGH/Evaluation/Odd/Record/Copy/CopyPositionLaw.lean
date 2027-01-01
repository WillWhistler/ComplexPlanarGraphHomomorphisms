module

public import SymPlGH.Evaluation.Odd.Record.Copy.CopyPositionGlue
public import SymPlGH.Evaluation.Odd.Selection.GradeCode
public import SymPlGH.Evaluation.Odd.Selection.Loops
public import SymPlGH.Core.SplitBlockUnitaryCoordinates
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTransport
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyChartGlue
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCrossedSupport
public import SymPlGH.Evaluation.Odd.Record.ReferenceStar

/-!
# The copy chart law from the commutant on the cuts under the position (Lemma 15.17, Section 15)

Lemma 15.17 (the commutant of the turned right action on `S_i` is `L_i` by the double
commutant; `h_i` the central support of `S_i`), Lemma 15.17 (`κ(j_i ⊗ x) = x p_i`), Section 15 (the chart reaches the
pad of the position).

* `exists_refRightMat_at_matCut`: **the commutant (A) at a cut given as a matrix over the field**: for a self-adjoint
  cut `p` commuting with the reference algebra and with the charts of the loop states, with matrix units of the
  vacuum block summing to `p` in the bicommutant of the turned right action and the parity, and the count at `p`,
  `atUnit(Ψ c) p = R_k p` with `k` over the field;
* `eq_cupRmul_of_position_support`: **the copy chart law**: if the chart `Z` of `c` is fixed by the position `E`,
  the cuts `p_a` lie under orthogonal central right blocks `q_(j a)` and cover `E`, `Z p_a = R(k_(j a)) p_a`, the
  position is the right cut of its blocks (`E = R(Σ_j q_j)`), the chart of `c` commutes with the reference algebra
  and is self-adjoint, and `h` is a central self-adjoint idempotent support of the letter, then
  `Φ ∘ c = cup ∘ r(ε)` with `ε = (Σ_j q_j)(Σ_j q_j k_j) h` central and self-adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Selection

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The copy chart law glued over the cuts under the position** (Section 15 and Lemma 15.17): with the premises
of `eq_refRightMat_of_position` for the chart `Z` of `c`, the position the right cut of its blocks, the chart of
`c` commuting with the reference algebra and self-adjoint, and a central self-adjoint idempotent support `h` of the
letter, `Φ ∘ c = cup ∘ r(ε)` for `ε = (Σ_j q_j)(Σ_j q_j k_j) h`, central and self-adjoint. -/
theorem eq_cupRmul_of_position_support {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : CategoryTheory.ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) {H : List (Fin R.letters)}
    (Φ : R.OMap H [R.dual d, d]) (hΦ : R.OBimod laws Φ) {c : R.OMap [] H} (hc : R.OBimod laws c)
    {J : Type} [Fintype J] [DecidableEq J]
    (q k : J → R.Reg → L.K) (hqq : ∀ j j', R.prod (q j') (q j) = if j = j' then q j else 0)
    {A : Type} [Fintype A] (blk : A → J)
    (p : A → Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K)
    (E : Matrix (R.Reg × WordIdx R.letterDim [d]) (R.Reg × WordIdx R.letterDim [d]) L.K)
    (hcover : ∑ a, p a = E) (hpq : ∀ a, refRightMat laws d (q (blk a)) * p a = p a)
    (hZE : atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) * E =
      atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)))
    (hk : ∀ a, atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) * p a =
      refRightMat laws d (k (blk a)) * p a)
    (hEq : E = refRightMat laws d (∑ j, q j))
    (hRc : ∀ r ∈ refRightAlg laws d, copyChartOp laws d hdd Φ c * r = r * copyChartOp laws d hdd Φ c)
    (hcs : (copyChartOp laws d hdd Φ c)ᴴ = copyChartOp laws d hdd Φ c)
    {h : R.Reg → L.K} (hh : R.IsCentral h) (hh1 : refRightMat laws d h = 1)
    (hker : ∀ m, refRightMat laws d m = 0 → R.prod m h = 0) (hhs : R.star h = h) (hhh : R.prod h h = h) :
    R.IsCentral (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h) ∧
      R.star (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h) =
        R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h ∧
      ocomp laws Φ c = ocomp laws cup (rmulO laws (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h)) := by
  have hZ0 := eq_refRightMat_of_position d q k hqq blk p E _ hcover hpq hZE hk
  have hZ : atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) =
      refRightMat laws d (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) := by
    rw [hZ0, hEq, refRightMat_mul]
  have hcomm : ∀ r, refRightMat laws d (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) * refRightMat laws d r =
      refRightMat laws d r * refRightMat laws d (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) := by
    intro r
    rw [← hZ]
    have h1 := hRc _ (Submodule.subset_span ⟨r, rfl⟩)
    unfold copyChartOp at h1
    rw [← Matrix.map_mul, ← Matrix.map_mul] at h1
    exact Matrix.map_injective (RingHom.injective L.complexEmbedding) h1
  have hcen := isCentral_of_refRightMat_comm_support d hh hker hcomm
  have hZf : atUnit (R.regAlgebra laws) (stateOpO laws d hdd (ocomp laws Φ c)) =
      refRightMat laws d (R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h) := by
    rw [refRightMat_prod_support d hh1]
    exact hZ
  set εf := R.prod (R.prod (∑ j, q j) (∑ j, R.prod (q j) (k j))) h with hεf
  have hR : refRightMat laws d (R.star εf) = refRightMat laws d εf := by
    apply Matrix.map_injective (RingHom.injective L.complexEmbedding)
    show (refRightMat laws d (R.star εf)).map L.complexEmbedding = (refRightMat laws d εf).map L.complexEmbedding
    rw [← refRightMat_star, ← hZf]
    exact hcs
  have h0 : refRightMat laws d (R.star εf - εf) = 0 := by
    have e : refRightMat laws d (R.star εf - εf) = refRightMat laws d (R.star εf) - refRightMat laws d εf :=
      map_sub (refRightLin laws d) _ _
    rw [e, hR, sub_self]
  have h2 : R.prod (R.star εf) h = R.prod εf h := by
    have := hker _ h0
    rw [R.prod_sub_left'] at this
    exact sub_eq_zero.mp this
  have h3 : R.prod εf h = εf := by
    rw [hεf, R.prod_assoc laws, hhh]
  have h4 : R.prod (R.star εf) h = R.star εf := by
    calc R.prod (R.star εf) h = R.prod (R.star εf) (R.star h) := by rw [hhs]
      _ = R.star (R.prod h εf) := (star_prod laws h εf).symm
      _ = R.star (R.prod εf h) := by rw [prod_comm_of_central hh εf]
      _ = R.star εf := by rw [h3]
  refine ⟨hcen, ?_, eq_cupRmul_of_atUnit hdd P hε hcup hη (obimod_ocomp hΦ hc) hcen hZf⟩
  rw [← h4, h2, h3]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
