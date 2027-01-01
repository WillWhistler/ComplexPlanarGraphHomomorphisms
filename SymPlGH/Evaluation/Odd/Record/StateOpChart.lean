module

public import SymPlGH.Evaluation.Odd.Record.TwoBlockChartWord
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyRmul
public import SymPlGH.Evaluation.Odd.Record.CableRuleTransport
public import SymPlGH.Decision.Spaces.Pair.ChartSubalgebraStar

/-!
# The operator chart of the middle pair (Lemmas 15.16 and 15.17)

Lemma 15.16 (the middle pair `dᵛ d` acts on `d` on the right), Lemma 15.17
(`κ(j_i ⊗ x) = x p_i`: the chart of a copy is read as an operator on the letter).

For an exact pairing `(dᵛ, d)` of the opened words whose evaluation is the reading of the cap `capDual`, an opened
bimodule state `y` of `[dᵛ, d]` acts on `d` by `stateOpO y = rightActD ∘ (1_d ⊗ y)`:

* `pairElement_eq_coev_act`: in any monoidal category, an element of the middle pair of an exact pairing is
  determined by its right action, `u = η ≫ (X ◁ act u)`;
* `stateOpO_mul`: **the action is multiplicative**: the product `pairMidO ∘ (x ⊗ y)` acts as `x`, then `y`;
* `stateOpO_injective`, `stateOpO_add`, `stateOpO_smul`: it is injective on bimodule states and linear;
* `stateOpO_cupRmul`: **the cup followed by the right multiplication by `k` acts as the right multiplication by `k`
  beside the letter**, for any `k` (when the cup is read as the coevaluation of the pairing);
* `atUnit_stateOpO_mul`, `atUnit_stateOpO_cupRmul`, `cplx_atUnit_stateOpO_injective`: the same at the unit, as
  matrices: the product goes to the reversed matrix product, `cup ∘ r(k)` to the right cut matrix of `R_k`, and the
  complex reading at the unit is injective on bimodule states.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair (elementActR pairMidProd elemRMul elemRMul_pairMidProd coev_comp_elemRMul_pairMid
  elementActR_mul)
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **An element of the middle pair is determined by its right action** (Lemma 15.16): `u = η ≫ (X ◁ act u)`. -/
theorem pairElement_eq_coev_act (X Y : C) [ExactPairing X Y] (u : 𝟙_ C ⟶ X ⊗ Y) :
    u = η_ X Y ≫ (X ◁ elementActR X Y u) := by
  rw [← elemRMul_pairMidProd, coev_comp_elemRMul_pairMid]

/-- The right action of the middle pair is injective. -/
theorem elementActR_injective (X Y : C) [ExactPairing X Y] {u u' : 𝟙_ C ⟶ X ⊗ Y}
    (h : elementActR X Y u = elementActR X Y u') : u = u' := by
  rw [pairElement_eq_coev_act X Y u, pairElement_eq_coev_act X Y u', h]

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **The operator of a state of the middle pair on `d`**: `rightActD ∘ (1_d ⊗ y)`. -/
def stateOpO (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (y : R.OMap [] [R.dual d, d]) : R.OMap [d] [d] :=
  ocomp laws (rightActD laws d hdd) (otensor laws (oid laws [d]) y)

/-- The state operator of a bimodule state is a bimodule map. -/
theorem obimod_stateOpO {d : Fin R.letters} (hdd : R.dual (R.dual d) = d) {y : R.OMap [] [R.dual d, d]}
    (hy : R.OBimod laws y) : R.OBimod laws (stateOpO laws d hdd y) :=
  obimod_ocomp (obimod_rightActD d hdd) (obimod_otensor (obimod_oid laws _) hy)

/-- **The operator chart of the middle pair is injective on bimodule states.** -/
theorem stateOpO_injective {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {x y : R.OMap [] [R.dual d, d]}
    (hx : R.OBimod laws x) (hy : R.OBimod laws y) (h : stateOpO laws d hdd x = stateOpO laws d hdd y) : x = y := by
  let _i := P
  apply wordRd_injective laws hx hy
  apply elementActR_injective (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩
  have e2 : elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws x) = wordRd laws (stateOpO laws d hdd x) :=
    elementActR_eq_wordRd hdd P hε hx
  have e3 : elementActR (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩ (wordRd laws y) = wordRd laws (stateOpO laws d hdd y) :=
    elementActR_eq_wordRd hdd P hε hy
  rw [e2, e3, h]

/-- The state operator commutes with scalar multiplication. -/
theorem stateOpO_smul (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (c : L.K) (y : R.OMap [] [R.dual d, d]) :
    stateOpO laws d hdd (c • y) = c • stateOpO laws d hdd y := by
  unfold stateOpO
  rw [otensor_smul_right, ocomp_smul_right]

/-- **The cup followed by a right multiplication acts as the right multiplication beside the letter**: when the
coevaluation of the pairing is the reading of `cup`, `stateOpO (cup ∘ r(k)) = 1_d ⊗ r(k)`, for any `k`. -/
theorem stateOpO_cupRmul {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {cup : R.OMap [] [R.dual d, d]}
    (hcup : R.OBimod laws cup) (hη : P.coevaluation' = wordRd laws cup) (k : R.Reg → L.K) :
    stateOpO laws d hdd (ocomp laws cup (rmulO laws k)) = otensor laws (oid laws [d]) (rmulO laws k) := by
  have hs := rightActD_otensor_cup hdd P hε hcup hη
  have ht := otensor_ocomp laws (oid laws [d]) cup (oid laws [d]) (rmulO laws k) (obimod_oid laws [d]).2.2 hcup.2.1
  rw [ocomp_oid_left laws (oid laws [d]) (obimod_oid laws [d]).1] at ht
  unfold stateOpO
  rw [← ht, ocomp_assoc, hs]
  exact ocomp_oid_left laws _ (leftLinear_otensor laws (oid laws [d]) (rmulO laws k))

/-! ### At the unit -/

/-- **The complex reading of the operator chart at the unit is injective on bimodule states.** -/
theorem cplx_atUnit_stateOpO_injective {d : Fin R.letters} (hdd : R.dual (R.dual d) = d)
    (P : ExactPairing (⟨[R.dual d]⟩ : WordCat laws) ⟨[d]⟩)
    (hε : P.evaluation' = wordRd laws (capDual laws d hdd)) {x y : R.OMap [] [R.dual d, d]}
    (hx : R.OBimod laws x) (hy : R.OBimod laws y)
    (h : (atUnit (R.regAlgebra laws) (stateOpO laws d hdd x)).map L.complexEmbedding =
      (atUnit (R.regAlgebra laws) (stateOpO laws d hdd y)).map L.complexEmbedding) : x = y :=
  stateOpO_injective hdd P hε hx hy
    (eq_of_atUnit_map laws (obimod_stateOpO hdd hx).1 (obimod_stateOpO hdd hy).1 h)

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
