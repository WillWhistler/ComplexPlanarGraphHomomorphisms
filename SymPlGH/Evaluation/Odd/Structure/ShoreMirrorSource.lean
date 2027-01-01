module

public import SymPlGH.Evaluation.Odd.Structure.ShoreActions
public import SymPlGH.Evaluation.Odd.Fine.SeedTensor

/-!
# The source identification of the mirror wire (Lemma 15.16)

Lemma 15.16 (the source identification of `W` with `F(V_(R,-1))`; one wire `W` is used, with the same seed and
duality at both shores).

At the matrices `M : ShoreMatrices`, on a joint old opening, at a component passing `V = L1` and `V_(R,-1) = R1`:

* `ShoreMatrices.wR`: the seed of the mirror wire in the coordinates of `V_(R,-1)`, `wR = q^(-1/2) Hᴴ w`, a unit
  vector passed literally (`wR_norm`, `wR_literal`), with `q^(-1/2) H wR = w` (`core_mul_wR`);
* `ShoreMatrices.shoreSeedR`: the opened seed of the mirror wire `W' = F(V_(R,-1))`;
* `ShoreMatrices.srcWire`: **the source identification** `u = q^(-1/2) F(H) : W' → W`, a unitary bimodule map
  (`srcWire_iso`, `srcWire_coiso`) carrying the seed (`shoreSeedR_srcWire`): the map along which the mirror shore is read on
  `W` (`Chains.BimCat.pairPreT`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

include M in
/-- The size `q` is nonzero in `ℂ`. -/
theorem card_ne_zero' : (q : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fin.pos (Classical.arbitrary pair.rightSupport).1).ne'

/-- **The seed of the mirror wire** in the coordinates of `V_(R,-1)`: `wR = q^(-1/2) Hᴴ w`. -/
abbrev wR : Matrix (Fin q) Unit ℂ := hadamardClassScale (Fin q) • ((core D.presentation)ᴴ * M.w)

include M in
/-- `q^(-1/2) H` is an isometry. -/
theorem srcScale_iso :
    (hadamardClassScale (Fin q) • core D.presentation)ᴴ * (hadamardClassScale (Fin q) • core D.presentation) =
      1 := by
  rw [conjTranspose_smul, hadamardClassScale_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hadamardClassScale_mul_self, M.hadamard.conjTranspose_mul, smul_smul, Fintype.card_fin,
    inv_mul_cancel₀ M.card_ne_zero', one_smul]

include M in
/-- `q^(-1/2) H` is a coisometry. -/
theorem srcScale_coiso :
    (hadamardClassScale (Fin q) • core D.presentation) * (hadamardClassScale (Fin q) • core D.presentation)ᴴ =
      1 := by
  rw [conjTranspose_smul, hadamardClassScale_adjoint, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hadamardClassScale_mul_self, M.hadamard.mul_conjTranspose, smul_smul, Fintype.card_fin,
    inv_mul_cancel₀ M.card_ne_zero', one_smul]

/-- **The source carries the mirror seed to the seed**: `q^(-1/2) H wR = w`. -/
theorem core_mul_wR : (hadamardClassScale (Fin q) • core D.presentation) * M.wR = M.w := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hadamardClassScale_mul_self, ← Matrix.mul_assoc,
    M.hadamard.mul_conjTranspose, Matrix.smul_mul, Matrix.one_mul, smul_smul, Fintype.card_fin,
    inv_mul_cancel₀ M.card_ne_zero', one_smul]

/-- **The mirror seed is a unit vector.** -/
theorem wR_norm : (M.wRᴴ * M.wR) () () = 1 := by
  have e : M.wRᴴ * M.wR = M.wᴴ * M.w := by
    rw [← M.core_mul_wR, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ M.wR, M.srcScale_iso,
      Matrix.one_mul]
  rw [e]
  exact M.w_norm

/-- **The mirror seed is passed literally** by both outer codes. -/
theorem wR_literal : Carrier.Literal M.R1 M.wR := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.rightSupport).1⟩
  refine Carrier.literal_of_hom M.srcR1_hom (core D.presentation)ᴴ (q : ℂ) M.card_ne_zero' ?_ ?_ ?_
  · rw [M.hadamard.conjTranspose_mul, Fintype.card_fin]
  · rw [M.hadamard.mul_conjTranspose, Fintype.card_fin]
  · have e : core D.presentation * M.wR = (hadamardClassScale (Fin q))⁻¹ • M.w := by
      rw [← M.core_mul_wR, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hadamardClassScale_ne_zero' (Fin q)),
        one_smul]
    rw [e]
    exact Carrier.Literal.smul _ M.w_literal

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pR1 : CPass O.res V M.R1) (pL1 : CPass O.res V M.L1)

/-- **The seed of the mirror wire** `W' = F(V_(R,-1))`. -/
abbrev shoreSeedR : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ (carrierData O.res M.R1 hV hp pR1).letter :=
  O.wireSeed M.R1 hV hp pR1 M.wR_literal

/-- **The source identification** `u = q^(-1/2) F(H) : W' = F(V_(R,-1)) → W = F(V)` (Lemma 15.16). -/
abbrev srcWire : (carrierData O.res M.R1 hV hp pR1).letter ⟶ (carrierData O.res M.L1 hV hp pL1).letter :=
  carrierHom O.res hV hp (M.srcR1_hom.smul (hadamardClassScale (Fin q))) pR1 pL1

/-- The source identification is an isometry. -/
theorem srcWire_iso : M.srcWire O hV hp pR1 pL1 ≫ BimCat.adj (M.srcWire O hV hp pR1 pL1) = 𝟙 _ := by
  change M.srcWire O hV hp pR1 pL1 ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.srcWire O hV hp pR1 pL1) = 𝟙 _
  rw [adj_carrierHom, carrierHom_comp,
    carrierHom_congr O.res hV hp _ (Carrier.Hom.id M.R1) M.srcScale_iso, carrierHom_id]

/-- The source identification is a coisometry. -/
theorem srcWire_coiso : BimCat.adj (M.srcWire O hV hp pR1 pL1) ≫ M.srcWire O hV hp pR1 pL1 = 𝟙 _ := by
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.srcWire O hV hp pR1 pL1) ≫
      M.srcWire O hV hp pR1 pL1 = 𝟙 _
  rw [adj_carrierHom, carrierHom_comp,
    carrierHom_congr O.res hV hp _ (Carrier.Hom.id M.L1) M.srcScale_coiso, carrierHom_id]

/-- **The source identification carries the mirror seed to the seed**: `v' u = v`. -/
theorem shoreSeedR_srcWire :
    M.shoreSeedR O hV hp pR1 ≫ M.srcWire O hV hp pR1 pL1 = M.shoreSeed O hV hp pL1 := by
  have pU : CPass O.res V (Carrier.unitC (outerCodeFamily _ _ M.hL M.hR)) := passesCarrier_unitC O.res hV hp
  have hφR : Carrier.Hom (Carrier.unitC _) M.R1 M.wR := (Carrier.hom_state_iff M.R1 M.wR).mpr M.wR_literal
  have hφL : Carrier.Hom (Carrier.unitC _) M.L1 M.w := (Carrier.hom_state_iff M.L1 M.w).mpr M.w_literal
  unfold shoreSeedR shoreSeed OuterOpening.wireSeed
  rw [← unit_seed_comp_carrierHom O.res hV hp hφR pU pR1, ← unit_seed_comp_carrierHom O.res hV hp hφL pU pL1,
    Category.assoc, carrierHom_comp]
  congr 1
  exact carrierHom_congr O.res hV hp _ _ M.core_mul_wR _ _

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
