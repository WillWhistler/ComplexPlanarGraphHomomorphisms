module

public import SymPlGH.Paper.Section14StepsBaseVectorMap
public import SymPlGH.Paper.Section14StepsDisplacementFrame

@[expose] public section

attribute [local simp] Function.swap

/-!
# The map `j_ψ` at the datum is realisable (Lemma 14.20 (c))

At a framed product datum, let the colour wire `V` of a side pass a wire `𝕐` by a realisable passage `f` with the
blocks `P_{zx}`, and let `ψ` be a realisable vector on `𝕐`. The map `Z ↦ ∑_{x,z} Z(x, z) P_{zx} ψ` on the matrices
`V ⊗ V^∨` is the passage through `𝕐` with `ψ` inserted, its outgoing colour leg bent back by the cap of `V`
(`insert_bank`, `cap_bank`, `passCap_bank`); restricted to a displacement wire `𝕹` whose projection is realisable
it is, up to `d^{-1/2}`, the map `j_ψ` (`jmap_realisable`).

`baseVectorForm_map` assembles Lemma 14.20 (c): for `ψ` whose matrices lie in a displacement wire `𝕄` and
`𝕹 = 𝕄^*`, `j_ψ : 𝕹 → 𝕐` is realisable, sends the base vector of `𝕹` to `ψ`, commutes with the passages of the
colour, and, when `ψ` is transparent to the other colour and `𝕐` runs from `1` to `1`, with the passages of the other
colour, `𝕹` carrying the passage formed with the exponents `1, 1`; `baseVectorForm_map_right` is the same with the
sides exchanged.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBaseVectorMap

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame
open scoped Kronecker

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **Inserting a vector after a wire**: `x ↦ e_x ⊗ ψ` is realisable from `V` to `V ⊗ 𝕐`. -/
theorem insert_bank (V : FramedWire D ι) (Wy : FramedWire D Y) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) :
    (Matrix.of fun (p : ι × Y) (x : ι) => if p.1 = x then ψ p.2 else 0) ∈
      D.neutralCodeMapBank V.word (Fin.append V.word Wy.word) V.chart (orderedProductChart V.chart Wy.chart) := by
  have U := D.neutralCodeMapBank_parallel V.unit hψ
  have U2 := bank_recast U (show V.len = V.len + 0 from rfl) rfl (by funext i; simp) rfl
    (Equiv.prodPUnit ι).symm (Equiv.refl _) (u' := V.word) (A' := V.chart)
    (v' := Fin.append V.word Wy.word) (B' := orderedProductChart V.chart Wy.chart) ?_ ?_
  · convert U2 using 1
    ext ⟨x', μ⟩ x
    simp [Matrix.kronecker_apply, Matrix.one_apply, eq_comm]
  · ext pins x
    show orderedProductChart V.chart emptyPacketChart (pins ∘ Fin.cast (show V.len + 0 = V.len from rfl)) (x, ()) =
      V.chart pins x
    rw [oPC_apply]
    simp [emptyPacketChart]
  · ext pins x
    rfl

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **Closing the colour legs by the cap after a wire**: `μ ⊗ e_x ⊗ e_z ↦ [x = z] μ` is realisable from
`𝕐 ⊗ V ⊗ V^∨` to `𝕐`. -/
theorem cap_bank (V : FramedWire D ι) (Wy : FramedWire D Y) :
    (Matrix.of fun (μ : Y) (p : Y × (ι × ι)) => if μ = p.1 ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) ∈
      D.neutralCodeMapBank (Fin.append Wy.word (Fin.append V.word V.dualWord)) Wy.word
        (orderedProductChart Wy.chart (orderedProductChart V.chart V.dualChart)) Wy.chart := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have K := D.neutralCodeMapBank_parallel Wy.unit (V.caps_hold mirror edges left right).1
  have K2 := bank_recast K rfl (show Wy.len = Wy.len + 0 from rfl) rfl (by funext i; simp)
    (Equiv.refl _) (Equiv.prodPUnit Y).symm (u' := Fin.append Wy.word (Fin.append V.word V.dualWord))
    (A' := orderedProductChart Wy.chart (orderedProductChart V.chart V.dualChart)) (v' := Wy.word)
    (B' := Wy.chart) ?_ ?_
  · convert K2 using 1
    ext μ ⟨μ', x, z⟩
    simp [Matrix.one_apply, coordCup, eq_comm]
    split_ifs <;> simp_all
  · ext pins x
    rfl
  · ext pins μ
    show orderedProductChart Wy.chart emptyPacketChart (pins ∘ Fin.cast (show Wy.len + 0 = Wy.len from rfl))
      (μ, ()) = Wy.chart pins μ
    rw [oPC_apply]
    simp [emptyPacketChart]

/-- The map on the matrices of `V`: `Z ↦ ∑_{x,z} Z(x, z) P_{zx} ψ`, with `P_{zx}` the blocks of `f`. -/
def passCap (f : Matrix (Y × ι) (ι × Y) ℂ) (ψ : Y → ℂ) : Matrix Y (ι × ι) ℂ :=
  Matrix.of fun μ p => (passageBlock f p.2 p.1 *ᵥ ψ) μ

include positive periodic in
/-- **The passage with `ψ` inserted and the outgoing colour bent back is realisable** on the matrices of `V`. -/
theorem passCap_bank (V : FramedWire D ι) (Wy : FramedWire D Y) {f : Matrix (Y × ι) (ι × Y) ℂ}
    (hf : RealisablePassage V Wy f) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) :
    passCap f ψ ∈ D.neutralCodeMapBank V.matricesWord Wy.word V.matricesChart Wy.chart := by
  have P1 := D.neutralCodeMapBank_parallel (insert_bank V Wy hψ) V.dual.unit
  have P2 := D.neutralCodeMapBank_parallel hf V.dual.unit
  have iso1 : (orderedProductChart (orderedProductChart V.chart Wy.chart) V.dual.chart)ᴴ *
      orderedProductChart (orderedProductChart V.chart Wy.chart) V.dual.chart = 1 :=
    orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ V.iso Wy.iso) V.dual.iso
  have S1 := D.neutralCodeMapBank_series (by rw [iso1]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) P1 P2
  have S2 := D.neutralCodeMapBank_assocOutputRight S1
  have iso2 : (orderedProductChart Wy.chart (orderedProductChart V.chart V.dual.chart))ᴴ *
      orderedProductChart Wy.chart (orderedProductChart V.chart V.dual.chart) = 1 :=
    orderedProductChart_isometry _ _ Wy.iso (orderedProductChart_isometry _ _ V.iso V.dual.iso)
  have S3 := D.neutralCodeMapBank_series (by rw [iso2]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) S2 (cap_bank entryPeriod positive periodic V Wy)
  convert S3 using 1
  · rfl
  ext μ p
  obtain ⟨x, z⟩ := p
  simp only [passCap, passageBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mulVec, dotProduct, Equiv.prodAssoc_symm_apply, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_ite, ite_mul]

omit positive periodic

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- The isometry of a displacement wire into the matrices is realisable from its framed wire. -/
theorem dispBasis_bank [Nonempty ι] (V : FramedWire D ι) (N : DisplacementWire A)
    (proj : RealisableOnMatrices V (dispProj N)) :
    dispBasis N ∈ D.neutralCodeMapBank V.matricesWord V.matricesWord (V.matricesChart * dispBasis N)
      V.matricesChart := by
  obtain ⟨G, s, hs, tab⟩ := proj
  refine ⟨G, s, hs, ?_⟩
  rw [tab, dispProj, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem jmap_eq (f : Matrix (Y × ι) (ι × Y) ℂ) (ψ : Y → ℂ) (N : DisplacementWire A) :
    jmap (passageBlock f) ψ N = (sqd d)⁻¹ • (passCap f ψ * dispBasis N) := by
  ext μ g
  simp only [jmap, jvec_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passCap,
    dispBasis, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

include positive periodic in
/-- **`j_ψ` is realisable** from the framed wire of `𝕹` to `𝕐`. -/
theorem jmap_realisable [Nonempty ι] (V : FramedWire D ι) (Wy : FramedWire D Y) {f : Matrix (Y × ι) (ι × Y) ℂ}
    (hf : RealisablePassage V Wy f) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) (N : DisplacementWire A) (proj : RealisableOnMatrices V (dispProj N)) :
    Realisable (dispFrame V N proj) Wy (jmap (passageBlock f) ψ N) := by
  rw [jmap_eq]
  have S := D.neutralCodeMapBank_series
    (by rw [matricesChart_iso V]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]) (dispBasis_bank V N proj)
    (passCap_bank entryPeriod positive periodic V Wy hf hψ)
  have hs : (sqd d)⁻¹ ≠ 0 := inv_ne_zero (StepsBaseVector.sqd_ne_zero A (Classical.arbitrary ι))
  exact D.neutralCodeMapBank_smul S _ hs

include positive periodic in
/-- **Lemma 14.20 (c) at the datum.** Let the colour wire `V` of a side pass a wire `𝕐` by a realisable
passage `f` with the blocks `P_{zx}`, let `ψ` be a realisable vector on `𝕐` whose matrices
`K_μ(z, x) = ⟨μ, P_{zx} ψ⟩` lie in the displacement wire `𝕄`, and let `𝕹 = 𝕄^*` (`dualWire`), a wire by its
realisable projection. Then `j_ψ(Z) = d^{-1/2} ∑_{x,z} Z(x, z) P_{zx} ψ` is a realisable map from `𝕹` to `𝕐`, it
sends the base vector of `𝕹` to `ψ`, and it commutes with the passages of the colour; and if `ψ` is transparent to
the other colour, for a passage `R` of that colour with which `𝕐` runs from `1` to `1`, then `j_ψ` commutes with the
passages of the other colour as well, `𝕹` carrying the passage formed with the exponents `1, 1`. -/
theorem baseVectorForm_map [Nonempty ι] (V : FramedWire D ι) (Wy : FramedWire D Y)
    {f : Matrix (Y × ι) (ι × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) (M : DisplacementWire A)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M)))
    (proj : RealisableOnMatrices V (dispProj (dualWire M))) :
    Realisable (dispFrame V (dualWire M) proj) Wy (jmap (passageBlock f) ψ (dualWire M)) ∧
    jmap (passageBlock f) ψ (dualWire M) *ᵥ StepsBaseVector.e₀ = ψ ∧
    (∀ z x, passageBlock f z x * jmap (passageBlock f) ψ (dualWire M) =
      jmap (passageBlock f) ψ (dualWire M) * StepsDisplacement.pass (dualWire M) z x) ∧
    ∀ (C : Matrix ι ι ℂ) (Rr : ι → ι → Matrix Y Y ℂ), C.IsHadamard → StepsRuns.RunsFrom C (passageBlock f) Rr 1 1 →
      (∀ yh y, Rr yh y *ᵥ ψ = if yh = y then ψ else 0) →
      (∀ yh y g, StepsOtherColour.kap C 1 1 yh y (basis (dualWire M) g) ∈
        Submodule.span ℂ (Set.range (basis (dualWire M)))) →
      ∀ yh y, Rr yh y * jmap (passageBlock f) ψ (dualWire M) =
        jmap (passageBlock f) ψ (dualWire M) * StepsOtherPassage.compression (dualWire M) C 1 1 yh y := by
  refine ⟨jmap_realisable entryPeriod positive periodic V Wy hf hψ _ proj, jmap_base M blocks hmem,
    jmap_comm M blocks hmem, fun C Rr hC runs transp hmemN yh y => ?_⟩
  have h1 : StepsRuns.pw C 1 = C := by ext x y; simp [StepsRuns.pw]
  exact jmap_comm_other (by rw [h1]; exact hC) runs transp _ hmemN yh y

include positive periodic in
/-- **Lemma 14.20 (c) at the datum, the sides exchanged.** For the colour wire `V` of the right side passing
`𝕐` by `f` with the blocks `R_{ŷy}`, the map `j_ψ(Z) = d^{-1/2} ∑_{y,ŷ} Z(y, ŷ) R_{ŷy} ψ` from `𝕹 = 𝕄^*` is
realisable, sends the base vector to `ψ` and commutes with the passages of the right colour; and if `ψ` is
transparent to the left colour, with a passage `L` with which `𝕐` runs from `1` to `1`, it commutes with the
passages of the left colour, `𝕹` carrying the array `X ↦ ∑_{x'} P_{x'x} X P_{x'z}` formed with the exponents
`1, 1` (`kap Cᵀ (-1) (-1)`, `kap_transpose_neg`). -/
theorem baseVectorForm_map_right [Nonempty ι] (V : FramedWire D ι) (Wy : FramedWire D Y)
    {f : Matrix (Y × ι) (ι × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) (M : DisplacementWire A)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M)))
    (proj : RealisableOnMatrices V (dispProj (dualWire M))) :
    Realisable (dispFrame V (dualWire M) proj) Wy (jmap (passageBlock f) ψ (dualWire M)) ∧
    jmap (passageBlock f) ψ (dualWire M) *ᵥ StepsBaseVector.e₀ = ψ ∧
    (∀ yh y, passageBlock f yh y * jmap (passageBlock f) ψ (dualWire M) =
      jmap (passageBlock f) ψ (dualWire M) * StepsDisplacement.pass (dualWire M) yh y) ∧
    ∀ (C : Matrix ι ι ℂ) (n₀ : ℕ), C.IsHadamard → 0 < n₀ → (∀ x y, C x y ^ n₀ = 1) →
      ∀ Ll : ι → ι → Matrix Y Y ℂ, StepsRuns.RunsFrom C Ll (passageBlock f) 1 1 →
      (∀ z x, Ll z x *ᵥ ψ = if z = x then ψ else 0) →
      (∀ z x g, StepsOtherColour.kap Cᵀ (-1) (-1) z x (basis (dualWire M) g) ∈
        Submodule.span ℂ (Set.range (basis (dualWire M)))) →
      ∀ z x, Ll z x * jmap (passageBlock f) ψ (dualWire M) =
        jmap (passageBlock f) ψ (dualWire M) * StepsOtherPassage.compression (dualWire M) Cᵀ (-1) (-1) z x := by
  refine ⟨jmap_realisable entryPeriod positive periodic V Wy hf hψ _ proj, jmap_base M blocks hmem,
    jmap_comm M blocks hmem, fun C n₀ hC hn₀ roots Ll runs transp hmemN z x => ?_⟩
  exact jmap_comm_other_right hC hn₀ roots runs transp _ hmemN z x

end SymPlGH.Paper.StepsBaseVectorMap
