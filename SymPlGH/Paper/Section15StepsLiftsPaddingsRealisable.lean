module

public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15StepsLiftsEncodingMorita

/-!
# Section 15.11, group D8: the paddings of a lift read through a realisation (Lemma 15.46)

The paddings `φ`, `ψ` of a lift, read through the encoding `A` of the lift by the cap of the leg, are planar
composites of the passage `D_host` of the object through the host and the vector `Ω`:

* `hostCapMap`, `hostCapMap_realisable`: `(Ω^* ⊗ 1)(1_H ⊗ D)`, a map `H ⊗ X ⊗ M ⊗ H → H ⊗ X`;
* `hostSplitMap`, `hostSplitMap_realisable`: `(D ⊗ 1_M)(1 ⊗ Ω)`, a map `X ⊗ M → M ⊗ H ⊗ X ⊗ M`;
* `psi_encoding_adjoint`: `ψ (A^* ⊗ 1_H) = (Ω^* ⊗ 1)(1_H ⊗ D_host)`;
* `encodingR_phi`: `(1_M ⊗ B) φ = (D_host ⊗ 1_M)(1 ⊗ Ω)`, `B` the second encoding (`B = A` by the Morita
  clause);
* `paddingPsi_realisable`, `paddingPhi_realisable`: for a realisable readout `J` and `ρ = J A`,
  `ψ (ρ^* ⊗ 1_H)` and `ν⁻¹ (1_M ⊗ ρ) φ` are realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 512

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  (Cy : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {Hh Xo Mm : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Xo] [DecidableEq Xo] [Fintype Mm] [DecidableEq Mm]

local notation "LP" => FramedCyclicPresentation.localPalette D period

open WordChart

/-- **The cap of a passage `D : X ⊗ M H → M H ⊗ X` by `Ω^*`**, a map `H ⊗ X ⊗ M ⊗ H → H ⊗ X`:
`(Ω^* ⊗ 1)(1_H ⊗ D)`. -/
def hostCapMap (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    Matrix (Hh × Xo) ((Hh × (Xo × Mm)) × Hh) ℂ :=
  Matrix.of fun o i => ∑ m' : Mm, star (Om (i.1.1, m')) * Dm ((m', o.1), o.2) (i.1.2.1, (i.1.2.2, i.2))

include Cy conj keep in
/-- **The cap of a passage by `Ω^*` is realisable** when `Ω` and the passage are. -/
theorem hostCapMap_realisable {Hc : WordChart LP Hh} {Xc : WordChart LP Xo} {Mc : WordChart LP Mm}
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) (hM : Mc.Realisable Mc 1)
    (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (hΩ : (emptyWord (R := LP)).Realisable (Hc.tensor Mc) (Matrix.of fun a (_ : Unit) => Om a))
    (hD : (Xc.tensor (Mc.tensor Hc)).Realisable ((Mc.tensor Hc).tensor Xc) Dm) :
    ((Hc.tensor (Xc.tensor Mc)).tensor Hc).Realisable (Hc.tensor Xc) (hostCapMap Om Dm) := by
  have hXM : (Xc.tensor Mc).Realisable (Xc.tensor Mc) (1 : Matrix (Xo × Mm) (Xo × Mm) ℂ) :=
    Realisable.one_tensor_one hX hM
  have hHX : (Hc.tensor Xc).Realisable (Hc.tensor Xc) (1 : Matrix (Hh × Xo) (Hh × Xo) ℂ) :=
    Realisable.one_tensor_one hH hX
  have r1 := Realisable.assocR hH hXM hH
  have r2 := hH.tensor (Realisable.assocR hX hM hH)
  have s := hH.tensor hD
  have r3 := hH.tensor (Realisable.assocR hM hH hX)
  have r4 := Realisable.assocL hH hM hHX
  have c := (hΩ.adjoint Cy conj keep).tensor hHX
  have u := hHX.unitLeft_symm
  refine (((((((r1.comp r2).comp s).comp r3).comp r4).comp c).comp u)).of_eq ?_
  ext ⟨h', ξ'⟩ ⟨⟨h, ξ, m⟩, h''⟩
  simp only [hostCapMap, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.punitProd_symm_apply, Equiv.punitProd_apply, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Fintype.univ_punit, Finset.sum_singleton]

/-- **The splitting of a passage `D : X ⊗ M H → M H ⊗ X` by `Ω`**, a map `X ⊗ M → M ⊗ H ⊗ X ⊗ M`:
`(D ⊗ 1_M)(1 ⊗ Ω)`. -/
def hostSplitMap (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ) :
    Matrix (Mm × (Hh × (Xo × Mm))) (Xo × Mm) ℂ :=
  Matrix.of fun o i => ∑ h : Hh, Om (h, o.2.2.2) * Dm ((o.1, o.2.1), o.2.2.1) (i.1, (i.2, h))

include Cy conj keep in
/-- **The splitting of a passage by `Ω` is realisable** when `Ω` and the passage are. -/
theorem hostSplitMap_realisable {Hc : WordChart LP Hh} {Xc : WordChart LP Xo} {Mc : WordChart LP Mm}
    (hH : Hc.Realisable Hc 1) (hX : Xc.Realisable Xc 1) (hM : Mc.Realisable Mc 1)
    (Om : Hh × Mm → ℂ) (Dm : Matrix ((Mm × Hh) × Xo) (Xo × (Mm × Hh)) ℂ)
    (hΩ : (emptyWord (R := LP)).Realisable (Hc.tensor Mc) (Matrix.of fun a (_ : Unit) => Om a))
    (hD : (Xc.tensor (Mc.tensor Hc)).Realisable ((Mc.tensor Hc).tensor Xc) Dm) :
    (Xc.tensor Mc).Realisable (Mc.tensor (Hc.tensor (Xc.tensor Mc))) (hostSplitMap Om Dm) := by
  have hXM : (Xc.tensor Mc).Realisable (Xc.tensor Mc) (1 : Matrix (Xo × Mm) (Xo × Mm) ℂ) :=
    Realisable.one_tensor_one hX hM
  have hHM : (Hc.tensor Mc).Realisable (Hc.tensor Mc) (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ) :=
    Realisable.one_tensor_one hH hM
  have hMH : (Mc.tensor Hc).Realisable (Mc.tensor Hc) (1 : Matrix (Mm × Hh) (Mm × Hh) ℂ) :=
    Realisable.one_tensor_one hM hH
  have u := hXM.unitRight Cy conj keep
  have o := hXM.tensor hΩ
  have r1 := Realisable.assocR hX hM hHM
  have r2 := hX.tensor (Realisable.assocL hM hH hM)
  have r3 := Realisable.assocL hX hMH hM
  have s := hD.tensor hM
  have r4 := Realisable.assocR hMH hX hM
  have r5 := Realisable.assocR hM hH hXM
  refine ((((((((u.comp o).comp r1).comp r2).comp r3).comp s).comp r4).comp r5)).of_eq ?_
  ext ⟨m', h', ξ', m''⟩ ⟨ξ, m⟩
  simp only [hostSplitMap, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply, Equiv.prodPUnit_symm_apply, Prod.mk.injEq, ite_and,
    mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel, Fintype.univ_punit, Finset.sum_singleton]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Generic

section Lifts

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The padding `ψ` read through the encoding**: `ψ (A^* ⊗ 1_H) = (Ω^* ⊗ 1)(1_H ⊗ D_host)`. -/
theorem psi_encoding_adjoint {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    Y.Λ.ψ * ((liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      hostCapMap (capVec M sort pc) (liftHostPass (M := M) (sort := sort) cX) := by
  rw [liftHostPass_eq Y hP]
  ext ⟨h', ξ'⟩ ⟨⟨h, ξ, m⟩, h''⟩
  simp only [hostCapMap, liftEncoding, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, star_sum, star_mul', star_star, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_last_first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The padding `φ` read through the second encoding**: `(1_M ⊗ B) φ = (D_host ⊗ 1_M)(1 ⊗ Ω)`. -/
theorem encodingR_phi {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX)
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc) :
    ((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ liftEncodingR Y) * Y.Λ.φ =
      hostSplitMap (capVec M sort pc) (liftHostPass (M := M) (sort := sort) cX) := by
  rw [liftHostPass_eq Y hP]
  ext ⟨m', h', ξ', m''⟩ ⟨ξ, m⟩
  simp only [hostSplitMap, liftEncodingR, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Prod.mk.injEq, ite_and,
    ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [sum_three_last_first]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Lifts

section Charged

open WordChart SymPlGH.Evaluation.Odd.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {N : ℕ} (sort : Fin (N + 1) → Bool)

local notation "LP" => FramedCyclicPresentation.localPalette D period
local notation "G" => CodeFamily.Tup (shoreFamily M) sort
local notation "K" => shoreKindCharts M
local notation "LC" => KindCharts.listChart (shoreKindCharts M) sort
local notation "Ls" => KindCharts.legString (shoreKindCharts M)

include xfer conj keep in
/-- **The padding `ψ` read through a realisation read out of a realisable readout is realisable**:
`ψ (ρ^* ⊗ 1_H) = (Ω^* ⊗ 1)(1_H ⊗ D_host)(J^* ⊗ 1_H)`, `ρ = J A`. -/
theorem paddingPsi_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ}
    {Xo : Type} [Fintype Xo] [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : ((((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc))
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX [])) :
    ((((LC).tensor (Ls (realPow n))).tensor ((LC).tensor (Ls [false])))).Realisable (((LC).tensor (Ls [false])).tensor Xc)
      (Y.Λ.ψ * ((Jm * liftEncoding Y)ᴴ ⊗ₖ (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))) := by
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hcap := hostCapMap_realisable C conj keep hH hX hM _ _
    (capVec_realisable M xfer conj keep sort hunit hconc positive pc hHs hMs)
    (liftHostPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX h0)
  have hJa := (hJ.adjoint C conj keep).tensor hH
  refine (hJa.comp hcap).of_eq ?_
  rw [← psi_encoding_adjoint Y hP, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

include xfer conj keep in
/-- **The padding `φ` read through a realisation read out of a realisable readout is realisable**:
`ν⁻¹ (1_M ⊗ ρ) φ = ν⁻¹ (1_M ⊗ J)(D_host ⊗ 1_M)(1 ⊗ Ω)`, `ρ = J A`, when the two encodings agree, `B = A`. -/
theorem paddingPhi_realisable (hunit : UnitRealisable (M := M) (sort := sort))
    (hconc : ConcatsRealisable (M := M) (sort := sort)) (positive : 0 < q) {pc : G → ℂ}
    {Xo : Type} [Fintype Xo] [DecidableEq Xo] {Xc : WordChart LP Xo} (hX : Xc.Realisable Xc 1)
    {cX : ∀ T : List Bool, Matrix ((G × strType q (padded T)) × Xo) (Xo × (G × strType q (padded T))) ℂ}
    (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) (n : ℕ)
    (Jm : Matrix (G × strType q (realPow n)) ((G × strType q [false]) × (Xo × (G × strType q [true]))) ℂ)
    (hJ : ((((LC).tensor (Ls [false])).tensor (Xc.tensor ((LC).tensor (Ls [true]))))).Realisable
      ((LC).tensor (Ls (realPow n))) Jm)
    (hHs : (K).Realisable sort [false] [false] (legHs (K) sort pc))
    (hMs : (K).Realisable sort [true] [true] (legMs (q := q) sort pc))
    (hP : legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc)
    (hB : liftEncodingR Y = liftEncoding Y)
    (h0 : (Xc.tensor ((LC).tensor (Ls (padded [])))).Realisable (((LC).tensor (Ls (padded []))).tensor Xc) (cX []))
    (ν : ℝ) (hν : ν ≠ 0)
    (hνK : ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = (ν : ℂ)) :
    (Xc.tensor ((LC).tensor (Ls [true]))).Realisable (((LC).tensor (Ls [true])).tensor ((LC).tensor (Ls (realPow n))))
      (((ν : ℂ)⁻¹) • (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ (Jm * liftEncoding Y)) *
        Y.Λ.φ)) := by
  obtain ⟨a, ha⟩ := hνK
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have hne : a⁻¹ ≠ 0 := by
    intro h0'
    have e := congrArg D.presentation.field.complexEmbedding h0'
    rw [map_zero, map_inv₀, ha] at e
    exact inv_ne_zero hν' e
  have hLC := listChart_wire (M := M) xfer positive sort
  have hH := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [false])
  have hM := Realisable.one_tensor_one hLC (legString_wire (M := M) C positive [true])
  have hsplit := hostSplitMap_realisable C conj keep hH hX hM _ _
    (capVec_realisable M xfer conj keep sort hunit hconc positive pc hHs hMs)
    (liftHostPass_realisable M xfer conj keep sort hconc positive (pc := pc) hX h0)
  refine ((hsplit.comp (hM.tensor hJ)).smul hne).of_eq ?_
  rw [map_inv₀, ha, ← encodingR_phi Y hP, hB, ← Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

end Charged

section Places

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **At a place, the legs are cut by self-adjoint idempotents and `ev ev^* = λ₀` with `λ₀ = |S| |T| / q`**,
a nonzero element of the field. -/
theorem place_leg_facts {pc : G → ℂ} (hpc : IsPlace M sort pc) :
    legMs (q := q) sort pc * legMs (q := q) sort pc = legMs (q := q) sort pc ∧
    (legMs (q := q) sort pc)ᴴ = legMs (q := q) sort pc ∧
    legHs (shoreKindCharts M) sort pc * legHs (shoreKindCharts M) sort pc = legHs (shoreKindCharts M) sort pc ∧
    ∃ lam : ℂ, lam ≠ 0 ∧
      legCap (shoreKindCharts M) sort pc * (legCap (shoreKindCharts M) sort pc)ᴴ = lam • 1 ∧
      ∃ t : D.presentation.field.K, D.presentation.field.complexEmbedding t = lam := by
  obtain ⟨lnum, rnum, hl, hr, a, b, ha, hb, rfl⟩ := hpc
  have fa := shore_flipsL M hl ha
  have fb := shore_flipsR M hr hb
  obtain ⟨hg, hpos⟩ := legCap_gram_shore M sort lnum rnum hl hr a b ha hb
  refine ⟨adjLeft_place_idem sort fa fb, adjLeft_place_herm sort fa fb, adjRight_place_idem sort _ fa fb,
    _, ?_, hg, ((pair.rightSupport.card : D.presentation.field.K) * pair.leftSupport.card * (q : D.presentation.field.K)⁻¹),
    ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  · rw [map_mul, map_mul, map_inv₀, map_natCast, map_natCast, map_natCast]
    push_cast
    rfl

end Places

end SymPlGH.Paper.Section15Steps
