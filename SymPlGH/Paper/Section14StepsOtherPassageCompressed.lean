module

public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsClassChannelAt

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the other colour, formed with two exponents, is realisable (Section 14.6, Lemma 14.17 (f))

For two passages `f₁`, `f₂` of a colour wire `Λ` through a wire `X`, `inducedPass₂` is the passage through the
matrices `X ⊗ X^∨` in which the colour passes the row leg by `f₁` and the column leg by `f₂`:
`Z ↦ ∑_{x'} L₁_{x'x} Z L₂_{x'z}`. It is realisable when `f₁`, `f₂` are (`realisablePassage_induced₂`). With the
crossings of `C^{∘u}` and `C^{∘u'}` it is the array `κ^{(u,u')}` of the passage of the right colour on the matrices of
the left colour wire (`inducedPass₂_crossing`), and its compression to a displacement wire with a realisable
projection is the passage `P'_{ŷy}[𝕄]` formed with the exponents `u, u'` (`dispCompress_eq_compressionPass`), a
realisable passage (`compressionPass_realisable`). The same for the right side, with the adjoints of the crossings of
`C^{∘(-u)}`, `C^{∘(-u')}` and the array formed with `Cᵀ` (`compressionPass_realisable_right`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOtherPassageCompressed

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsOtherPassage
  SymPlGH.Paper.StepsBaseVector
open scoped Kronecker ComplexConjugate

section Generic

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]

/-- **The passage through the matrices formed with two passages**: the row leg by `L₁`, the column leg by `L₂`. -/
def inducedPass₂ (L₁ L₂ : A → A → Matrix X X ℂ) : Matrix ((X × X) × A) (A × (X × X)) ℂ :=
  fun p q => ∑ x', L₁ x' q.1 p.1.1 q.2.1 * L₂ x' p.2 q.2.2 p.1.2

theorem inducedPass₂_eq (f₁ f₂ : Matrix (X × A) (A × X) ℂ) :
    inducedPass₂ (passageBlock f₁) (passageBlock f₂) = ((((1 : Matrix X X ℂ) ⊗ₖ mateMat f₂) *
      (f₁ ⊗ₖ (1 : Matrix X X ℂ)).submatrix (Equiv.prodAssoc X A X).symm (Equiv.prodAssoc A X X).symm)).submatrix
        (Equiv.prodAssoc X X A) id := by
  ext ⟨⟨ξ, η⟩, z⟩ ⟨x, ⟨ξ', η'⟩⟩
  simp only [inducedPass₂, passageBlock, submatrix_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, mateMat, transpose_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ξ (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun x'' _ => ?_
  rw [Finset.sum_eq_single η' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [ite_true]
  ring

/-- **The passage through the matrices formed with two realisable passages is realisable**, for a colour wire
equal to its dual. -/
theorem realisablePassage_induced₂ {V : FramedWire D A} {W : FramedWire D X} {f₁ f₂ : Matrix (X × A) (A × X) ℂ}
    (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart)
    (h₁ : RealisablePassage V W f₁) (h₂ : RealisablePassage V W f₂) :
    RealisablePassage V W.matrices (inducedPass₂ (passageBlock f₁) (passageBlock f₂)) := by
  have g := realisablePassage_mate h₂
  unfold RealisablePassage at g
  change mateMat f₂ ∈ D.neutralCodeMapBank (Fin.append V.dualWord W.dualWord) (Fin.append W.dualWord V.dualWord)
    (orderedProductChart V.dualChart W.dualChart) (orderedProductChart W.dualChart V.dualChart) at g
  rw [selfWord, selfChart] at g
  have p1 := D.neutralCodeMapBank_parallel h₁ W.dual.unit
  have p2 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocInputRight p1)
  have q1 := D.neutralCodeMapBank_parallel W.unit g
  have s1 := D.neutralCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W.iso (orderedProductChart_isometry _ _ V.iso W.dual.iso)) p2 q1
  have s2 := bank_assocOutputLeft s1
  rw [inducedPass₂_eq]
  unfold RealisablePassage
  convert s2 using 2
  all_goals first | rfl | exact HEq.rfl

end Generic

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The blocks of the crossing of `C^{∘a}`** are the matrices `P'^{(a)}`. -/
theorem passageBlock_crossing (C : Matrix ι ι ℂ) (a : ℤ) (yh y : ι) :
    passageBlock (crossing C a) yh y = Pp C a a yh y := by
  ext ξ ξ'
  simp only [passageBlock, crossing, coef, Pp, sig, Matrix.of_apply, map_mul]
  simp only [Complex.conj_conj]
  ring

/-- `P'^{(-a)}_{ŷy} = P'^{(a)}_{yŷ}`, for entries of absolute value one. -/
theorem Pp_neg {C : Matrix ι ι ℂ} {a : ℤ} (hneg : ∀ x y, pw C (-a) x y = star (pw C a x y)) (yh y : ι) :
    Pp C (-a) (-a) yh y = Pp C a a y yh := by
  ext ξ ξ'
  simp only [Pp, sig, Matrix.of_apply, hneg, Complex.star_def, map_mul, Complex.conj_conj]
  ring

/-- **The array `κ^{(u,u')}` is the passage formed with the two passages** `L₁ = P'^{(u)}`, `L₂ = P'^{(u')}`. -/
theorem inducedPass₂_mulVec (C : Matrix ι ι ℂ) (u u' : ℤ) (yh y : ι) (Z : Matrix ι ι ℂ) :
    passageBlock (inducedPass₂ (Pp C u u) (Pp C u' u')) yh y *ᵥ StepsFiveWire.vec Z =
      StepsFiveWire.vec (kap C u u' yh y Z) := by
  funext m
  simp only [mulVec, dotProduct, passageBlock, inducedPass₂, StepsFiveWire.vec, kap, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-- **The passage of the other colour through a displacement wire**, formed with the exponents `u, u'`: the
compressions `P'_{ŷy}[𝕄]` as a passage. -/
def compressionPass (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ) : Matrix (Fin r × ι) (ι × Fin r) ℂ :=
  fun p q => compression M C u u' p.2 q.1 p.1 q.2

theorem passageBlock_compressionPass (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ) (yh y : ι) :
    passageBlock (compressionPass M C u u') yh y = compression M C u u' yh y := rfl

/-- **The compression of the array to `𝕄` is the passage formed with the exponents `u, u'`.** -/
theorem dispCompress_eq_compressionPass (M : DisplacementWire A) (C : Matrix ι ι ℂ) (u u' : ℤ) :
    StepsClassChannelAt.dispCompress (inducedPass₂ (Pp C u u) (Pp C u' u')) (dispBasis M) =
      compressionPass M C u u' := by
  ext ⟨g', yh⟩ ⟨y, g⟩
  change passageBlock (StepsClassChannelAt.dispCompress _ (dispBasis M)) yh y g' g = compression M C u u' yh y g' g
  rw [StepsClassChannelAt.passageBlock_dispCompress, Matrix.mul_assoc, Matrix.mul_apply]
  have hcol : ∀ (p : ι × ι), (passageBlock (inducedPass₂ (Pp C u u) (Pp C u' u')) yh y * dispBasis M) p g =
      kap C u u' yh y (basis M g) p.1 p.2 := fun p => by
    have := congrFun (inducedPass₂_mulVec C u u' yh y (basis M g)) p
    simpa [mulVec, dotProduct, Matrix.mul_apply, dispBasis, StepsFiveWire.vec] using this
  simp only [hcol]
  simp only [compression, tf, Matrix.of_apply, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    dispBasis, Fintype.sum_prod_type]
  exact Finset.sum_comm

end Matrices

section Datum

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding
local notation "C" => blockMatrix D

variable {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}

/-- **Lemma 14.17 (f): the passage of the right colour through a displacement wire of the left side, formed with
the exponents `u, u'`, is realisable.** -/
theorem compressionPass_realisable (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard) {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod)
    (hu' : u'.natAbs.Coprime phasePeriod) [Nonempty (Fin q)] (M : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D lc) (dispProj M)) :
    RealisablePassage (controlWire D rc) (dispFrame (controlWire D lc) M proj) (compressionPass M C u u') := by
  have h₁ := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion hadamard hu
  have h₂ := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion hadamard hu'
  have hi := realisablePassage_induced₂ (controlWire_dualWord D rc) (controlWire_dualChart D rc) h₁ h₂
  have hc := StepsClassChannelAt.realisablePassage_compress M proj hi
  have e1 : passageBlock (crossing C u) = Pp C u u := funext fun yh => funext fun y => passageBlock_crossing C u yh y
  have e2 : passageBlock (crossing C u') = Pp C u' u' :=
    funext fun yh => funext fun y => passageBlock_crossing C u' yh y
  rw [e1, e2, dispCompress_eq_compressionPass] at hc
  exact hc

/-- **Lemma 14.17 (f) for the right side**: the passage of the left colour through a displacement wire of the right
side, formed with the exponents `u, u'` of `Cᵀ`, is realisable. -/
theorem compressionPass_realisable_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : (blockMatrix D).IsHadamard) {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod)
    (hu' : u'.natAbs.Coprime phasePeriod) [Nonempty (Fin q)] (M : DisplacementWire A)
    (proj : RealisableOnMatrices (controlWire D rc) (dispProj M)) :
    RealisablePassage (controlWire D lc) (dispFrame (controlWire D rc) M proj) (compressionPass M Cᵀ u u') := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have hn : ∀ a : ℤ, a.natAbs.Coprime phasePeriod → (-a).natAbs.Coprime phasePeriod := fun a ha => by
    rwa [Int.natAbs_neg]
  have h₁ := D.neutralCodeMapBank_adjoint mirror edges left right
    (realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
      torsion phaseTorsion hadamard (hn u hu))
  have h₂ := D.neutralCodeMapBank_adjoint mirror edges left right
    (realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
      torsion phaseTorsion hadamard (hn u' hu'))
  have hi := realisablePassage_induced₂ (controlWire_dualWord D lc) (controlWire_dualChart D lc) h₁ h₂
  have hc := StepsClassChannelAt.realisablePassage_compress M proj hi
  have hneg : ∀ a : ℤ, ∀ x y, pw Cᵀ (-(-a)) x y = star (pw Cᵀ (-a) x y) := fun a x y => by
    rw [neg_neg]
    show pw C a y x = star (pw C (-a) y x)
    rw [StepsWeightRealisable.pw_neg D hadamard a y x, star_star]
  have e : ∀ a : ℤ, passageBlock (crossing C (-a))ᴴ = Pp Cᵀ a a := fun a => funext fun x' => funext fun y => by
    rw [StepsOtherPassageRealisable.passageBlock_crossing_adj, ← Pp_neg (hneg a), neg_neg]
  rw [e u, e u', dispCompress_eq_compressionPass] at hc
  exact hc

end Datum

end SymPlGH.Paper.StepsOtherPassageCompressed
