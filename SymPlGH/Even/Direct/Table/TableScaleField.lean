module

public import SymPlGH.Even.Direct.FoldedExtractionOfTransport

/-!
# The scales of the replay table of even inputs are values of the datum field

Lemma 14.37 (the group `S_D ⊂ 𝔽^×` of the fixed constants), with Lemma 14.13
(Section 14) and Lemma 14.13. The scales of the folded extraction of the replay table
are units of the table field chosen by proportionality: the strand scale `σ_M` of a bank current relates its flagged
vacuum to the row sums of its coordinates, the transport scale through a word is `σ_M σ_N⁻¹`, and the adjoint product
scale relates `R₁₂^* ω₁₂` to `ω₁ ⊗ ω₂`. Each of them is the image of a nonzero element of the datum field
(`EvenTableLetters.strandScale_field`, `EvenTableLetters.transportScaleOf_field`,
`EvenTableInputs.catalogue_productAdjointScale_field`, `EvenTableInputs.foldProductAdjointScale_field`): read in `ℂ`,
the proportionality constant is a product of the vacuum scale `u` of the native vacuum of a current, its conjugate, the
scale of the current product and the square `α²` of the length of the root atom chart, which is the size of the root
atom; a nonzero vacuum entry makes the constant unique. Each scale takes finitely many values
(`EvenTableLetters.transportScaleOf_finite`, `EvenTableInputs.foldProductAdjointScale_finite`), one for each pair of
bank currents and the unit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I]
  {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  (C : NativeUniformCodeModel R side colour embed)

/-- The square of the length of an atom chart is the size of the atom. -/
theorem codeAtomLength_mul_self (a₀ : Fin C.split.blockCount) :
    C.codeAtomLength a₀ * C.codeAtomLength a₀ = (C.split.size a₀ : ℂ) := by
  unfold codeAtomLength
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The length of an atom chart is real. -/
theorem star_codeAtomLength (a₀ : Fin C.split.blockCount) : star (C.codeAtomLength a₀) = C.codeAtomLength a₀ := by
  unfold codeAtomLength
  exact Complex.conj_ofReal _

end SymPlGH.TwoSorted.NativeUniformCodeModel

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted

/-- A constant read in `ℂ`: if `x = σ y`, `y` reads nonzero and `x` reads `c` times `y`, then `σ` reads `c`. -/
theorem complexEmbedding_eq_of_mul {K : PlanarCounting.Statement.ExactFieldPresentation} {σ x y : K.K} {c : ℂ}
    (h : x = σ * y) (hy : K.complexEmbedding y ≠ 0) (hx : K.complexEmbedding x = c * K.complexEmbedding y) :
    K.complexEmbedding σ = c := by
  rw [h, map_mul] at hx
  exact mul_right_cancel₀ hy hx

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- A bank letter found by `bankAt` is the letter of the current found. -/
theorem bankN_of_bankAt {M : ℕ} {p : Σ s, TableBank DL DR s} (h : E.bankAt M = some p) : E.bankN p.1 p.2 = M := by
  unfold bankAt at h
  split_ifs at h with hM
  · cases h
    exact hM.choose_spec

/-! ### The strand scales -/

/-- **The strand scale of a current of `Bank_L` is a value of the datum field** (Lemma 14.37): it reads
`conj (u_M) α²` in `ℂ`, `u_M` the scale of the native vacuum of `M` and `α²` the size of the root atom. -/
theorem strandScale_bankN_false (M : TableBank DL DR false) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (E.strandScale false (E.bankN false M) : E.K.K) = E.ι z := by
  set u : D.presentation.field.K :=
    (((vacNativeL (DR := DR) M).2 : D.presentation.field.Kˣ) : D.presentation.field.K)
  set α := L.codeAtomLength DL.root with hα_def
  have hα : α ≠ 0 := L.atomChartLength_live DL.root
  have hscale : vacScaleL (DR := DR) M = D.presentation.field.complexEmbedding u * α := rfl
  have hz : D.presentation.field.complexEmbedding (DL.control.conjugate u * (L.split.size DL.root : _)) =
      star (vacScaleL (DR := DR) M) * α := by
    rw [map_mul, DL.control.compatible, map_natCast, hscale, star_mul', hα_def, L.star_codeAtomLength, mul_assoc,
      L.codeAtomLength_mul_self]
  refine ⟨DL.control.conjugate u * (L.split.size DL.root : _), fun h => ?_, ?_⟩
  · have e := congrArg D.presentation.field.complexEmbedding h
    rw [hz, map_zero] at e
    exact mul_ne_zero (star_ne_zero.mpr (vacScaleL_ne_zero M)) hα e
  apply E.K.complexEmbedding_injective
  rw [E.ι_emb, hz]
  obtain ⟨n₀, hn₀⟩ := E.vacStateL_exists_ne M
  have law := E.strandVac_row false _ ⟨M, rfl⟩ n₀.val n₀.isLt
  rw [E.strandVac_bankN] at law
  have hrow : E.K.complexEmbedding (E.strandRow false (E.bankN false M) n₀.val) =
      α⁻¹ * star (E.bankBL M (E.coordEquiv (bankKey DL DR false M) n₀) DL.root) := by
    unfold strandRow
    simp only [E.strandCoord_fin false M n₀.val (Classical.arbitrary (Fin q))]
    exact E.bankCoordL_rowRead M n₀ _
  have hvac := E.vacStateL_read M n₀
  have hB : star (E.bankBL M (E.coordEquiv (bankKey DL DR false M) n₀) DL.root) ≠ 0 := by
    intro h0
    apply hn₀
    apply E.K.complexEmbedding_injective
    rw [hvac, star_mul', h0, mul_zero, map_zero]
  refine complexEmbedding_eq_of_mul law ?_ ?_
  · rw [hrow]
    exact mul_ne_zero (inv_ne_zero hα) hB
  · change E.K.complexEmbedding (E.vacStateL M [n₀.val]) = _
    rw [hvac, hrow, star_mul', mul_assoc, ← mul_assoc α, mul_inv_cancel₀ hα, one_mul]

/-- **The strand scale of a current of `Bank_R` is a value of the datum field** (Lemma 14.37). -/
theorem strandScale_bankN_true (M : TableBank DL DR true) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (E.strandScale true (E.bankN true M) : E.K.K) = E.ι z := by
  set u : D.presentation.field.K :=
    (((vacNativeR (DL := DL) M).2 : D.presentation.field.Kˣ) : D.presentation.field.K)
  set α := T.codeAtomLength DR.root with hα_def
  have hα : α ≠ 0 := T.atomChartLength_live DR.root
  have hscale : vacScaleR (DL := DL) M = D.presentation.field.complexEmbedding u * α := rfl
  have hz : D.presentation.field.complexEmbedding (DR.control.conjugate u * (T.split.size DR.root : _)) =
      star (vacScaleR (DL := DL) M) * α := by
    rw [map_mul, DR.control.compatible, map_natCast, hscale, star_mul', hα_def, T.star_codeAtomLength, mul_assoc,
      T.codeAtomLength_mul_self]
  refine ⟨DR.control.conjugate u * (T.split.size DR.root : _), fun h => ?_, ?_⟩
  · have e := congrArg D.presentation.field.complexEmbedding h
    rw [hz, map_zero] at e
    exact mul_ne_zero (star_ne_zero.mpr (vacScaleR_ne_zero M)) hα e
  apply E.K.complexEmbedding_injective
  rw [E.ι_emb, hz]
  obtain ⟨n₀, hn₀⟩ := E.vacStateR_exists_ne M
  have law := E.strandVac_row true _ ⟨M, rfl⟩ n₀.val n₀.isLt
  rw [E.strandVac_bankN] at law
  have hrow : E.K.complexEmbedding (E.strandRow true (E.bankN true M) n₀.val) =
      α⁻¹ * star (E.bankBR M (E.coordEquiv (bankKey DL DR true M) n₀) DR.root) := by
    unfold strandRow
    simp only [E.strandCoord_fin true M n₀.val (Classical.arbitrary (Fin q))]
    exact E.bankCoordR_rowRead M n₀ _
  have hvac := E.vacStateR_read M n₀
  have hB : star (E.bankBR M (E.coordEquiv (bankKey DL DR true M) n₀) DR.root) ≠ 0 := by
    intro h0
    apply hn₀
    apply E.K.complexEmbedding_injective
    rw [hvac, star_mul', h0, mul_zero, map_zero]
  refine complexEmbedding_eq_of_mul law ?_ ?_
  · rw [hrow]
    exact mul_ne_zero (inv_ne_zero hα) hB
  · change E.K.complexEmbedding (E.vacStateR M [n₀.val]) = _
    rw [hvac, hrow, star_mul', mul_assoc, ← mul_assoc α, mul_inv_cancel₀ hα, one_mul]

/-- **Every strand scale is a value of the datum field** (Lemma 14.37): on a bank letter by the vacuum of its
current, and one off the banks. -/
theorem strandScale_field (s : Bool) (x : ℕ) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (E.strandScale s x : E.K.K) = E.ι z := by
  by_cases h : ∃ M, bankLetter (period := period) (phasePeriod := phasePeriod) DL DR s M = x
  · obtain ⟨M, rfl⟩ := h
    cases s
    · exact E.strandScale_bankN_false M
    · exact E.strandScale_bankN_true M
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [strandScale, h, dite_false, Units.val_one, map_one]

/-! ### The transport scales -/

/-- **Every transport scale is a value of the datum field** (Lemmas 14.13 and 14.37): `σ_M σ_N⁻¹` on a bank
current, one off the banks. -/
theorem transportScaleOf_field (X : Word) (M : ℕ) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (E.transportScaleOf X M : E.K.K) = E.ι z := by
  rcases hb : E.bankAt M with _ | ⟨s, A⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [transportScaleOf, hb, Units.val_one, map_one]
  · obtain ⟨z₁, h₁, e₁⟩ := E.strandScale_field s M
    obtain ⟨z₂, h₂, e₂⟩ := E.strandScale_field s (trW E.letterTr X M)
    refine ⟨z₁ * z₂⁻¹, mul_ne_zero h₁ (inv_ne_zero h₂), ?_⟩
    simp only [transportScaleOf, hb]
    rw [Units.val_mul, Units.val_inv_eq_inv_val, e₁, e₂, map_mul, map_inv₀]

/-- **The transport scales take finitely many values** (Section 14): `σ_M σ_N⁻¹` for two currents of one bank, and
one. -/
theorem transportScaleOf_finite :
    (Set.range fun p : Word × ℕ => (E.transportScaleOf p.1 p.2 : E.K.K)).Finite := by
  let g : (Σ s, TableBank DL DR s × TableBank DL DR s) → E.K.K := fun p =>
    ((E.strandScale p.1 (E.bankN p.1 p.2.1) * (E.strandScale p.1 (E.bankN p.1 p.2.2))⁻¹ : E.K.Kˣ) : E.K.K)
  refine ((Set.finite_range g).union (Set.finite_singleton 1)).subset ?_
  rintro _ ⟨⟨X, M⟩, rfl⟩
  rcases hb : E.bankAt M with _ | ⟨s, A⟩
  · right
    simp only [transportScaleOf, hb, Units.val_one, Set.mem_singleton_iff]
  · have hM : E.bankN s A = M := E.bankN_of_bankAt hb
    obtain ⟨B, hB⟩ := E.trW_strandBank s X M ⟨A, hM⟩
    left
    refine ⟨⟨s, A, B⟩, ?_⟩
    simp only [g, transportScaleOf, hb]
    rw [hM]
    exact congrArg (fun N => ((E.strandScale s M * (E.strandScale s N)⁻¹ : E.K.Kˣ) : E.K.K)) hB

end EvenTableLetters

/-! ### The adjoint product scales -/

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} (I : EvenTableInputs E St Cat)

/-- **The adjoint product scale of two currents of `Bank_L` is a value of the datum field** (Lemmas 14.13 and 14.37):
it reads `κ conj (u₁₂) α² / conj (u₁ u₂)` in `ℂ`, `κ` the scale of the current product, `u` the scales of
the native vacua and `α²` the size of the root atom. -/
theorem catalogue_productAdjointScale_false (A B : TableBank DL DR false) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (I.catalogue.productAdjointScale false A B : E.K.K) = E.ι z := by
  obtain ⟨a₀, ha₀⟩ := E.vacStateL_exists_ne A
  obtain ⟨b₀, hb₀⟩ := E.vacStateL_exists_ne B
  have law : (∑ n : Fin (E.dim (E.bankN false (E.bankProductL A B).output)),
      E.productAdjStateL A B [n.val, b₀.val, a₀.val] * E.vacStateL (E.bankProductL A B).output [n.val]) =
      (I.catalogue.productAdjointScale false A B : E.K.K) * (E.vacStateL A [a₀.val] * E.vacStateL B [b₀.val]) :=
    (I.catalogue.productAdjointVacuum false A B a₀.val b₀.val a₀.isLt b₀.isLt).trans (mul_assoc _ _ _)
  have hy : E.K.complexEmbedding (E.vacStateL A [a₀.val] * E.vacStateL B [b₀.val]) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr ha₀) ((map_ne_zero _).mpr hb₀)
  have hτ := complexEmbedding_eq_of_mul law hy (E.productAdjointVacuumL_emb A B a₀.val b₀.val a₀.isLt b₀.isLt)
  set κ : D.presentation.field.K := ((E.bankProductL A B).scale : D.presentation.field.K)
  set u : TableBank DL DR false → D.presentation.field.K := fun M =>
    (((EvenTableLetters.vacNativeL (DR := DR) M).2 : D.presentation.field.Kˣ) : D.presentation.field.K)
  set α := L.codeAtomLength DL.root with hα_def
  have hα : α ≠ 0 := L.atomChartLength_live DL.root
  have hαs : star α = α := L.star_codeAtomLength DL.root
  have hαα : α * α = (L.split.size DL.root : ℂ) := L.codeAtomLength_mul_self DL.root
  have hu : ∀ M, star (D.presentation.field.complexEmbedding (u M)) ≠ 0 := fun M =>
    star_ne_zero.mpr ((map_ne_zero _).mpr (Units.ne_zero _))
  have hvac : ∀ M, EvenTableLetters.vacScaleL (DR := DR) M = D.presentation.field.complexEmbedding (u M) * α :=
    fun _ => rfl
  have hadj : E.productAdjScaleL A B =
      D.presentation.field.complexEmbedding (DL.control.conjugate κ) * α * α * star α := rfl
  set z := κ * DL.control.conjugate (u (E.bankProductL A B).output) * (L.split.size DL.root : _) *
    (DL.control.conjugate (u A) * DL.control.conjugate (u B))⁻¹
  have hz : D.presentation.field.complexEmbedding z =
      star (E.productAdjScaleL A B * EvenTableLetters.vacScaleL (DR := DR) (E.bankProductL A B).output) /
        star (EvenTableLetters.vacScaleL (DR := DR) A * EvenTableLetters.vacScaleL (DR := DR) B) := by
    rw [hadj, hvac, hvac, hvac]
    simp only [z, map_mul, map_inv₀, map_natCast, DL.control.compatible, star_mul', star_star, hαs]
    rw [← hαα]
    field_simp
  refine ⟨z, fun h => ?_, ?_⟩
  · have e := congrArg D.presentation.field.complexEmbedding h
    rw [hz, map_zero] at e
    exact div_ne_zero (star_ne_zero.mpr (mul_ne_zero (E.productAdjScaleL_ne_zero A B)
      (EvenTableLetters.vacScaleL_ne_zero _))) (star_ne_zero.mpr (mul_ne_zero (EvenTableLetters.vacScaleL_ne_zero A)
        (EvenTableLetters.vacScaleL_ne_zero B))) e
  apply E.K.complexEmbedding_injective
  rw [E.ι_emb, hz, hτ]

/-- **The adjoint product scale of two currents of `Bank_R` is a value of the datum field** (Lemmas 14.13 and 14.37). -/
theorem catalogue_productAdjointScale_true (A B : TableBank DL DR true) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (I.catalogue.productAdjointScale true A B : E.K.K) = E.ι z := by
  obtain ⟨a₀, ha₀⟩ := E.vacStateR_exists_ne A
  obtain ⟨b₀, hb₀⟩ := E.vacStateR_exists_ne B
  have law : (∑ n : Fin (E.dim (E.bankN true (E.bankProductR A B).output)),
      E.productAdjStateR A B [n.val, b₀.val, a₀.val] * E.vacStateR (E.bankProductR A B).output [n.val]) =
      (I.catalogue.productAdjointScale true A B : E.K.K) * (E.vacStateR A [a₀.val] * E.vacStateR B [b₀.val]) :=
    (I.catalogue.productAdjointVacuum true A B a₀.val b₀.val a₀.isLt b₀.isLt).trans (mul_assoc _ _ _)
  have hy : E.K.complexEmbedding (E.vacStateR A [a₀.val] * E.vacStateR B [b₀.val]) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr ha₀) ((map_ne_zero _).mpr hb₀)
  have hτ := complexEmbedding_eq_of_mul law hy (E.productAdjointVacuumR_emb A B a₀.val b₀.val a₀.isLt b₀.isLt)
  set κ : D.presentation.field.K := ((E.bankProductR A B).scale : D.presentation.field.K)
  set u : TableBank DL DR true → D.presentation.field.K := fun M =>
    (((EvenTableLetters.vacNativeR (DL := DL) M).2 : D.presentation.field.Kˣ) : D.presentation.field.K)
  set α := T.codeAtomLength DR.root with hα_def
  have hα : α ≠ 0 := T.atomChartLength_live DR.root
  have hαs : star α = α := T.star_codeAtomLength DR.root
  have hαα : α * α = (T.split.size DR.root : ℂ) := T.codeAtomLength_mul_self DR.root
  have hu : ∀ M, star (D.presentation.field.complexEmbedding (u M)) ≠ 0 := fun M =>
    star_ne_zero.mpr ((map_ne_zero _).mpr (Units.ne_zero _))
  have hvac : ∀ M, EvenTableLetters.vacScaleR (DL := DL) M = D.presentation.field.complexEmbedding (u M) * α :=
    fun _ => rfl
  have hadj : E.productAdjScaleR A B =
      D.presentation.field.complexEmbedding (DR.control.conjugate κ) * α * α * star α := rfl
  set z := κ * DR.control.conjugate (u (E.bankProductR A B).output) * (T.split.size DR.root : _) *
    (DR.control.conjugate (u A) * DR.control.conjugate (u B))⁻¹
  have hz : D.presentation.field.complexEmbedding z =
      star (E.productAdjScaleR A B * EvenTableLetters.vacScaleR (DL := DL) (E.bankProductR A B).output) /
        star (EvenTableLetters.vacScaleR (DL := DL) A * EvenTableLetters.vacScaleR (DL := DL) B) := by
    rw [hadj, hvac, hvac, hvac]
    simp only [z, map_mul, map_inv₀, map_natCast, DR.control.compatible, star_mul', star_star, hαs]
    rw [← hαα]
    field_simp
  refine ⟨z, fun h => ?_, ?_⟩
  · have e := congrArg D.presentation.field.complexEmbedding h
    rw [hz, map_zero] at e
    exact div_ne_zero (star_ne_zero.mpr (mul_ne_zero (E.productAdjScaleR_ne_zero A B)
      (EvenTableLetters.vacScaleR_ne_zero _))) (star_ne_zero.mpr (mul_ne_zero (EvenTableLetters.vacScaleR_ne_zero A)
        (EvenTableLetters.vacScaleR_ne_zero B))) e
  apply E.K.complexEmbedding_injective
  rw [E.ι_emb, hz, hτ]

/-- **Every adjoint product scale of the catalogue is a value of the datum field** (Lemmas 14.13 and 14.37). -/
theorem catalogue_productAdjointScale_field (s : Bool) (A B : TableBank DL DR s) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (I.catalogue.productAdjointScale s A B : E.K.K) = E.ι z := by
  cases s
  · exact I.catalogue_productAdjointScale_false A B
  · exact I.catalogue_productAdjointScale_true A B

/-- **Every adjoint product scale of the folded extraction is a value of the datum field** (Lemmas 14.13 and 14.37):
that of the catalogue on two currents of one bank, one otherwise. -/
theorem foldProductAdjointScale_field (M₁ M₂ : ℕ) :
    ∃ z : D.presentation.field.K, z ≠ 0 ∧ (I.foldProductAdjointScale M₁ M₂ : E.K.K) = E.ι z := by
  rcases hb : E.bankPairAt M₁ M₂ with _ | ⟨s, A, B⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [foldProductAdjointScale, hb, Units.val_one, map_one]
  · simp only [foldProductAdjointScale, hb]
    exact I.catalogue_productAdjointScale_field s A B

/-- **The adjoint product scales take finitely many values** (Section 14): those of the catalogue on two currents of
one bank, and one. -/
theorem foldProductAdjointScale_finite :
    (Set.range fun p : ℕ × ℕ => (I.foldProductAdjointScale p.1 p.2 : E.K.K)).Finite := by
  let g : (Σ s, TableBank DL DR s × TableBank DL DR s) → E.K.K := fun p =>
    (I.catalogue.productAdjointScale p.1 p.2.1 p.2.2 : E.K.K)
  refine ((Set.finite_range g).union (Set.finite_singleton 1)).subset ?_
  rintro _ ⟨⟨M₁, M₂⟩, rfl⟩
  rcases hb : E.bankPairAt M₁ M₂ with _ | ⟨s, A, B⟩
  · right
    simp only [foldProductAdjointScale, hb, Units.val_one, Set.mem_singleton_iff]
  · left
    exact ⟨⟨s, A, B⟩, by simp only [g, foldProductAdjointScale, hb]⟩

end EvenTableInputs

end SymPlGH.Record.Direct
