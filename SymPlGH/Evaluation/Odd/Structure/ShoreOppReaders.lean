module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraBlocks
public import SymPlGH.Evaluation.Odd.Structure.ShoreSide
public import SymPlGH.Evaluation.Odd.Structure.OuterBlockTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Fine.SHostCornerKeep
public import SymPlGH.Evaluation.Odd.Fine.CornerActNatural
public import SymPlGH.Evaluation.Odd.Fine.OpenedMiddlePass

/-!
# The readers of the right positions at the left shore are the outer class projections
(Theorem 15.11, Lemma 15.16)

In the first construction the projections are the opposite class indicators; for either construction `S_0`
preserves each class and flips the unit, so it flips each class indicator; the fine object exchanges literally with
this opposite slot, and in the first chart the multiplier is thus fixed by the host, using the unit on the fine factor
(Theorem 15.11, Lemma 15.16).

* `MaskedHadamardClassNumbering.chargedPassage_ref_block`: with `SForm.Q_outPoint` (the magic blocks at
  the anchor), the block of the charged passage at the reference point and the class `J` is the diagonal
  indicator of `J`;
* `outerChartL_mul_hostCol`: the chart `G_L` of any matrix on `η ⊗ k` (`classHost_chart` at the class
  indicators);
* `classFunction_passes`: a passage of `D` through `A` that vanishes across the outer classes and passes
  the unit of `A` passes every column constant on the classes;
* at the matrices of the left shore: the reader of `V` at the reference point and the class `J` is
  `U 1_J U^*` (`L1_refBlock`), its curry at the cup lies in the range of the chart, `G_L v_J` with
  `v_J ∝ η ⊗ 1_J` (`refReader_cup`); the four-cycle passes every class indicator (`fourCycleS_classCol`)
  and the S-host matrix passes `v_J` (`sHostMatrix_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.TwoSorted.MaskedHadamardClassNumbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S)

/-- The diagonal indicator of the outer column class `J`. -/
abbrev classDiag (J : Fin (Fintype.card I / S.card)) : Matrix I I ℂ :=
  Matrix.diagonal fun a => if (C.column a).1 = J then 1 else 0

/-- The indicator of the outer column class `J` as a column. -/
abbrev classCol (J : Fin (Fintype.card I / S.card)) : Matrix I Unit ℂ :=
  Matrix.of fun y _ => if (C.column y).1 = J then 1 else 0

/-- `η ⊗ 1_J` on `S × I`. -/
abbrev classHost (J : Fin (Fintype.card I / S.card)) : Matrix (S × I) Unit ℂ :=
  Matrix.of fun ly _ => if (C.column ly.2).1 = J then 1 else 0

/-- **The block of the charged passage at the reference point and the class `J` is the class
indicator of `J`** (Theorem 15.11, Lemma 15.16). -/
theorem chargedPassage_ref_block (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J : Fin (Fintype.card I / S.card)) :
    passageBlock C.chargedPassage C.referenceClass J = C.classDiag J := by
  rw [MaskedDoubleHadamardForm.passageBlock_chargedPassage_eq_Q F hadamard J C.referenceClass,
    SForm.Q_outPoint (MaskedDoubleHadamardForm.gaugedSForm_gauged F hadamard) J]
  ext a b
  simp only [SForm.outerProj, Matrix.submatrix_apply, Matrix.diagonal_apply, C.column.injective.eq_iff]

end SymPlGH.TwoSorted.MaskedHadamardClassNumbering

namespace SymPlGH.TwoSorted.MaskedDoubleHadamardForm

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Classical Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  {C : MaskedHadamardClassNumbering H S}

/-- **The block of the transported charged passage at the reference point and the class `J` is
`U 1_J U^*`** (Lemma 15.16: `M^R_(J₀ J) = U Q_(J₀ J) U^*`, with the magic blocks). -/
theorem transported_ref_block (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
    (J : Fin (Fintype.card I / S.card)) :
    passageBlock (carrierPowerPassage (transportCodePassage (normalizedSource H) C.chargedPassage) 1)
        C.referenceClass J =
      normalizedSource H * C.classDiag J * (normalizedSource H)ᴴ := by
  have : Nonempty I := ⟨C.anchor.val⟩
  obtain ⟨normal, gram⟩ := F.chargedSourceTransport_support hadamard
  rw [carrierPowerPassage_one_eq _ normal gram, transportCodePassage_block,
    C.chargedPassage_ref_block F hadamard J]

end SymPlGH.TwoSorted.MaskedDoubleHadamardForm

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- `((A ⊗ 1) η)(i, j) = A(i, j)` for the coordinate cup `η`. -/
theorem kron_one_mul_cup_apply {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (i j : I) :
    ((A ⊗ₖ (1 : Matrix I I ℂ)) * (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ)) (i, j) () = A i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · simp [kroneckerMap_apply, copy_mul_onesRowAdj]
    · intro c _ hc
      simp [kroneckerMap_apply, Ne.symm hc]
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [kroneckerMap_apply, copy_mul_onesRowAdj, Matrix.one_apply]
    by_cases hc : j = c
    · subst hc
      simp [hb]
    · simp [hc]
  · simp

section Classes

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S)

/-- **The chart of a matrix `K` on `η ⊗ k`**: `G(η ⊗ k) = q^(-1/2) h^(-1/2) K diag(k) K^*` for the chart
`G = outerChartL K J_C` with the fine incidence of `C`. -/
theorem outerChartL_mul_hostCol (K : Matrix I I ℂ) (k : Matrix I Unit ℂ) :
    outerChartL K (fineIncidence C) *
        (Matrix.of fun (ly : S × I) (_ : Unit) => onesCol S ly.1 () * k ly.2 ()) =
      Matrix.of fun ij _ => hadamardClassScale I * hadamardClassScale (Fin (Fintype.card I / S.card)) *
        ∑ y, k y () * (K ij.1 y * star (K ij.2 y)) := by
  ext ⟨i, j⟩ ⟨⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (C.row i).2]
  · simp only [outerChartL, of_apply, fineIncidence, submatrix_apply, hadamardClassIncidence,
      Equiv.refl_apply, ite_true, onesCol, one_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  · intro l _ hl
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [outerChartL, fineIncidence, hadamardClassIncidence, Ne.symm hl]
  · simp

/-- **The chart on `η ⊗ 1_J`**: `G_L(η ⊗ 1_J) = q^(-1/2) h_R^(-1/2) H 1_J H^*`. -/
theorem classHost_chart (J : Fin (Fintype.card I / S.card)) :
    outerChartL H (fineIncidence C) * C.classHost J =
      Matrix.of fun ij _ => hadamardClassScale I * hadamardClassScale (Fin (Fintype.card I / S.card)) *
        ∑ y, (if (C.column y).1 = J then 1 else 0) * (H ij.1 y * star (H ij.2 y)) := by
  have hw : C.classHost J =
      Matrix.of fun (ly : S × I) (_ : Unit) => onesCol S ly.1 () * C.classCol J ly.2 () := by
    ext ly u
    simp [onesCol]
  rw [hw, outerChartL_mul_hostCol]
  rfl

/-- **The transported class block at the cup**: `((U 1_J U^*)^* ⊗ 1) η = q^(-1) H 1_J H^*`. -/
theorem transported_cup (J : Fin (Fintype.card I / S.card)) :
    ((MaskedDoubleHadamardForm.normalizedSource H * C.classDiag J *
        (MaskedDoubleHadamardForm.normalizedSource H)ᴴ)ᴴ ⊗ₖ (1 : Matrix I I ℂ)) *
        (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ) =
      Matrix.of fun ij _ => hadamardClassScale I * hadamardClassScale I *
        ∑ y, (if (C.column y).1 = J then 1 else 0) * (H ij.1 y * star (H ij.2 y)) := by
  ext ⟨i, j⟩ ⟨⟩
  rw [kron_one_mul_cup_apply, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
    star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, conjTranspose_apply]
  simp only [MaskedDoubleHadamardForm.normalizedSource, Matrix.smul_apply, smul_eq_mul, star_mul',
    hadamardClassScale_adjoint, apply_ite star, star_one, star_zero, star_star]
  ring

end Classes

section Passing

/-- The entry of `(1 ⊗ v)` times the adjoint right unitor matrix at `((d', l), d)` is `v l` if `d'
    = d` and zero otherwise. -/
theorem one_kron_rightUnitor_apply {X Z : Type} [Fintype X] [DecidableEq X] (v : Matrix Z Unit ℂ)
    (d' : X) (l : Z) (d : X) :
    (((1 : Matrix X X ℂ) ⊗ₖ v) * (Carrier.rightUnitorMat X)ᴴ) (d', l) d = if d' = d then v l () else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single d]
  · simp [kroneckerMap_apply, Carrier.rightUnitorMat, Matrix.one_apply]
  · intro b _ hb
    simp [Carrier.rightUnitorMat, hb]
  · simp

/-- The entry of `(v ⊗ 1)` times the adjoint left unitor matrix at `((a, e), d)` is `v a` if `e =
    d` and zero otherwise. -/
theorem kron_one_leftUnitor_apply {X Z : Type} [Fintype X] [DecidableEq X] (v : Matrix Z Unit ℂ)
    (a : Z) (e d : X) :
    ((v ⊗ₖ (1 : Matrix X X ℂ)) * (Carrier.leftUnitorMat X)ᴴ) (a, e) d = if e = d then v a () else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_unique, Finset.sum_eq_single d]
  · simp [kroneckerMap_apply, Carrier.leftUnitorMat, Matrix.one_apply]
  · intro b _ hb
    simp [Carrier.leftUnitorMat, hb]
  · simp

/-- **The S-host matrix passes `u ⊗ k`** when `R_L` passes `u` and `S` passes `k` (Lemma 15.16: the unit flips of `c^S`
come from those of `R_L` and `S`). -/
theorem sHostMatrix_passes {q : ℕ} {S : Finset (Fin q)} (r : Matrix (S × S) (S × S) ℂ)
    (s4 : Matrix (Fin q × S) (S × Fin q) ℂ) (u : Matrix S Unit ℂ) (k : Matrix (Fin q) Unit ℂ)
    (hr : r * (((1 : Matrix S S ℂ) ⊗ₖ u) * (Carrier.rightUnitorMat S)ᴴ) =
      (u ⊗ₖ (1 : Matrix S S ℂ)) * (Carrier.leftUnitorMat S)ᴴ)
    (hs : s4 * (((1 : Matrix S S ℂ) ⊗ₖ k) * (Carrier.rightUnitorMat S)ᴴ) =
      (k ⊗ₖ (1 : Matrix S S ℂ)) * (Carrier.leftUnitorMat S)ᴴ) :
    sHostMatrix r s4 * (((1 : Matrix S S ℂ) ⊗ₖ
        (Matrix.of fun (ly : S × Fin q) (_ : Unit) => u ly.1 () * k ly.2 ())) *
        (Carrier.rightUnitorMat S)ᴴ) =
      ((Matrix.of fun (ly : S × Fin q) (_ : Unit) => u ly.1 () * k ly.2 ()) ⊗ₖ (1 : Matrix S S ℂ)) *
        (Carrier.leftUnitorMat S)ᴴ := by
  have hr' : ∀ a e d, ∑ l, r (a, e) (d, l) * u l () = if e = d then u a () else 0 := by
    intro a e d
    have h := congrFun (congrFun hr (a, e)) d
    rw [Matrix.mul_apply, Fintype.sum_prod_type, kron_one_leftUnitor_apply] at h
    simp only [one_kron_rightUnitor_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  have hs' : ∀ y f e, ∑ z, s4 (y, f) (e, z) * k z () = if f = e then k y () else 0 := by
    intro y f e
    have h := congrFun (congrFun hs (y, f)) e
    rw [Matrix.mul_apply, Fintype.sum_prod_type, kron_one_leftUnitor_apply] at h
    simp only [one_kron_rightUnitor_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨⟨a, y⟩, f⟩ d
  rw [kron_one_leftUnitor_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [one_kron_rightUnitor_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [sHostMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ l, ∑ z, (∑ e, r (a, e) (d, l) * s4 (y, f) (e, z)) * (u l () * k z ())
      = ∑ e, (∑ l, r (a, e) (d, l) * u l ()) * (∑ z, s4 (y, f) (e, z) * k z ()) := by
        calc ∑ l, ∑ z, (∑ e, r (a, e) (d, l) * s4 (y, f) (e, z)) * (u l () * k z ())
            = ∑ l, ∑ z, ∑ e, (r (a, e) (d, l) * u l ()) * (s4 (y, f) (e, z) * k z ()) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun z _ => by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e _ => by ring
          _ = ∑ l, ∑ e, ∑ z, (r (a, e) (d, l) * u l ()) * (s4 (y, f) (e, z) * k z ()) :=
              Finset.sum_congr rfl fun l _ => Finset.sum_comm
          _ = ∑ e, ∑ l, ∑ z, (r (a, e) (d, l) * u l ()) * (s4 (y, f) (e, z) * k z ()) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun e _ => by rw [Finset.sum_mul_sum]
    _ = if f = d then u a () * k y () else 0 := by
        simp only [hr', hs', ite_mul, zero_mul, mul_ite, mul_zero]
        rw [Finset.sum_eq_single d]
        · by_cases h : f = d <;> simp [h]
        · intro b _ hb
          simp [hb]
        · simp

/-- **A passage that preserves the classes and passes the unit passes every class function** (Lemma 15.16): if
`s4((y', f), (e, y))`
vanishes for `y'`, `y` in different classes of `cls` and `s4` passes the unit of `A`, then `s4` passes every
column `k` constant on the classes. -/
theorem classFunction_passes {q : ℕ} {S : Finset (Fin q)} {κ : Type} (cls : Fin q → κ)
    (s4 : Matrix (Fin q × S) (S × Fin q) ℂ)
    (hoff : ∀ y' f e y, cls y' ≠ cls y → s4 (y', f) (e, y) = 0)
    (hunit : s4 * (((1 : Matrix S S ℂ) ⊗ₖ onesCol (Fin q)) * (Carrier.rightUnitorMat S)ᴴ) =
      (onesCol (Fin q) ⊗ₖ (1 : Matrix S S ℂ)) * (Carrier.leftUnitorMat S)ᴴ)
    (k : Matrix (Fin q) Unit ℂ) (hk : ∀ y y', cls y = cls y' → k y () = k y' ()) :
    s4 * (((1 : Matrix S S ℂ) ⊗ₖ k) * (Carrier.rightUnitorMat S)ᴴ) =
      (k ⊗ₖ (1 : Matrix S S ℂ)) * (Carrier.leftUnitorMat S)ᴴ := by
  have hu : ∀ y f e, ∑ z, s4 (y, f) (e, z) * onesCol (Fin q) z () =
      if f = e then onesCol (Fin q) y () else 0 := by
    intro y f e
    have h := congrFun (congrFun hunit (y, f)) e
    rw [Matrix.mul_apply, Fintype.sum_prod_type, kron_one_leftUnitor_apply] at h
    simp only [one_kron_rightUnitor_apply, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  ext ⟨y, f⟩ e
  rw [kron_one_leftUnitor_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [one_kron_rightUnitor_apply, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz : ∀ z, s4 (y, f) (e, z) * k z () = s4 (y, f) (e, z) * onesCol (Fin q) z () * k y () := by
    intro z
    by_cases h : cls y = cls z
    · rw [hk z y h.symm]
      simp [onesCol]
    · rw [hoff y f e z h]
      simp
  simp only [hz, ← Finset.sum_mul, hu]
  split_ifs <;> simp [onesCol]

end Passing

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

include M in
/-- **The reader of `V` at the reference point and the class `J` is `U 1_J U^*`** (Theorem 15.11 and
Lemma 15.16: `M^R_(J₀ J) = U Q_(J₀ J) U^*`). -/
theorem L1_refBlock (J : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    passageBlock (M.L1.pass true) charts.right.referenceClass J =
      MaskedDoubleHadamardForm.normalizedSource (core D.presentation) * charts.right.classDiag J *
        (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᴴ := by
  rw [M.L1_true]
  exact charts.rightForm.transported_ref_block M.hadamard J

include M in
/-- **The curry of the reader at the cup lies in the range of the chart** (Lemma 15.16):
`(B_(J₀ J)^* ⊗ 1) η = G_L v_J` with `v_J = q^(-1/2) h_R^(1/2) (η ⊗ 1_J)`. -/
theorem refReader_cup (J : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    ((passageBlock (M.L1.pass true) charts.right.referenceClass J)ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
        (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ) =
      outerChartL (core D.presentation) (fineIncidence charts.right) *
        ((hadamardClassScale (Fin q) *
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹) •
          charts.right.classHost J) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  have hs := hadamardClassScale_ne_zero' (Fin (Fintype.card (Fin q) / pair.rightSupport.card))
  rw [M.L1_refBlock J, transported_cup, Matrix.mul_smul, classHost_chart]
  ext ⟨i, j⟩ ⟨⟩
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- **The four-cycle passes every outer class indicator of `A_R` literally** (Lemma 15.16). -/
theorem fourCycleS_classCol (J : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    fourCycleS charts.right charts.rightForm M.hadamard *
        (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ charts.right.classCol J) *
          (Carrier.rightUnitorMat pair.rightSupport)ᴴ) =
      (charts.right.classCol J ⊗ₖ (1 : Matrix pair.rightSupport pair.rightSupport ℂ)) *
        (Carrier.leftUnitorMat pair.rightSupport)ᴴ :=
  classFunction_passes (fun y => (charts.right.column y).1) _
    (fourCycleS_offClass charts.right charts.rightForm M.hadamard)
    (fourCycleS_unitThrough charts.right charts.rightForm M.hadamard) _ fun y y' h => by
      show (if (charts.right.column y).1 = J then (1 : ℂ) else 0) =
        if (charts.right.column y').1 = J then 1 else 0
      rw [show (charts.right.column y).1 = (charts.right.column y').1 from h]

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
