module

public import SymPlGH.Paper.Section14WireSystemTrees

/-!
# Boxes of a wire system with base vectors (Section 14.4, laws (B3), (B5) and the operations on boxes)

* `isBox_smul_of_realisable`: the multiples of a realisable vector are boxes.
* `emittedL_isBox` (**(B5)**, the left side): for a map `J` of the system from `𝕅' 𝕅` to a string `𝕐`, with the base
  vector of `𝕅'` realisable, the emitted vector `(J(β_{𝕅'} ⊗ ·) ⊗ 1_{𝕅^∨})(cup of 𝕅)` and its multiples are boxes:
  it is `J ⊗ 1` applied to the base vector of `𝕅'` beside the cup of `𝕅`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsSystemBV

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.LabelWiresFiveWires
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}

local notation "emb" => D.presentation.field.complexEmbedding

variable {S : WireSystem (blockMatrix D)}

/-- A realisable vector is a column realisable up to a scalar. -/
theorem scaled_of_realisableVector {X : Type} [Fintype X] [DecidableEq X] {F : ChargedWire D X} {v : X → ℂ}
    (h : RealisableVector F v) : (Matrix.of fun μ (_ : Unit) => v μ) ∈ ScaledBank D.residuePalette
      (Fin.elim0 : Fin 0 → Bool) F.word Fin.elim0 F.cur emptyPacketChart F.chart := by
  obtain ⟨e, he, hv⟩ := h
  refine ⟨e, he, ?_⟩
  convert hv using 1
  ext μ u
  simp

/-- A column realisable up to a scalar is a realisable vector. -/
theorem realisableVector_of_scaled {X : Type} [Fintype X] [DecidableEq X] {F : ChargedWire D X} {v : X → ℂ}
    (h : (Matrix.of fun μ (_ : Unit) => v μ) ∈ ScaledBank D.residuePalette
      (Fin.elim0 : Fin 0 → Bool) F.word Fin.elim0 F.cur emptyPacketChart F.chart) : RealisableVector F v := by
  obtain ⟨e, he, hv⟩ := h
  refine ⟨e, he, ?_⟩
  convert hv using 1
  ext μ u
  simp

/-- A multiple of a realisable vector is a box. -/
theorem isBox_smul_of_realisable (Fr : S.Framing D) [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb) {s : Str S.T}
    {v : s.wt.X → ℂ} (h : RealisableVector (Str.frame Fr lc s) v) (c : ℂ) : IsBox Fr lc s (c • v) := by
  by_cases hc : c = 0
  · left; rw [hc, zero_smul]
  · right
    obtain ⟨e, he, hv⟩ := h
    refine ⟨e * c⁻¹, mul_ne_zero he (inv_ne_zero hc), ?_⟩
    convert hv using 1
    ext μ u
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    field_simp

theorem emit_matrix {Y A N : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N]
    (J : Matrix Y (A × N) ℂ) (v : A → ℂ) :
    ((J ⊗ₖ (1 : Matrix N N ℂ)) * ((Matrix.of fun a (_ : Unit) => v a) ⊗ₖ
      (coordinateCupColumn : Matrix (N × N) Unit ℂ)).submatrix (Equiv.prodAssoc A N N) id).submatrix id
      (Equiv.uniqueProd Unit Unit).symm = Matrix.of fun p (_ : Unit) => ∑ a, J p.1 (a, p.2) * v a := by
  ext ⟨y, ν⟩ u
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_apply, coordinateCupColumn, Matrix.of_apply, id, Equiv.uniqueProd_symm_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]

theorem emitR_matrix {Y N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
    (J : Matrix Y (N × L) ℂ) (v : L → ℂ) :
    (J ⊗ₖ (1 : Matrix N N ℂ)) * ((((1 : Matrix N N ℂ) ⊗ₖ ((Matrix.of fun b (_ : Unit) => v b) ⊗ₖ
      (1 : Matrix N N ℂ)).submatrix id (Equiv.uniqueProd N Unit).symm) *
        (coordinateCupColumn : Matrix (N × N) Unit ℂ)).submatrix (Equiv.prodAssoc N L N) id) =
      Matrix.of fun p (_ : Unit) => ∑ b, J p.1 (p.2, b) * v b := by
  ext ⟨y, ν⟩ u
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodAssoc_apply, coordinateCupColumn, Matrix.of_apply, id, Equiv.uniqueProd_symm_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero, one_mul]

namespace BaseVectors

variable (B : BaseVectors S)

/-- **(B5), the left side**: if the base vector of the right side in the form is realisable (or absent), the emitted
vectors of the left side of every base-vector form are boxes. -/
theorem emittedL_isBox (Fr : S.Framing D) [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (oR : Option B.KR) (i : B.KL) [Nonempty (S.type (B.dispL i)).X]
    (hR : RealisableVector (Str.frame Fr lc (B.strR oR)) (B.vecR oR))
    (s : Str S.T) (J : Matrix s.wt.X (B.baseStr oR (some i)).wt.X ℂ)
    (hJ : IsMap Fr lc (B.baseStr oR (some i)) s J) (c : ℂ) :
    IsBox Fr lc (.cat s (.dual (B.strL (some i)))) (c • B.emittedL oR i s J) := by
  rcases hJ.1 with h0 | hJr
  · left
    funext p
    simp only [BaseVectors.emittedL, h0, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    exact zero_mul _
  · refine isBox_smul_of_realisable Fr lc (realisableVector_of_scaled ?_) c
    set fR := Str.frame Fr lc (B.strR oR)
    set fN := Fr.frame (B.dispL i)
    have vR := scaled_of_realisableVector hR
    have cup : coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
        (Fin.append fN.word fN.dual.word) Fin.elim0 (Fin.append fN.cur fN.dual.cur) emptyPacketChart
        (orderedProductChart fN.chart fN.dual.chart) := fN.cupS_holds
    have c1 := ScaledBank.parallel vR (ScaledBank.of_current cup)
    have c2 := ScaledBank.assocOutputLeft c1
    have c3 := ScaledBank.parallel hJr (ScaledBank.of_current fN.dual.unit)
    have c4 := ScaledBank.series (StepsSquareClassWire.cIso (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ fR.iso fN.iso) fN.dual.iso) _) c2 c3
    have c5 := ScaledBank.dropUnitInput c4
    refine Eq.subst (motive := fun M => M ∈ _) ?_ c5
    exact emit_matrix J (B.vecR oR)

/-- **(B5), the right side**: if the base vector of the left side in the form is realisable (or absent), the
emitted vectors of the right side of every base-vector form are boxes. -/
theorem emittedR_isBox (Fr : S.Framing D) [Nonempty (Fin q)]
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (j : B.KR) (oL : Option B.KL) [Nonempty (S.type (B.dispR j)).X]
    (hL : RealisableVector (Str.frame Fr lc (B.strL oL)) (B.vecL oL))
    (s : Str S.T) (J : Matrix s.wt.X (B.baseStr (some j) oL).wt.X ℂ)
    (hJ : IsMap Fr lc (B.baseStr (some j) oL) s J) (c : ℂ) :
    IsBox Fr lc (.cat s (.dual (B.strR (some j)))) (c • B.emittedR j oL s J) := by
  rcases hJ.1 with h0 | hJr
  · left
    funext p
    simp only [BaseVectors.emittedR, h0, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => ?_)
    exact zero_mul _
  · refine isBox_smul_of_realisable Fr lc (realisableVector_of_scaled ?_) c
    set fL := Str.frame Fr lc (B.strL oL)
    set fN := Fr.frame (B.dispR j)
    have vL := scaled_of_realisableVector hL
    have cup : coordinateCupColumn ∈ D.residuePalette.currentCodeMapBank (Fin.elim0 : Fin 0 → Bool)
        (Fin.append fN.word fN.dual.word) Fin.elim0 (Fin.append fN.cur fN.dual.cur) emptyPacketChart
        (orderedProductChart fN.chart fN.dual.chart) := fN.cupS_holds
    have m1 := ScaledBank.dropUnitInput (ScaledBank.parallel vL (ScaledBank.of_current fN.dual.unit))
    have m2 := ScaledBank.parallel (ScaledBank.of_current fN.unit) m1
    have m3 := ScaledBank.series (StepsSquareClassWire.cIso (orderedProductChart_isometry _ _ fN.iso fN.dual.iso) _)
      (ScaledBank.of_current cup) m2
    have m4 := ScaledBank.assocOutputLeft m3
    have m5 := ScaledBank.parallel hJr (ScaledBank.of_current fN.dual.unit)
    have m6 := ScaledBank.series (StepsSquareClassWire.cIso (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ fN.iso fL.iso) fN.dual.iso) _) m4 m5
    refine Eq.subst (motive := fun M => M ∈ _) ?_ m6
    exact emitR_matrix J (B.vecL oL)

end BaseVectors

/-- Dropping an output factor `Unit` on the empty string. -/
theorem ScaledBank.dropUnitOutput {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent} {p' : Fin b → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix (Unit × J) I ℂ}
    (h : M ∈ ScaledBank D.residuePalette u (Fin.append (Fin.elim0 : Fin 0 → Bool) v) p
      (Fin.append (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) p')
      A (orderedProductChart (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) B)) :
    M.submatrix (Equiv.uniqueProd J Unit).symm id ∈ ScaledBank D.residuePalette u v p p' A B := by
  refine ScaledBank.recastCuts h rfl (Nat.zero_add b).symm rfl ?_ rfl ?_ (Equiv.refl I) (Equiv.uniqueProd J Unit).symm
    ?_ ?_
  · rw [Fin.elim0_append]; funext i; simp
  · rw [Fin.elim0_append]; funext i; simp
  · ext pins i
    simp
  · ext pins j
    simp only [Matrix.submatrix_apply, Equiv.uniqueProd_symm_apply]
    have e : pins ∘ Fin.cast (Nat.zero_add b).symm.symm = Fin.append (Fin.elim0 : Fin 0 → Fin q ⊕ Fin q) pins := by
      rw [Fin.elim0_append]
    rw [e]
    simp [orderedProductChart, emptyPacketChart, Matrix.kroneckerMap_apply]

section Operations

variable (Fr : S.Framing D) [Nonempty (Fin q)]
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)

/-- **The zero vectors are boxes.** -/
theorem isBox_zeroStr (s : Str S.T) : IsBox Fr lc s 0 := Or.inl rfl

/-- **The number `1` on the empty string is a box.** -/
theorem isBox_oneNil : IsBox Fr lc (S := S) .nil (fun _ => 1) := by
  right
  refine ⟨1, one_ne_zero, ?_⟩
  have h := empty_unit D lc
  have e0 : (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent) = 0 := funext fun i => i.elim0
  show _ ∈ D.residuePalette.currentCodeMapBank Fin.elim0 Fin.elim0 Fin.elim0 0 emptyPacketChart emptyPacketChart
  rw [e0]
  refine Eq.subst (motive := fun M => M ∈ _) ?_ h
  ext u v
  simp
  rfl

/-- **The cup of every string is a box.** -/
theorem isBox_cupStr (s : Str S.T) [Nonempty s.wt.X] :
    IsBox Fr lc (.cat s (.dual s)) (fun p : s.wt.X × s.wt.X => if p.1 = p.2 then 1 else 0) := by
  right
  refine ⟨1, one_ne_zero, ?_⟩
  have h := (Str.frame Fr lc s).cupS_holds
  refine Eq.subst (motive := fun M => M ∈ _) ?_ h
  ext p u
  simp [coordinateCupColumn]
  rfl

/-- **Juxtaposition**: the tensor product of boxes on `𝕐` and `𝕐'` is a box on `𝕐 𝕐'`. -/
theorem isBox_juxtapose {a b : Str S.T} {v : a.wt.X → ℂ} {w : b.wt.X → ℂ} (hv : IsBox Fr lc a v)
    (hw : IsBox Fr lc b w) : IsBox Fr lc (.cat a b) (fun p => v p.1 * w p.2) := by
  rcases hv with h0 | rv
  · left; funext p; simp [h0]
  rcases hw with h0 | rw
  · left; funext p; simp [h0]
  right
  apply realisableVector_of_scaled
  have c := ScaledBank.dropUnitInput (ScaledBank.parallel (scaled_of_realisableVector rv)
    (scaled_of_realisableVector rw))
  refine Eq.subst (motive := fun M => M ∈ _) ?_ c
  ext ⟨μ, ν⟩ u
  simp [Matrix.kroneckerMap_apply]
  rfl

end Operations

/-- Adding an input factor `Unit` on the empty string, after the input. -/
theorem ScaledBank.addUnitInputRight {a b : ℕ} {I J : Type} [Fintype I] [Fintype J] {u : Fin a → Bool}
    {v : Fin b → Bool} {p : Fin a → D.residuePalette.PortCurrent} {p' : Fin b → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ} {M : Matrix J I ℂ}
    (h : M ∈ ScaledBank D.residuePalette u v p p' A B) :
    M.submatrix id (Equiv.prodUnique I Unit) ∈ ScaledBank D.residuePalette (Fin.append u (Fin.elim0 : Fin 0 → Bool)) v
      (Fin.append p (Fin.elim0 : Fin 0 → D.residuePalette.PortCurrent)) p'
      (orderedProductChart A (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)) B := by
  refine ScaledBank.recastCuts h (Nat.add_zero a) rfl ?_ rfl ?_ rfl (Equiv.prodUnique I Unit) (Equiv.refl J) ?_ ?_
  · rw [Fin.append_elim0]
  · rw [Fin.append_elim0]
  · ext pins ⟨i, u⟩
    simp [orderedProductChart, emptyPacketChart, Matrix.kroneckerMap_apply]
    rfl
  · ext pins j
    simp

/-- The partial trace over the first factor, up to a scalar. -/
theorem ScaledBank.traceFirst {a b n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq K] {u : Fin a → Bool} {v : Fin b → Bool} {probe : Fin n → Bool}
    {p : Fin a → D.residuePalette.PortCurrent} {p' : Fin b → D.residuePalette.PortCurrent}
    {c : Fin n → D.residuePalette.PortCurrent}
    {A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ} {B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ}
    {C : Matrix (Fin n → Fin q ⊕ Fin q) K ℂ} (iso : Cᴴ * C = 1) {M : Matrix (K × J) (K × I) ℂ}
    (h : M ∈ ScaledBank D.residuePalette (Fin.append probe u) (Fin.append probe v) (Fin.append c p)
      (Fin.append c p') (orderedProductChart C A) (orderedProductChart C B)) :
    traceFirstFactor M ∈ ScaledBank D.residuePalette u v p p' A B := by
  obtain ⟨e, he, hM⟩ := h
  refine ⟨e, he, ?_⟩
  have t := D.residuePalette.currentCodeMapBank_traceFirstCharged iso hM
  have lin : traceFirstFactor (e • M) = e • traceFirstFactor M := by
    ext i j; simp [traceFirstFactor, Finset.mul_sum]
  rwa [lin] at t

theorem rotate_matrix {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (ψ : A × B → ℂ) :
    traceFirstFactor ((((Matrix.of fun p (_ : Unit) => ψ p) ⊗ₖ (1 : Matrix A A ℂ)).submatrix
      (Equiv.prodAssoc A B A).symm id).submatrix id (Equiv.uniqueProd A Unit).symm |>.submatrix id
        (Equiv.prodUnique A Unit)) = Matrix.of fun p (_ : Unit) => ψ (p.2, p.1) := by
  ext ⟨β, α⟩ u
  simp [traceFirstFactor, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem close_matrix {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (ψ : A × ((B × B) × C) → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ (((coordinateCupColumn : Matrix (B × B) Unit ℂ)ᴴ ⊗ₖ (1 : Matrix C C ℂ)).submatrix
      (Equiv.uniqueProd C Unit).symm id)) * Matrix.of (fun p (_ : Unit) => ψ p) =
      Matrix.of fun p (_ : Unit) => ∑ x, ψ (p.1, ((x, x), p.2)) := by
  ext ⟨α, γ⟩ u
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.submatrix_apply, Equiv.uniqueProd_symm_apply, Matrix.conjTranspose_apply, coordinateCupColumn,
    Matrix.of_apply, star_ite, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, id]

section Operations2

variable (Fr : S.Framing D) [Nonempty (Fin q)]
  (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩
    D.presentation.field.complexEmbedding)

/-- **Rotation**: a box on `𝕐 𝕐'` read from `𝕐'` on is a box on `𝕐' 𝕐`. -/
theorem isBox_rotate {a b : Str S.T} {ψ : (Str.cat a b).wt.X → ℂ} (h : IsBox Fr lc (.cat a b) ψ) :
    IsBox Fr lc (.cat b a) (fun p => ψ (p.2, p.1)) := by
  rcases h with h0 | hr
  · left; funext p; rw [h0]; rfl
  right
  apply realisableVector_of_scaled
  have r1 := ScaledBank.parallel (scaled_of_realisableVector hr) (ScaledBank.of_current (Str.frame Fr lc a).unit)
  have r2 := ScaledBank.assocOutputRight r1
  have r3 := ScaledBank.dropUnitInput r2
  have r4 := ScaledBank.addUnitInputRight r3
  have r5 := ScaledBank.traceFirst (Str.frame Fr lc a).iso r4
  refine Eq.subst (motive := fun M => M ∈ _) ?_ r5
  exact rotate_matrix ψ

/-- **Closing a string against its dual**: from a box on `𝕐₁ 𝕐 𝕐^∨ 𝕐₂` the pairing of `𝕐` with `𝕐^∨` gives a box on
`𝕐₁ 𝕐₂`. -/
theorem isBox_close {a y b : Str S.T} [Nonempty y.wt.X] {ψ : (Str.cat a (.cat (.cat y (.dual y)) b)).wt.X → ℂ}
    (h : IsBox Fr lc (.cat a (.cat (.cat y (.dual y)) b)) ψ) :
    IsBox Fr lc (.cat a b) (fun p => ∑ x, ψ (p.1, ((x, x), p.2))) := by
  rcases h with h0 | hr
  · left; funext p; rw [h0]; exact Finset.sum_eq_zero fun _ _ => rfl
  right
  apply realisableVector_of_scaled
  have cup := (Str.frame Fr lc y).cupS_holds
  have cap := D.residuePalette.currentCodeMapBank_adjoint lc.mirror lc.edge lc.left lc.right lc.conjugate
    lc.compatible cup
  have k1 := ScaledBank.parallel (ScaledBank.of_current cap) (ScaledBank.of_current (Str.frame Fr lc b).unit)
  have k2 := ScaledBank.dropUnitOutput k1
  have k3 := ScaledBank.parallel (ScaledBank.of_current (Str.frame Fr lc a).unit) k2
  have k4 := ScaledBank.series (StepsSquareClassWire.cIso (orderedProductChart_isometry _ _ (Str.frame Fr lc a).iso
    (orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ (Str.frame Fr lc y).iso
      (Str.frame Fr lc y).dual.iso) (Str.frame Fr lc b).iso)) _) (scaled_of_realisableVector hr) k3
  refine Eq.subst (motive := fun M => M ∈ _) ?_ k4
  exact close_matrix ψ

end Operations2

end SymPlGH.Paper.StepsSystemBV
