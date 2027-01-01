module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostChart
public import SymPlGH.Paper.Section15StepsBothSidesAssembly
public import SymPlGH.Paper.Section15StepsLiftsHostCoords
public import SymPlGH.Paper.Section15StepsLiftsLetterB0
public import SymPlGH.Paper.Section15StepsLiftsLetterActions

/-!
# Section 15.11, Lemma 15.43(i): the fine classes of rows pass the product of the host

At a place `p_c` the host `E = (V Vᵛ)^c` is read through the chart `J = l(p_c) r(p_c) (L_{p_c} ⊗ G_L)` of
`𝒩 ⊗ Z`, `Z = D ⊗ L_{R,0}` the host of Lemma 15.35. In these coordinates the product of the host is the
concatenation of the lists, the list of the second factor carried past `Z`, followed by the product `m_Z` of `Z`:
`m_E = a^{1/2} J (1 ⊗ m_Z) ε_Z (J^* ⊗ J^*)` (`hostMul_chart`), `a^{1/2}` the scale of the chart unit. The fine classes
of rows pass `𝒩 ⊗ Z` by `ρ` on the lists and by `c_Z` on `Z`, a map of carriers that respects `m_Z`; so the
concatenation and the product commute with the passages, and the passage of the fine classes of rows through the
host, which is `c_Z` read through `J` (Lemma 15.39), passes `m_E` (`rowsPass_hostProduct`).

* `rightActMap_carrierHom`, `concatGen_hom_left`: the concatenation is natural for a map of carriers of the first
  factor;
* `strConcatTo_chart`: the concatenation of two copies of the host read through the chart `G_L`;
* `capMid_chart`: the cap of the two middle letters on two copies of the chart is `a^{1/2} G_L m_Z`;
* `hostZPass_hom`, `hostChartStr_hom`: `c_Z` and `G_L` are maps of carriers;
* `hostMul_chart`, `rowsPass_hostProduct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {F : CodeFamily Bool} {N : ℕ} (w : Fin N → Bool) {X X' Y : Type} [Fintype X] [DecidableEq X]
  [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]

/-- **The concatenation is natural for a map of carriers of the first factor**:
`ε_Q ((1 ⊗ f) ⊗ 1) = (1 ⊗ (f ⊗ 1)) ε_P`. -/
theorem concatGen_hom_left (P : F.Carrier X) (Q : F.Carrier X') (f : Matrix X' X ℂ) (hf : Carrier.Hom P Q f) :
    concatGen w Q (Y := Y) * (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ f) ⊗ₖ
        (1 : Matrix (F.Tup w × Y) (F.Tup w × Y) ℂ)) =
      ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix Y Y ℂ))) * concatGen w P (Y := Y) := by
  ext ⟨g, x, y⟩ ⟨⟨a, s⟩, ⟨b, s'⟩⟩
  have key := congrFun (congrFun (adjRight_carrierHom w P Q f hf (Pi.single b 1)) (g, x)) (a, s)
  rw [concatGen_eq_submatrix, concatGen_eq_submatrix]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, id_eq, concatSplitGen, genSplit,
    Equiv.prodAssoc_symm_apply, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply] at key ⊢
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Prod.mk.injEq, ite_and] at key ⊢
  by_cases hy : y = s'
  · subst hy
    simp only [if_true, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    exact key.symm
  · simp [hy, Ne.symm hy]

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q)

theorem strConcatTo_eq_concatGen (S S' : List Bool) :
    strConcatTo K w S S' (S ++ S') rfl =
      (concatGen w (K.strCarrier S) (Y := strType q S')).submatrix (fun p => (p.1, strAppendEquiv S S' p.2)) id := by
  ext ⟨g, t⟩ ⟨r₁, r₂⟩
  rw [strConcatTo_apply, concatGen_eq_submatrix]
  simp only [Matrix.submatrix_apply, id_eq, concatSplitGen, genSplit, Equiv.prodAssoc_symm_apply, Matrix.of_apply,
    cast_eq]

/-- **The concatenation of two strings read through charts**: for a map of carriers `f : P → S` on the first factor
and any map `g` on the second, `ε_{S,S'} ((1 ⊗ f) ⊗ (1 ⊗ g)) = (1 ⊗ (f ⊗ g)) ε_P`. -/
theorem strConcatTo_chart (S S' : List Bool) (P : F.Carrier X) (f : Matrix (strType q S) X ℂ)
    (hf : Carrier.Hom P (K.strCarrier S) f) (g : Matrix (strType q S') Y ℂ) :
    strConcatTo K w S S' (S ++ S') rfl * (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ f) ⊗ₖ
        ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ g)) =
      ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ ((f ⊗ₖ g).submatrix (strAppendEquiv S S') id)) *
        concatGen w P (Y := Y) := by
  have e1 : (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ f) ⊗ₖ ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ g)) =
      (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ f) ⊗ₖ (1 : Matrix (F.Tup w × strType q S') _ ℂ)) *
        ((1 : Matrix (F.Tup w × X) _ ℂ) ⊗ₖ ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ g)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 := concatGen_hom_left w (Y := strType q S') P (K.strCarrier S) f hf
  have h2 := concatGen_mapSecond w P g
  have e2 : ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ ((f ⊗ₖ g).submatrix (strAppendEquiv S S') id)) =
      (((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ (f ⊗ₖ (1 : Matrix (strType q S') _ ℂ))) *
        ((1 : Matrix (F.Tup w) (F.Tup w) ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ g))).submatrix
        (fun p => (p.1, strAppendEquiv S S' p.2)) id := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    ext ⟨g₁, t⟩ ⟨g₂, x, y⟩
    simp only [Matrix.submatrix_apply, id_eq, kroneckerMap_apply]
  have sub : ∀ {A B C : Type} [Fintype B] (Mx : Matrix A B ℂ) (Nx : Matrix B C ℂ) {A' : Type} (e : A' → A),
      Mx.submatrix e id * Nx = (Mx * Nx).submatrix e id := by
    intro _ _ _ _ Mx Nx _ e; ext i j; simp [Matrix.mul_apply]
  rw [strConcatTo_eq_concatGen, e1, ← Matrix.mul_assoc, sub, sub, h1, Matrix.mul_assoc, h2, e2, sub,
    ← Matrix.mul_assoc]

/-- A map of the second string beside the identity of `U` is natural when the map is. -/
theorem appendRightMap_hom (U : List Bool) {S S' : List Bool} (f : Matrix (strType q S') (strType q S) ℂ)
    (hf : Carrier.Hom (K.strCarrier S) (K.strCarrier S') f) :
    Carrier.Hom (K.strCarrier (U ++ S)) (K.strCarrier (U ++ S')) (appendRightMap U f) := by
  have h := (((appendMat_hom K U S).adjoint).comp ((Carrier.Hom.id (K.strCarrier U)).kron hf)).comp
    (appendMat_hom K U S')
  convert h using 1
  ext y y'
  simp only [appendRightMap, Matrix.submatrix_apply, Matrix.mul_apply, appendMat, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- A map of the first string beside the identity of `U` is natural when the map is. -/
theorem appendLeftMap_hom (U : List Bool) {S S' : List Bool} (f : Matrix (strType q S') (strType q S) ℂ)
    (hf : Carrier.Hom (K.strCarrier S) (K.strCarrier S') f) :
    Carrier.Hom (K.strCarrier (S ++ U)) (K.strCarrier (S' ++ U)) (appendLeftMap U f) := by
  have h := (((appendMat_hom K S U).adjoint).comp (hf.kron (Carrier.Hom.id (K.strCarrier U)))).comp
    (appendMat_hom K S' U)
  convert h using 1
  ext y y'
  simp only [appendLeftMap, Matrix.submatrix_apply, Matrix.mul_apply, appendMat, Matrix.of_apply,
    Matrix.conjTranspose_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Generic

section Rows

variable {q : ℕ}

/-- The cap of the two middle letters in the coordinates of `End(V) ⊗ End(V)`: the product of matrices. -/
theorem capMatrix_apply (a d a' b c d' : Fin q) :
    (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))) (a, d) ((a', b), (c, d')) =
      if a = a' ∧ b = c ∧ d = d' then 1 else 0 := by
  haveI : Nonempty (Fin q) := ⟨a⟩
  have hs : Structure.matrixLetterScale (Fin q) ≠ 0 := by
    intro h0
    have := Structure.matrixLetterScale_mul_sqrt (V := Fin q)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  rw [show ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ)) =
      (Structure.matrixLetterScale (Fin q))⁻¹ • Structure.matrixLetterMul (Fin q) by
    rw [matrixLetterMul_eq, smul_smul, inv_mul_cancel₀ hs, one_smul]]
  simp only [Matrix.smul_apply, Structure.matrixLetterMul, Matrix.of_apply, smul_eq_mul]
  by_cases h : a = a' ∧ b = c ∧ d = d'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [inv_mul_cancel₀ hs]
  · rw [if_neg, if_neg h, mul_zero]
    rintro ⟨h1, h2, h3⟩; exact h ⟨h1, h2, h3.symm⟩

end Rows

section RowsHost

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

variable (q) in
/-- The cap of the two middle letters of `V Vᵛ V Vᵛ`, onto `V Vᵛ`. -/
abbrev capMidStr : Matrix (strType q [true, false]) (strType q [true, false, true, false]) ℂ :=
  appendRightMap [true] (capRest q)

/-- Two copies of a chart of `V Vᵛ` side by side, on `V Vᵛ V Vᵛ`. -/
abbrev chartPairOf {Zt : Type} (Γ : Matrix (strType q [true, false]) Zt ℂ) :
    Matrix (strType q [true, false, true, false]) (Zt × Zt) ℂ :=
  (Γ ⊗ₖ Γ).submatrix (strAppendEquiv [true, false] [true, false]) id

/-- Two copies of the chart `G_L` side by side, on `V Vᵛ V Vᵛ`. -/
abbrev chartPair : Matrix (strType q [true, false, true, false]) ((pair.rightSupport × Fin q) × (pair.rightSupport × Fin q)) ℂ :=
  chartPairOf (hostChartStr M)

/-- **The passage `c_Z` of the fine classes of rows through the host is a map of carriers.** -/
theorem hostZPass_hom :
    Carrier.Hom (M.DL.tensor (M.DL.tensor M.AR)) ((M.DL.tensor M.AR).tensor M.DL) (hostZPass M) := by
  rw [hostPass_eq_successive M]
  exact Carrier.Hom.successive M.RL_hom M.fourCycle_hom

/-- **The chart `G_L` of the host is a map of carriers** into the string `V Vᵛ`. -/
theorem hostChartStr_hom :
    Carrier.Hom (M.DL.tensor M.AR) ((shoreKindCharts M).strCarrier [true, false]) (hostChartStr M) := by
  have hK : Carrier.Hom (M.L1.tensor M.Lv) ((shoreKindCharts M).strCarrier [true, false])
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) :=
    (Carrier.Hom.id M.L1).kron (hom_strRightUnit M.Lv)
  rw [hostChartStr_eq]
  exact M.chart_hom.comp hK

/-- **The cap of the two middle letters of `V Vᵛ V Vᵛ` is a map of carriers.** -/
theorem capMid_hom :
    Carrier.Hom ((shoreKindCharts M).strCarrier [true, false, true, false]) ((shoreKindCharts M).strCarrier [true, false])
      (capMidStr q) := by
  have h2 := appendLeftMap_hom (shoreKindCharts M) [false] (capFT q) (capFT_hom M)
  rw [← capRest_eq] at h2
  exact appendRightMap_hom (shoreKindCharts M) [true] (capRest q) h2

/-- The coordinates of `V Vᵛ V Vᵛ` as `End(V) ⊗ End(V)`. -/
def hostPairEquiv : strType q [true, false, true, false] ≃ (Fin q × Fin q) × (Fin q × Fin q) where
  toFun t := ((t.1, t.2.1), (t.2.2.1, t.2.2.2.1))
  invFun x := (x.1.1, (x.1.2, (x.2.1, (x.2.2, ()))))
  left_inv t := by rcases t with ⟨a, b, c, d, u⟩; cases u; rfl
  right_inv x := by rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

/-- The cap of the two middle letters is the product of matrices, read in the coordinates of `End(V)`. -/
theorem capMidStr_eq :
    capMidStr q = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))).submatrix hostStrEquiv hostPairEquiv := by
  ext ⟨t1, t2, u⟩ ⟨a, b, c, d, u'⟩
  change _ = (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))) (t1, t2) ((a, b), (c, d))
  rw [capMatrix_apply]
  change ((1 : Matrix (strType q [true]) (strType q [true]) ℂ) ⊗ₖ capRest q) ((t1, ()), (t2, u))
    ((a, ()), (b, (c, (d, u')))) = _
  rw [kroneckerMap_apply, Matrix.one_apply]
  change _ * (if b = c ∧ t2 = d then (1 : ℂ) else 0) = _
  have e1 : ∀ x y : strType q [true], x = y ↔ x.1 = y.1 := fun x y =>
    ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h (Subsingleton.elim _ _)⟩
  by_cases h1 : t1 = a <;> by_cases h2 : b = c <;> by_cases h3 : t2 = d <;> simp [h1, h2, h3] <;>
    first | rfl | exact fun h => h1 ((e1 _ _).1 h)

/-- **The cap of the two middle letters on two copies of a chart of a host** `G ⊆ End(V)` closed under the product of
matrices, `G m = s⁻¹ (G ⊗ G)` composed: it is `s G m`. -/
theorem capMid_chart_of {Zt : Type} [Fintype Zt] [DecidableEq Zt] (Gm : Matrix (Fin q × Fin q) Zt ℂ)
    (μ : Matrix Zt (Zt × Zt) ℂ) (s : ℂ) (hs : s ≠ 0)
    (h : Gm * μ = s⁻¹ • ((((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))) * (Gm ⊗ₖ Gm))) :
    capMidStr q * chartPairOf (Gm.submatrix (hostStrEquiv (q := q)) id) =
      s • (Gm.submatrix (hostStrEquiv (q := q)) id * μ) := by
  have hP : chartPairOf (Gm.submatrix (hostStrEquiv (q := q)) id) = (Gm ⊗ₖ Gm).submatrix hostPairEquiv id := by
    ext ⟨a, b, c, d, u⟩ w
    cases u
    rfl
  have h' : (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.leftUnitorMat (Fin q)) *
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ))) *
        (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Carrier.assocMat (Fin q) (Fin q) (Fin q)) *
          (Carrier.assocMat (Fin q) (Fin q) (Fin q × Fin q))ᴴ))) * (Gm ⊗ₖ Gm) = s • (Gm * μ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hs, one_smul]
  rw [capMidStr_eq, hP, Matrix.submatrix_mul_equiv, h']
  ext i j
  simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, Matrix.mul_apply]

/-- **The cap of the two middle letters on two copies of the chart** is `a^{1/2} G_L m_Z`. -/
theorem capMid_chart :
    capMidStr q * chartPair M =
      chartUnitScale (Fin q) pair.rightSupport •
        (hostChartStr M * Evaluation.Odd.hostMul S.charts.right S.charts.rightForm M.hadamard) :=
  capMid_chart_of (hostZChart S.charts) _ _ M.shoreScale_ne
    (outerChartL_mul_hostMul S.charts.right S.charts.rightForm M.hadamard)

/-- **The product of the host read through a chart**: for a chart `Γ` of a host `Z` in `V Vᵛ`, a map of carriers on
which the cap of the two middle letters is `s Γ m_Z`, and `J = l(p_c) r(p_c) (L_{p_c} ⊗ Γ)` with `J J^* = l(p_c) r(p_c)`,
`m_E = s J (1 ⊗ m_Z) ε_Z (J^* ⊗ J^*)`, the concatenation `ε_Z` of two copies of `𝒩 ⊗ Z` followed by the product
of `Z`. -/
theorem hostMul_chart_of {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc)
    {Zt : Type} [Fintype Zt] [DecidableEq Zt] (Zc : (shoreFamily M).Carrier Zt)
    (Γ : Matrix (strType q [true, false]) Zt ℂ) (hΓ : Carrier.Hom Zc ((shoreKindCharts M).strCarrier [true, false]) Γ)
    (μZ : Matrix Zt (Zt × Zt) ℂ) (s : ℂ)
    (hcap' : capMidStr q * chartPairOf Γ = s • (Γ * μZ))
    (hJJ : (returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ Γ)) *
      (returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ Γ))ᴴ =
        returning (shoreKindCharts M) sort pc [true, false]) :
    hostMul M sort pc = s •
      ((returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ Γ)) *
        (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ μZ) *
          concatGen sort Zc (Y := Zt)) *
        ((returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ Γ))ᴴ ⊗ₖ
          (returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ Γ))ᴴ)) := by
  set R := returning (shoreKindCharts M) sort pc [true, false] with hRdef
  set L := listLeft (shoreFamily M) sort pc with hLdef
  set X := L ⊗ₖ Γ with hXdef
  set J := R * X with hJdef
  set l := adjLeft (Y := strType q [true, false]) (shoreFamily M) sort pc with hldef
  set r2 := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false]) pc with hr2def
  set r4 := adjRight (shoreFamily M) sort ((shoreKindCharts M).strCarrier [true, false, true, false]) pc with hr4def
  set cat := strConcatTo (shoreKindCharts M) sort [true, false] [true, false] [true, false, true, false] rfl with hcat
  set cg := concatGen sort Zc (Y := Zt) with hcg
  set capM : Matrix ((shoreFamily M).Tup sort × strType q [true, false])
      ((shoreFamily M).Tup sort × strType q [true, false, true, false]) ℂ := hostCapMid M sort with hcapMdef
  obtain ⟨hLh, hLL, -⟩ := listLeft_isPlace M hpc
  have hpp := (isPlace_letterFacts M sort pc hpc).1
  have hX : X = L ⊗ₖ Γ := rfl
  have hJX : J = R * X := rfl
  have hR : R = l * r2 := rfl
  have hcomm : l * r2 = r2 * l := adjLeft_adjRight_comm _ sort _ pc pc
  have hll : l * l = l := by rw [hldef, ← adjLeft_mul, hpp]
  have hrr : r2 * r2 = r2 := by rw [hr2def, ← adjRight_mul, hpp]
  have hlX : l * X = X := by
    rw [hX, hldef, adjLeft, ← mul_kronecker_mul, ← hLdef, hLL, Matrix.one_mul]
  have hJ : J = r2 * X := by rw [hJX, hR, hcomm, Matrix.mul_assoc, hlX]
  have hRr : R * r2 = R := by rw [hR, Matrix.mul_assoc, hrr]
  have hRl : R * l = R := by rw [hR, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hll]
  have hlr2X : l * (r2 * X) = r2 * X := by rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hlX]
  have hbal : cat * (r2 ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ)) =
      cat * ((1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ) ⊗ₖ l) :=
    (strConcatTo_balance (shoreKindCharts M) sort [true, false] [true, false] [true, false, true, false] rfl pc).symm
  have hcr : cat * ((1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ) ⊗ₖ r2) = r4 * cat :=
    strConcatTo_adjRight (shoreKindCharts M) sort [true, false] [true, false] [true, false, true, false] rfl pc
  -- the cuts of the two factors move to the output
  have stepB : cat * (J ⊗ₖ J) = r4 * cat * (X ⊗ₖ X) := by
    have e1 : J ⊗ₖ J = (r2 ⊗ₖ (1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ)) *
        (X ⊗ₖ (r2 * X)) := by rw [← mul_kronecker_mul, Matrix.one_mul, ← hJ]
    have e2 : ((1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ) ⊗ₖ l) * (X ⊗ₖ (r2 * X)) =
        X ⊗ₖ (r2 * X) := by rw [← mul_kronecker_mul, Matrix.one_mul, hlr2X]
    have e3 : X ⊗ₖ (r2 * X) = ((1 : Matrix ((shoreFamily M).Tup sort × strType q [true, false]) _ ℂ) ⊗ₖ r2) *
        (X ⊗ₖ X) := by rw [← mul_kronecker_mul, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, hbal, Matrix.mul_assoc, e2, e3, ← Matrix.mul_assoc, hcr]
  -- the cap carries the right action
  have hcapM : capM = (1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ capMidStr q := hostCapMid_eq M sort
  have stepC : capM * r4 = r2 * capM := by
    rw [hcapM]
    exact adjRight_carrierHom sort _ _ (capMidStr q) (capMid_hom M) pc
  -- the chart on both factors
  have hX2 : X ⊗ₖ X = (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ) ⊗ₖ
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ)) *
      ((L ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ (L ⊗ₖ (1 : Matrix Zt Zt ℂ))) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← hX]
  have hcat : cat * (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ) ⊗ₖ
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ)) =
      ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ chartPairOf Γ) * cg :=
    strConcatTo_chart sort (shoreKindCharts M) [true, false] [true, false] Zc Γ hΓ Γ
  have hcap : capM * ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ chartPairOf Γ) =
      s • (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ) * ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ μZ)) := by
    rw [hcapM, ← mul_kronecker_mul, Matrix.one_mul, hcap', ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.kronecker_smul]
  have hRG : R * ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ) = J := by
    rw [← hRl, Matrix.mul_assoc, hJX]
    congr 1
    rw [hldef, adjLeft, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have core : R * capM * cat * (J ⊗ₖ J) =
      s • (J * (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ μZ) * cg) *
        ((L ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ (L ⊗ₖ (1 : Matrix Zt Zt ℂ)))) := by
    calc R * capM * cat * (J ⊗ₖ J)
        = R * (capM * r4) * cat * (X ⊗ₖ X) := by
          rw [Matrix.mul_assoc (R * capM), stepB]; simp only [Matrix.mul_assoc]
      _ = R * capM * (cat * (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ) ⊗ₖ
            ((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ Γ))) *
            ((L ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ
              (L ⊗ₖ (1 : Matrix Zt Zt ℂ))) := by
          rw [stepC, ← Matrix.mul_assoc R r2, hRr, hX2]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hcat]
          rw [← Matrix.mul_assoc (R * capM), Matrix.mul_assoc R, hcap, Matrix.mul_smul,
            ← Matrix.mul_assoc R, hRG]
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have hLJ : (L ⊗ₖ (1 : Matrix Zt Zt ℂ)) * Jᴴ = Jᴴ := by
    rw [hJX, conjTranspose_mul, ← Matrix.mul_assoc, hX, conjTranspose_kronecker, ← mul_kronecker_mul, hLh, hLL,
      Matrix.one_mul]
  have hRR : R ⊗ₖ R = (J ⊗ₖ J) * (Jᴴ ⊗ₖ Jᴴ) := by
    rw [← mul_kronecker_mul, hJdef, hXdef, hJJ]
  change R * capM * cat * (R ⊗ₖ R) = _
  rw [hRR, ← Matrix.mul_assoc, core, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_assoc _ ((L ⊗ₖ (1 : Matrix Zt Zt ℂ)) ⊗ₖ
    (L ⊗ₖ (1 : Matrix Zt Zt ℂ))), ← mul_kronecker_mul, hLJ]


/-- **The product of the host read through the chart `G_L`**: `m_E = a^{1/2} J (1 ⊗ m_Z) ε_Z (J^* ⊗ J^*)`. -/
theorem hostMul_chart {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostMul M sort pc = chartUnitScale (Fin q) pair.rightSupport •
      (hostCutChartAt M sort pc *
        (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ
            Evaluation.Odd.hostMul S.charts.right S.charts.rightForm M.hadamard) *
          concatGen sort (M.DL.tensor M.AR) (Y := pair.rightSupport × Fin q)) *
        ((hostCutChartAt M sort pc)ᴴ ⊗ₖ (hostCutChartAt M sort pc)ᴴ)) :=
  hostMul_chart_of M sort hpc (M.DL.tensor M.AR) (hostChartStr M) (hostChartStr_hom M) _ _ (capMid_chart M)
    (hostCutChartAt_coiso M hpc)

end Corner

end RowsHost

section RowsProduct

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfin : FinitePowerRays (transportedProjection (Corner.transferAmbPass M 1) (Corner.transferRangeProj M 1 0)))
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

include xfer roots conj keep positive d hfin in
/-- **The fine classes of rows pass the product of the host** (Lemma 15.43(i)): the passage through the host
`E = (V Vᵛ)^c` passes `m_E`. -/
theorem rowsPass_hostProduct {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    HostProduct M sort pc (rowsPass M sort pc [true, false]) := by
  have hJ : CommutesPass (mixedListPass M sort (hostZPass M)) (rowsPass M sort pc [true, false])
      (hostCutChartAt M sort pc) := rowsPass_host M xfer roots conj keep positive d hfin sort hpc
  have hc := (rowsPass_onRange M xfer roots conj keep positive d hfin sort hpc [true, false]).1
  have hc' : mixedListPass M sort (hostZPass M) * (mixedListPass M sort (hostZPass M))ᴴ = 1 := by
    obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) sort M.DL
    obtain ⟨z1, z2⟩ := hostZPass_unitary M
    exact (successiveCarrierPassage_unitary _ _ (by rw [conjTranspose_conjTranspose]; exact u1)
      (by rw [conjTranspose_conjTranspose]; exact u2) z1 z2).2
  have hJR : (hostCutChartAt M sort pc)ᴴ * returning (shoreKindCharts M) sort pc [true, false] =
      (hostCutChartAt M sort pc)ᴴ := by
    rw [hostCutChartAt, conjTranspose_mul, returning_herm M hpc, Matrix.mul_assoc, returning_idem' M hpc]
  have hν := (concatGen_commutes sort M.DL (M.DL.tensor M.AR) (hostZPass M) (hostZPass_hom M) (hostZPass M)).passComp
    ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DL)).passKron (hostPass_mul M))
  exact passesHostMap_of_chart _ _ _ _ hJ hc hc' hJR _ _ _ (hostMul_chart M sort hpc) hν

end Corner

end RowsProduct

end SymPlGH.Paper.Section15Steps
