module

public import SymPlGH.Paper.Section15PiecesPrintedFamily
public import SymPlGH.Paper.Section15Lemma1572WholeListFinal
public import SymPlGH.Paper.Section15StepsCapsUncutColsStrip
public import SymPlGH.Paper.Section15StepsShoreChartsGluing
public import SymPlGH.Paper.Section15StepsLiftsSandwichRealisable
public import SymPlGH.Paper.Section15StepsWordChartBank
public import SymPlGH.Evaluation.Odd.Codes.OpenedReaders4Traces
public import SymPlGH.Paper.Section15PiecesPartialTrace
public import SymPlGH.Paper.Section15NumberingRealisable

/-!
# The partial traces of realisable maps on `𝒩 ⊗ Vᵛ V` are realisable

The partial trace of an operator on `𝒩 ⊗ Vᵛ V` is its closure by the cups of the two legs of the doubled wire
`Vᵛ V`, a map of `𝒩` to itself (Lemma 15.69, the partial traces). It is `(1 ⊗ cup)^* (T ⊗ 1) (1 ⊗ cup)`, with the
cup of `Vᵛ V ⊗ Vᵛ V` made of the cap of the two middle legs and the cap of the two outer legs, so it is realisable
when `T` is.

* `traceDW`: the partial trace over the doubled wire;
* `traceDW_realisable`: the partial trace of a realisable map on a wire beside the doubled wire is realisable;
* `ptrR_realisable`, `ptrL_realisable`: the partial traces over the doubled wire, on either side, of realisable maps.

Paper: Lemma 15.69 (the partial traces of a piece are realisable); Lemma 15.72(iv); Lemma 15.67.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### The partial trace over the doubled wire -/

section Trace

variable {q : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- The pairing of the two copies of the doubled wire by the cup: the outer legs and the inner legs. -/
def dwSwap : strType q [false, true] ≃ strType q [false, true] where
  toFun w := (w.2.1, (w.1, ()))
  invFun w := (w.2.1, (w.1, ()))
  left_inv w := by obtain ⟨a, b, ⟨⟩⟩ := w; rfl
  right_inv w := by obtain ⟨a, b, ⟨⟩⟩ := w; rfl

/-- **The cup of `Vᵛ V ⊗ Vᵛ V`**, `∑ e_w ⊗ e_{w'}` over the pairs matched by the caps. -/
def cupDW : Matrix (strType q [false, true] × strType q [false, true]) (strType q []) ℂ :=
  Matrix.of fun p _ => if p.1 = dwSwap p.2 then 1 else 0

/-- **The cup beside a wire**: `x ↦ (x ⊗ cup)`, from `X` to `(X ⊗ Vᵛ V) ⊗ Vᵛ V`. -/
def cupBesideR : Matrix ((X × strType q [false, true]) × strType q [false, true]) X ℂ :=
  Matrix.of fun p x => if p.1.1 = x ∧ p.1.2 = dwSwap p.2 then 1 else 0

/-- The partial trace is the closure by the cup beside the wire. -/
theorem ptrR_eq_cup (E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ) :
    Codes.ptrR E = (cupBesideR (X := X) (q := q))ᴴ *
      (E ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * cupBesideR := by
  ext x y
  simp only [Codes.ptrR, cupBesideR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (Equiv.sum_comp dwSwap (fun w => E (x, w) (y, w))).symm

/-- **The cup beside a wire, on the left**: `x ↦ (cup ⊗ x)`, from `X` to `Vᵛ V ⊗ (Vᵛ V ⊗ X)`. -/
def cupBesideL : Matrix (strType q [false, true] × (strType q [false, true] × X)) X ℂ :=
  Matrix.of fun p x => if p.2.2 = x ∧ p.1 = dwSwap p.2.1 then 1 else 0

/-- The partial trace over the left factor is the closure by the cup beside the wire on the left. -/
theorem ptrL_eq_cup (E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ) :
    Codes.ptrL E = (cupBesideL (X := X) (q := q))ᴴ *
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ E) * cupBesideL := by
  ext x y
  simp only [Codes.ptrL, cupBesideL, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero]
  simp only [ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq]

/-- The partial trace of a conjugate by `ι ⊗ 1` is the conjugate of the partial trace by `ι`. -/
theorem ptrR_conj {Y : Type} [Fintype Y] [DecidableEq Y] (ι : Matrix Y X ℂ)
    (E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ) :
    Codes.ptrR ((ι ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ)) * E *
      (ι ⊗ₖ (1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ))ᴴ) = ι * Codes.ptrR E * ιᴴ := by
  ext x y
  simp only [Codes.ptrR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_ite, ite_mul,
    mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

/-- The partial trace on the left of a conjugate by `1 ⊗ ι` is the conjugate of the partial trace by `ι`. -/
theorem ptrL_conj {Y : Type} [Fintype Y] [DecidableEq Y] (ι : Matrix Y X ℂ)
    (E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ) :
    Codes.ptrL (((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ ι) * E *
      ((1 : Matrix (strType q [false, true]) (strType q [false, true]) ℂ) ⊗ₖ ι)ᴴ) = ι * Codes.ptrL E * ιᴴ := by
  ext x y
  simp only [Codes.ptrL, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, apply_ite star, star_one, star_zero, mul_ite, ite_mul,
    mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem ptrR_smul' (c : ℂ) (E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ) :
    Codes.ptrR (c • E) = c • Codes.ptrR E := by
  ext x y
  simp [Codes.ptrR, Finset.mul_sum]

theorem ptrL_smul' (c : ℂ) (E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ) :
    Codes.ptrL (c • E) = c • Codes.ptrL E := by
  ext x y
  simp [Codes.ptrL, Finset.mul_sum]

end Trace

/-! ### The cups are realisable -/

theorem strSum_cons {q : ℕ} (b : Bool) (T : List Bool) (f : strType q (b :: T) → ℂ) :
    ∑ t, f t = ∑ x : Fin q, ∑ t : strType q T, f (x, t) :=
  Fintype.sum_prod_type f

theorem strSum_nil {q : ℕ} (f : strType q [] → ℂ) : ∑ t, f t = f () := by
  show ∑ t : Unit, f t = f ()
  exact Finset.sum_singleton f ()

section Legs

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite S.charts)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q)

local notation "Ls" => KindCharts.legString (shoreKindCharts M)

open WordChart

include conj keep positive in
/-- **The cap of the two middle legs of `Vᵛ V Vᵛ V` is realisable**, onto `Vᵛ V`. -/
theorem capMidFT_realisable :
    (Ls [false, true, false, true]).Realisable (Ls [false, true]) (capStr (q := q) [false] [true] true) := by
  have hL : (Ls [true, false]).Realisable (Ls []) (legCapVec q) :=
    legStringCap_realisable (M := M) C positive conj keep true
  have hLt := hL.tensor (legString_wire (M := M) C positive [true])
  have sp2 := legString_split_realisable M positive [true, false] [true]
  have jn2 := legString_join_realisable M positive [] [true]
  have inner := (sp2.comp hLt).comp jn2
  have sp1 := legString_split_realisable M positive [false] [true, false, true]
  have jn1 := legString_join_realisable M positive [false] [true]
  have outer := (sp1.comp ((legString_wire (M := M) C positive [false]).tensor inner)).comp jn1
  refine outer.of_eq ?_
  have hsub : ∀ {Y Z Z' Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype Z']
      [DecidableEq Z'] [Fintype Y'] [DecidableEq Y'] (A : Matrix Z Z' ℂ) (e : Y ≃ Z) (f : Y' ≃ Z'),
      A.submatrix e f = coordRelabel e * A * coordRelabel f.symm := by
    intro Y Z Z' Y' _ _ _ _ _ _ _ _ A e f
    rw [coordRelabel_mul, mul_coordRelabel, Equiv.symm_symm, Matrix.submatrix_submatrix]
    rfl
  unfold capStr appendRightMap appendLeftMap
  rw [hsub, hsub]
  simp only [Matrix.mul_assoc]
  rfl

theorem capStrFT_apply (x y a b c e : Fin q) :
    capStr (q := q) [false] [true] true (x, (y, ())) (a, (b, (c, (e, ())))) =
      (if x = a then 1 else 0) * ((if b = c then 1 else 0) * (if y = e then 1 else 0)) := by
  change (1 : Matrix (strType q [false]) (strType q [false]) ℂ) (x, ()) (a, ()) *
    ((legCapVec q) () (b, (c, ())) * (1 : Matrix (strType q [true]) (strType q [true]) ℂ) (y, ()) (e, ())) = _
  rw [Matrix.one_apply, Matrix.one_apply]
  simp [legCapVec, strType_cons_eq_iff]

include conj keep positive in
/-- **The cup of `Vᵛ V ⊗ Vᵛ V` is realisable**: the adjoint of the cap of the middle legs and of the outer legs. -/
theorem cupDW_realisable : (Ls []).Realisable ((Ls [false, true]).tensor (Ls [false, true])) (cupDW (q := q)) := by
  have hc := (capMidFT_realisable M conj keep positive).comp (legStringCap_realisable (M := M) C positive conj keep false)
  have h := (hc.adjoint C conj keep).comp (legString_split_realisable M positive [false, true] [false, true])
  refine h.of_eq ?_
  ext ⟨⟨a, b, ⟨⟩⟩, ⟨c, e, ⟨⟩⟩⟩ ⟨⟩
  rw [coordRelabel_mul, Matrix.submatrix_apply, Matrix.conjTranspose_apply, Matrix.mul_apply]
  change star (∑ m : Fin q × (Fin q × Unit), legStringCap (q := q) () m *
    capStr (q := q) [false] [true] true m (a, (b, (c, (e, ()))))) = _
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, legStringCap, Matrix.of_apply]
  simp only [PUnit.default_eq_unit, cupDW, dwSwap, Equiv.coe_fn_mk, Matrix.of_apply,
    strType_cons_eq_iff, and_true]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    mul_ite, mul_one, mul_zero]
  refine (congrArg star (Finset.sum_congr rfl fun x _ => capStrFT_apply x x a b c e)).trans ?_
  show _ = if ((a, (b, ())) : Fin q × (Fin q × Unit)) = (e, (c, ())) then 1 else 0
  by_cases hb : b = c <;> by_cases ha : a = e <;> simp [ha, hb, eq_comm (a := e), Finset.sum_ite_eq', ite_and]

variable {X : Type} [Fintype X] [DecidableEq X] {A : WordChart (FramedCyclicPresentation.localPalette D period) X}

include conj keep positive in
/-- **The cup beside a wire is realisable.** -/
theorem cupBeside_realisable (hA : A.Realisable A 1) :
    A.Realisable ((A.tensor (Ls [false, true])).tensor (Ls [false, true])) (cupBesideR (X := X) (q := q)) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have h := ((hA.unitRight C conj keep).comp (hA.tensor (cupDW_realisable M conj keep positive))).comp
    (Realisable.assocL hA hL hL)
  refine h.of_eq ?_
  ext ⟨⟨x', w⟩, w'⟩ x
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, cupBesideR, cupDW, Matrix.of_apply]
  simp only [Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply, Equiv.punitProd_apply,
    Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single x' (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single w (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single w' (fun b hb => by simp [Ne.symm hb])]
  by_cases h1 : x' = x <;> by_cases h2 : w = dwSwap w' <;> simp [h1, h2]

include conj keep positive in
/-- **The cup beside a wire, on the left, is realisable.** -/
theorem cupBesideL_realisable (hA : A.Realisable A 1) :
    A.Realisable ((Ls [false, true]).tensor ((Ls [false, true]).tensor A)) (cupBesideL (X := X) (q := q)) := by
  have hL := legString_wire (M := M) C positive [false, true]
  have h := (hA.unitLeft.comp ((cupDW_realisable M conj keep positive).tensor hA)).comp
    (Realisable.assocR hL hL hA)
  refine h.of_eq ?_
  ext ⟨w', w, x'⟩ x
  simp only [Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, cupBesideL, cupDW, Matrix.of_apply]
  simp only [Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.prodPUnit_apply, Equiv.punitProd_apply,
    Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_eq_single w' (fun b hb => by simp [Ne.symm hb]),
    Fintype.sum_eq_single w (fun b hb => by simp [Ne.symm hb])]
  by_cases h1 : x' = x <;> by_cases h2 : w' = dwSwap w <;> simp [h1, h2]

include conj keep positive in
/-- **The partial trace over the doubled wire of a realisable map is realisable.** -/
theorem ptrR_realisable (hA : A.Realisable A 1)
    {E : Matrix (X × strType q [false, true]) (X × strType q [false, true]) ℂ}
    (hE : (A.tensor (Ls [false, true])).Realisable (A.tensor (Ls [false, true])) E) : A.Realisable A (Codes.ptrR E) := by
  have hK := cupBeside_realisable M conj keep positive hA
  have h := (hK.comp (hE.tensor (legString_wire (M := M) C positive [false, true]))).comp (hK.adjoint C conj keep)
  rw [ptrR_eq_cup, Matrix.mul_assoc]
  exact h

include conj keep positive in
/-- **The partial trace over the doubled wire on the left of a realisable map is realisable.** -/
theorem ptrL_realisable (hA : A.Realisable A 1)
    {E : Matrix (strType q [false, true] × X) (strType q [false, true] × X) ℂ}
    (hE : ((Ls [false, true]).tensor A).Realisable ((Ls [false, true]).tensor A) E) : A.Realisable A (Codes.ptrL E) := by
  have hK := cupBesideL_realisable M conj keep positive hA
  have h := (hK.comp ((legString_wire (M := M) C positive [false, true]).tensor hE)).comp (hK.adjoint C conj keep)
  rw [ptrL_eq_cup, Matrix.mul_assoc]
  exact h

end Legs

/-! ### At the family of Lemma 15.67(a) -/

section Family

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  (lxfer : LocalToFine D period M.X hl hr)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc) (hper : 2 < period)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Fp" => jointFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)

set_option quotPrecheck false in
set_option hygiene false in
local notation "Cr" => (bundlePlacement M xfer roots conj keep positive d hpc lxfer hper).familyRanges
  xfer roots C conj keep

local notation "Ls" => KindCharts.legString (shoreKindCharts M)


end Family

end SymPlGH.Paper.Section15Steps
