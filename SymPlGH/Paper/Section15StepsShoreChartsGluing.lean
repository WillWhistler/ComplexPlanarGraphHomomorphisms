module

public import SymPlGH.Paper.Section15StepsShoreChartsCorner
public import SymPlGH.Paper.Section15StepsStringPassages

/-!
# Section 15.11: the gluing maps of (7f) at the charts of the shores

The gluing map `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` of (7f) and its pieces are realisable maps between
the wires of Part D read at the shores:

* `coordRelabel e`: the matrix of a bijection of coordinates; the regroupings of strings of wires are of this form;
* `Realisable.unitLeft`, `Realisable.unitLeft_symm`, `Realisable.unitRight_symm`: the empty wire beside a wire;
* `legString_split_realisable`, `legString_join_realisable`: the string `S T` of legs is the string `S` beside the
  string `T`;
* `legCopyRight_realisable`, `legCopyLeft_realisable`: the product of a leg with the leg `A = L_0`;
* `thetaContract_realisable`: the multiplication of the last letter of `S` and of the first letter of `S'` by the
  two letters of the transfer wire;
* `listConcat_realisable`: the concatenation `(𝒩 ⊗ X) ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ (X ⊗ Y)` over a carrier whose passage of
  the right outer code is a member;
* `strTransferCarrier_pass_mem`, `gluing_realisable`: the gluing map `Θ_{S,S'}`;
* `strCarrier_pass_mem_side`: the passage of either coarse label wire through a string of legs;
* `listPoint_realisable`, `listPlaceIns_realisable`, `listPlaceIns_adjoint_realisable`: the place `p` as a state of
  the list wire, and its insertion beside a wire and the adjoint.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces Word
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

/-! ### Bijections of coordinates -/

section Relabel

variable {X Y Z W X' Y' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y']

/-- **The matrix of a bijection of coordinates** `e : Y ≃ X`, from `X` to `Y`: its entry at `(y, x)` is `1` when
`e y = x`. -/
def coordRelabel (e : Y ≃ X) : Matrix Y X ℂ := (1 : Matrix X X ℂ).submatrix e id

theorem coordRelabel_apply (e : Y ≃ X) (y : Y) (x : X) : coordRelabel e y x = if e y = x then 1 else 0 := by
  simp only [coordRelabel, Matrix.submatrix_apply, Matrix.one_apply, id]

theorem coordRelabel_refl : coordRelabel (Equiv.refl X) = 1 := by
  ext a b
  by_cases h : a = b <;> simp [coordRelabel_apply, Matrix.one_apply, h]

theorem coordRelabel_mul (e : Y ≃ X) (A : Matrix X Z ℂ) : coordRelabel e * A = A.submatrix e id := by
  ext y z
  simp [Matrix.mul_apply, coordRelabel_apply]

theorem mul_coordRelabel (A : Matrix Z Y ℂ) (e : Y ≃ X) : A * coordRelabel e = A.submatrix id e.symm := by
  ext z x
  simp only [Matrix.mul_apply, coordRelabel_apply, mul_ite, mul_one, mul_zero, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (e.symm x) (fun y _ hy => if_neg (fun h => hy (by rw [← h, Equiv.symm_apply_apply])))
    (by simp)]
  simp

theorem coordRelabel_mul_coordRelabel (e : Z ≃ Y) (e' : Y ≃ X) :
    coordRelabel e * coordRelabel e' = coordRelabel (e.trans e') := by
  rw [coordRelabel_mul]
  ext z x
  simp only [Matrix.submatrix_apply, coordRelabel_apply, id, Equiv.trans_apply]
  all_goals (by_cases h : e' (e z) = x <;> simp [h])

theorem coordRelabel_mul_coordRelabel_assoc (e : Z ≃ Y) (e' : Y ≃ X) (A : Matrix X W ℂ) :
    coordRelabel e * (coordRelabel e' * A) = coordRelabel (e.trans e') * A := by
  rw [← Matrix.mul_assoc, coordRelabel_mul_coordRelabel]

theorem coordRelabel_kron (e : Y ≃ X) (e' : Y' ≃ X') :
    coordRelabel e ⊗ₖ coordRelabel e' = coordRelabel (e.prodCongr e') := by
  ext ⟨y, y'⟩ ⟨x, x'⟩
  simp only [Matrix.kroneckerMap_apply, coordRelabel_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
  by_cases h : e y = x <;> by_cases h' : e' y' = x' <;> simp [h, h']

theorem one_kron_coordRelabel (e : Y ≃ X) :
    (1 : Matrix Z Z ℂ) ⊗ₖ coordRelabel e = coordRelabel ((Equiv.refl Z).prodCongr e) := by
  rw [← coordRelabel_kron, coordRelabel_refl]

theorem coordRelabel_kron_one (e : Y ≃ X) :
    coordRelabel e ⊗ₖ (1 : Matrix Z Z ℂ) = coordRelabel (e.prodCongr (Equiv.refl Z)) := by
  rw [← coordRelabel_kron, coordRelabel_refl]

theorem coordRelabel_congr {e e' : Y ≃ X} (h : ∀ y, e y = e' y) : coordRelabel e = coordRelabel e' := by
  rw [Equiv.ext h]

end Relabel

/-! ### Regroupings of strings of wires -/

section Generic

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {X Y Z : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

namespace WordChart

variable {A : WordChart R X} {B : WordChart R Y} {C : WordChart R Z}

theorem Realisable.of_eq {f g : Matrix Y X ℂ} (hf : A.Realisable B f) (h : f = g) : A.Realisable B g := h ▸ hf

/-- **The regrouping `(A B) C → A (B C)`**, as the matrix of a bijection. -/
theorem Realisable.assocR (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hC : C.Realisable C 1) :
    ((A.tensor B).tensor C).Realisable (A.tensor (B.tensor C)) (coordRelabel (Equiv.prodAssoc X Y Z).symm) :=
  Realisable.assoc hA hB hC

/-- **The regrouping `A (B C) → (A B) C`**, as the matrix of a bijection. -/
theorem Realisable.assocL (hA : A.Realisable A 1) (hB : B.Realisable B 1) (hC : C.Realisable C 1) :
    (A.tensor (B.tensor C)).Realisable ((A.tensor B).tensor C) (coordRelabel (Equiv.prodAssoc X Y Z)) :=
  Realisable.assoc_symm hA hB hC

/-- **A wire is the empty wire beside it**: `A → ∅ A`. -/
theorem Realisable.unitLeft (hA : A.Realisable A 1) :
    A.Realisable ((emptyWord (R := R)).tensor A) (coordRelabel (Equiv.punitProd X)) := by
  have h := R.currentCodeMapBank_recastCuts hA rfl (Nat.zero_add A.k)
    (u' := A.side) (v' := ((emptyWord (R := R)).tensor A).side)
    (p' := A.current) (q' := ((emptyWord (R := R)).tensor A).current)
    rfl (by simp [WordChart.tensor, emptyWord]) rfl (by simp [WordChart.tensor, emptyWord])
    (Equiv.refl _) (Equiv.punitProd X) (A' := A.chart) (B' := ((emptyWord (R := R)).tensor A).chart)
    (by ext; rfl)
    (by
      ext w ⟨u, x⟩
      simp only [WordChart.tensor, emptyWord, Matrix.of_apply, one_mul]
      rw [Matrix.submatrix_apply]
      congr 1
      funext j
      exact congrArg w (Fin.ext (by first | rfl | (simp; done) | (simp; rfl) | (simp [Fin.val_cast]; done))))
  exact h

/-- **The empty wire beside a wire is the wire**: `∅ A → A`. -/
theorem Realisable.unitLeft_symm (hA : A.Realisable A 1) :
    ((emptyWord (R := R)).tensor A).Realisable A (coordRelabel (Equiv.punitProd X).symm) := by
  have h := R.currentCodeMapBank_recastCuts hA (Nat.zero_add A.k) rfl
    (u' := ((emptyWord (R := R)).tensor A).side) (v' := A.side)
    (p' := ((emptyWord (R := R)).tensor A).current) (q' := A.current)
    (by simp [WordChart.tensor, emptyWord]) rfl (by simp [WordChart.tensor, emptyWord]) rfl
    (Equiv.punitProd X) (Equiv.refl _) (A' := ((emptyWord (R := R)).tensor A).chart) (B' := A.chart)
    (by
      ext w ⟨u, x⟩
      simp only [WordChart.tensor, emptyWord, Matrix.of_apply, one_mul]
      rw [Matrix.submatrix_apply]
      congr 1
      funext j
      exact congrArg w (Fin.ext (by first | rfl | (simp; done) | (simp; rfl) | (simp [Fin.val_cast]; done))))
    (by ext; rfl)
  unfold WordChart.Realisable
  convert h using 1
  try (ext x ⟨u, x'⟩; simp [coordRelabel_apply, Matrix.one_apply, eq_comm])

/-- **A wire beside the empty wire is the wire**: `A ∅ → A`. -/
theorem Realisable.unitRight_symm (hA : A.Realisable A 1) :
    (A.tensor (emptyWord (R := R))).Realisable A (coordRelabel (Equiv.prodPUnit X).symm) := by
  have h := R.currentCodeMapBank_recastCuts hA (Nat.add_zero A.k) rfl
    (u' := (A.tensor (emptyWord (R := R))).side) (v' := A.side)
    (p' := (A.tensor (emptyWord (R := R))).current) (q' := A.current)
    (by simp [WordChart.tensor, emptyWord]) rfl (by simp [WordChart.tensor, emptyWord]) rfl
    (Equiv.prodPUnit X) (Equiv.refl _) (A' := (A.tensor (emptyWord (R := R))).chart) (B' := A.chart)
    (by
      ext w ⟨x, u⟩
      simp only [WordChart.tensor, emptyWord, Matrix.of_apply, mul_one]
      congr 1)
    (by ext; rfl)
  unfold WordChart.Realisable
  convert h using 1
  try (ext x ⟨x', u⟩; simp [coordRelabel_apply, Matrix.one_apply, eq_comm])

/-- The identity of two wires side by side. -/
theorem Realisable.tensor_one (hA : A.Realisable A 1) (hB : B.Realisable B 1) :
    (A.tensor B).Realisable (A.tensor B) 1 :=
  (hA.tensor hB).of_eq Matrix.one_kronecker_one

end WordChart

end Generic

/-! ### Strings of legs at the shores -/

section Shores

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

open WordChart

/-- **The string `S T` of legs is the string `S` beside the string `T`.** -/
theorem legString_split_realisable (positive : 0 < q) :
    ∀ S' T : List Bool, ((shoreKindCharts M).legString (S' ++ T)).Realisable
      (((shoreKindCharts M).legString S').tensor ((shoreKindCharts M).legString T))
      (coordRelabel (strAppendEquiv (q := q) S' T).symm)
  | [], T => (legString_wire (M := M) C positive T).unitLeft
  | b :: S', T => by
    have h1 := (legWord_wire (M := M) C positive b).tensor (legString_split_realisable positive S' T)
    have h2 := Realisable.assocL (legWord_wire (M := M) C positive b) (legString_wire (M := M) C positive S')
      (legString_wire (M := M) C positive T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- **The string `S` beside the string `T` is the string `S T`.** -/
theorem legString_join_realisable (positive : 0 < q) :
    ∀ S' T : List Bool, (((shoreKindCharts M).legString S').tensor ((shoreKindCharts M).legString T)).Realisable
      ((shoreKindCharts M).legString (S' ++ T)) (coordRelabel (strAppendEquiv (q := q) S' T))
  | [], T => (legString_wire (M := M) C positive T).unitLeft_symm
  | b :: S', T => by
    have h1 := Realisable.assocR (legWord_wire (M := M) C positive b) (legString_wire (M := M) C positive S')
      (legString_wire (M := M) C positive T)
    have h2 := (legWord_wire (M := M) C positive b).tensor (legString_join_realisable positive S' T)
    refine (h1.comp h2).of_eq ?_
    rw [one_kron_coordRelabel, coordRelabel_mul_coordRelabel]
    exact coordRelabel_congr fun _ => rfl

/-- The string of one leg `b` is the leg. -/
def singleEquiv (b : Bool) : strType q [b] ≃ Fin q := Equiv.prodPUnit (Fin q)

@[simp] theorem singleEquiv_symm_fst (b : Bool) (u : Fin q) : ((singleEquiv b).symm u : strType q [b]).1 = u := rfl

@[simp] theorem strType_cons_eq_iff (b : Bool) (T : List Bool) (a a' : Fin q) (t t' : strType q T) :
    (((a, t) : strType q (b :: T)) = (a', t')) ↔ a = a' ∧ t = t' :=
  ⟨fun h => Prod.mk.inj h, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

/-- **The string of one leg is the leg.** -/
theorem singleString_leg_realisable (positive : 0 < q) (b : Bool) :
    ((shoreKindCharts M).legString [b]).Realisable ((shoreKindCharts M).legWord b)
      (coordRelabel (singleEquiv (q := q) b).symm) :=
  (legWord_wire (M := M) C positive b).unitRight_symm

/-- **The leg is the string of that one leg.** -/
theorem leg_singleString_realisable (positive : 0 < q) (b : Bool) :
    ((shoreKindCharts M).legWord b).Realisable ((shoreKindCharts M).legString [b])
      (coordRelabel (singleEquiv (q := q) b)) :=
  (toSingleString_realisable M positive b).of_eq (by
    ext ⟨x, u⟩ y
    simp only [toSingleString, Matrix.of_apply, coordRelabel_apply]
    rfl)

/-- The bijection `S ⊗ V ≅ S b` of the string `S b` with its last letter apart. -/
def lastLetterEquiv (S' : List Bool) (b : Bool) : strType q S' × Fin q ≃ strType q (S' ++ [b]) :=
  ((Equiv.refl _).prodCongr (singleEquiv b).symm).trans (strAppendEquiv S' [b]).symm

/-- **The string `S b` is the string `S` beside the leg `b`.** -/
theorem lastLetter_split_realisable (positive : 0 < q) (S' : List Bool) (b : Bool) :
    ((shoreKindCharts M).legString (S' ++ [b])).Realisable
      (((shoreKindCharts M).legString S').tensor ((shoreKindCharts M).legWord b))
      (coordRelabel (lastLetterEquiv (q := q) S' b)) := by
  have h := (legString_split_realisable M positive S' [b]).comp
    ((legString_wire (M := M) C positive S').tensor (singleString_leg_realisable M positive b))
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b).symm, coordRelabel_mul_coordRelabel]
  rfl

/-- **The string `S` beside the leg `b` is the string `S b`.** -/
theorem lastLetter_join_realisable (positive : 0 < q) (S' : List Bool) (b : Bool) :
    (((shoreKindCharts M).legString S').tensor ((shoreKindCharts M).legWord b)).Realisable
      ((shoreKindCharts M).legString (S' ++ [b])) (coordRelabel (lastLetterEquiv (q := q) S' b).symm) := by
  have h := ((legString_wire (M := M) C positive S').tensor (leg_singleString_realisable M positive b)).comp
    (legString_join_realisable M positive S' [b])
  refine h.of_eq ?_
  rw [one_kron_coordRelabel (singleEquiv (q := q) b), coordRelabel_mul_coordRelabel]
  exact coordRelabel_congr fun _ => rfl

/-! ### The products with the leg `A` -/

/-- **The identity of the leg `A = L_0` is a member.** -/
theorem legAWord_wire (Cy : FramedCyclicPresentation D period) (positive : 0 < q) :
    (legAWord D period).Realisable (legAWord D period) 1 :=
  leg_wire Cy positive 0

/-- **The product of a leg with the leg `A` on its right is realisable**: `V A → V` (and `Vᵛ A → Vᵛ`). -/
theorem legCopyRight_realisable (positive : 0 < q) (b : Bool) :
    (((shoreKindCharts M).legWord b).tensor (legAWord D period)).Realisable ((shoreKindCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact leftCopy_mem D period C positive (period - 1) 0 (period - 1) (Nat.add_zero _)
  · exact leftCopy_mem D period C positive 1 0 1 (Nat.add_zero _)

/-- **The product of a leg with the leg `A` on its left is realisable**: `A V → V` (and `A Vᵛ → Vᵛ`). -/
theorem legCopyLeft_realisable (positive : 0 < q) (b : Bool) :
    ((legAWord D period).tensor ((shoreKindCharts M).legWord b)).Realisable ((shoreKindCharts M).legWord b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact leftCopy_mem D period C positive 0 (period - 1) (period - 1) (Nat.zero_add _)
  · exact leftCopy_mem D period C positive 0 1 1 (Nat.zero_add _)

/-- The string `b T` is the leg `b` beside the string `T`. -/
def consEquiv (b : Bool) (T : List Bool) : Fin q × strType q T ≃ strType q (b :: T) := Equiv.refl _

@[simp] theorem consEquiv_apply (b : Bool) (T : List Bool) (a : Fin q) (t : strType q T) :
    consEquiv b T (a, t) = ((a, t) : strType q (b :: T)) := rfl

@[simp] theorem consEquiv_symm_fst (b : Bool) (T : List Bool) (t : strType q (b :: T)) :
    ((consEquiv b T).symm t).1 = t.1 := rfl

@[simp] theorem consEquiv_symm_snd (b : Bool) (T : List Bool) (t : strType q (b :: T)) :
    ((consEquiv b T).symm t).2 = t.2 := rfl

theorem strType_cons_ext_iff (b : Bool) (T : List Bool) (t t' : strType q (b :: T)) :
    t = t' ↔ t.1 = t'.1 ∧ t.2 = t'.2 := Prod.ext_iff

@[simp] theorem consEquiv_symm_apply (b : Bool) (T : List Bool) (a : Fin q) (t : strType q T) :
    (consEquiv b T).symm ((a, t) : strType q (b :: T)) = (a, t) := rfl

/-- **The string `b T` is the leg `b` beside the string `T`**, as a relabelling of coordinates. -/
theorem cons_split_realisable (positive : 0 < q) (b : Bool) (T : List Bool) :
    ((shoreKindCharts M).legString (b :: T)).Realisable
      (((shoreKindCharts M).legWord b).tensor ((shoreKindCharts M).legString T))
      (coordRelabel (consEquiv (q := q) b T)) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
    (legString_wire (M := M) C positive (b :: T)) rfl rfl rfl rfl rfl rfl (Equiv.refl _) (consEquiv b T)
    (by ext; rfl) (by ext; rfl)

/-- **The leg `b` beside the string `T` is the string `b T`**, as a relabelling of coordinates. -/
theorem cons_join_realisable (positive : 0 < q) (b : Bool) (T : List Bool) :
    (((shoreKindCharts M).legWord b).tensor ((shoreKindCharts M).legString T)).Realisable
      ((shoreKindCharts M).legString (b :: T)) (coordRelabel (consEquiv (q := q) b T).symm) :=
  (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
    (legString_wire (M := M) C positive (b :: T)) rfl rfl rfl rfl rfl rfl (consEquiv b T) (Equiv.refl _)
    (by ext; rfl) (by ext; rfl)

/-! ### The multiplications by the letters of the transfer wire -/

/-- **The multiplication of the last letter of `S` and of the first letter of `S'` by the two letters of the transfer
wire is realisable**: from `(S ⊗ (A ⊗ A)) ⊗ S'` to the string `S S'`. -/
theorem thetaContract_realisable (positive : 0 < q) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool) :
    ((((shoreKindCharts M).legString (S₀ ++ [b])).tensor ((legAWord D period).tensor (legAWord D period))).tensor
        ((shoreKindCharts M).legString (b' :: S₁))).Realisable
      ((shoreKindCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))) (Corner.thetaContract (q := q) S₀ b b' S₁) := by
  have wS0 := legString_wire (M := M) C positive S₀
  have wS1 := legString_wire (M := M) C positive S₁
  have wb := legWord_wire (M := M) C positive b
  have wb' := legWord_wire (M := M) C positive b'
  have wA := legAWord_wire (D := D) C positive
  have wAA := wA.tensor_one wA
  have wT' := legString_wire (M := M) C positive (b' :: S₁)
  have wbA := wb.tensor_one wA
  have wSbA := wS0.tensor_one wbA
  have m1 := ((lastLetter_split_realisable M positive S₀ b).tensor wAA).tensor wT'
  have r1 := (Realisable.assocR wS0 wb wAA).tensor wT'
  have r2 := (wS0.tensor (Realisable.assocL wb wA wA)).tensor wT'
  have r3 := (Realisable.assocL wS0 wbA wA).tensor wT'
  have wb'S1 := wb'.tensor_one wS1
  have k1 := (wSbA.tensor_one wA).tensor (cons_split_realisable M positive b' S₁)
  have r4 := Realisable.assocR wSbA wA wb'S1
  have r5 := wSbA.tensor (Realisable.assocL wA wb' wS1)
  have c := (wS0.tensor (legCopyRight_realisable M positive b)).tensor
    ((legCopyLeft_realisable M positive b').tensor wS1)
  have k2 := (wS0.tensor_one wb).tensor (cons_join_realisable M positive b' S₁)
  have j1 := (lastLetter_join_realisable M positive S₀ b).tensor wT'
  have j2 := legString_join_realisable M positive (S₀ ++ [b]) (b' :: S₁)
  refine ((((((((((m1.comp r1).comp r2).comp r3).comp k1).comp r4).comp r5).comp c).comp k2).comp j1).comp
    j2).of_eq ?_
  simp only [one_kron_coordRelabel, coordRelabel_kron_one, coordRelabel_kron, Matrix.mul_assoc,
    coordRelabel_mul_coordRelabel, coordRelabel_mul_coordRelabel_assoc]
  rw [coordRelabel_mul, mul_coordRelabel]
  ext y x
  obtain ⟨⟨t, t₂⟩, rfl⟩ := (strAppendEquiv (q := q) (S₀ ++ [b]) (b' :: S₁)).symm.surjective y
  obtain ⟨⟨s₀, v⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t
  obtain ⟨⟨t', a₁, a₂⟩, x₂⟩ := x
  obtain ⟨⟨s₀', vb⟩, rfl⟩ := (lastLetterEquiv (q := q) S₀ b).surjective t'
  simp only [Matrix.submatrix_apply, Corner.thetaContract, Matrix.of_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Equiv.refl_symm, Prod.map, id]
  simp [Prod.map, lastLetterEquiv, apply_ite star, Matrix.one_apply, Matrix.kroneckerMap_apply,
    coordinateCopy, Matrix.conjTranspose_apply, strType_cons_ext_iff]
  by_cases h0 : s₀ = s₀' <;> by_cases h1 : v = vb <;> by_cases h2 : t₂.1 = x₂.1 <;> by_cases h3 : t₂.2 = x₂.2 <;>
    by_cases h4 : a₁ = v <;> by_cases h5 : a₂ = t₂.1 <;> simp_all <;> (try intro) <;> simp_all [eq_comm]

/-! ### The concatenation of strings with lists adjoined -/

include xfer roots conj keep in
/-- **The concatenation `(𝒩 ⊗ X) ⊗ (𝒩 ⊗ Y) → 𝒩 ⊗ (X ⊗ Y)` is realisable** over a carrier `Pc` of `X` whose passage
of the right outer code is a member: the list of the second factor passes `X` to the left and the lists multiply. -/
theorem listConcat_realisable (positive : 0 < q) (N : ℕ) {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (Pc : (shoreFamily M).Carrier X)
    (H : WordChart (FramedCyclicPresentation.localPalette D period) X)
    (E : WordChart (FramedCyclicPresentation.localPalette D period) Y)
    (hH : H.Realisable H 1) (hE : E.Realisable E 1)
    (pass : Pc.pass true ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period true)) H.side) (Fin.append H.side (shores (outerCodeWord D period true)))
      (Fin.append (currents (outerCodeWord D period true)) H.current)
      (Fin.append H.current (currents (outerCodeWord D period true)))
      (orderedProductChart (outerCodeChart S.charts true) H.chart)
      (orderedProductChart H.chart (outerCodeChart S.charts true))) :
    ((((shoreKindCharts M).listChart (listR (N + 1))).tensor H).tensor
        (((shoreKindCharts M).listChart (listR (N + 1))).tensor E)).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor (H.tensor E)) (Corner.listConcat M (N + 1) Pc) := by
  have hP : (((shoreKindCharts M).listChart (listR (N + 1))).tensor H).Realisable
      (H.tensor ((shoreKindCharts M).listChart (listR (N + 1))))
      ((shoreFamily M).framePassage Pc (listR (N + 1))) := by
    rw [← cableListChart_eq M (listR (N + 1))]
    exact list_framePassage_mem M xfer N Pc H.iso hH pass
  have hPa := hP.adjoint C conj keep
  have hm : (((shoreKindCharts M).listChart (listR (N + 1))).tensor
      ((shoreKindCharts M).listChart (listR (N + 1)))).Realisable ((shoreKindCharts M).listChart (listR (N + 1)))
      ((shoreFamily M).frameMul (listR (N + 1))) := by
    rw [← cableListChart_eq M (listR (N + 1))]
    exact list_mul_mem M xfer roots N
  have wL := listChart_wire (M := M) xfer positive (listR (N + 1))
  have wHE := hH.tensor_one hE
  have s1 := Realisable.assocR wL hH (wL.tensor_one hE)
  have s2 := wL.tensor (Realisable.assocL hH wL hE)
  have s3 := wL.tensor (hPa.tensor hE)
  have s4 := wL.tensor (Realisable.assocR wL hH hE)
  have s5 := Realisable.assocL wL wL wHE
  have s6 := hm.tensor wHE
  refine (((((s1.comp s2).comp s3).comp s4).comp s5).comp s6).of_eq ?_
  ext ⟨z₁, z₂, z₃⟩ ⟨⟨w₁, w₂⟩, w₃, w₄⟩
  simp only [Corner.listConcat, Matrix.of_apply, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
    Equiv.prodAssoc_symm_apply, Equiv.refl_apply, Prod.map_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const_zero, Equiv.apply_eq_iff_eq_symm_apply, Prod.mk.injEq]
  simp only [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, ite_mul, mul_one,
    mul_zero, Finset.sum_const_zero, Finset.sum_ite_irrel]
  done

/-! ### The gluing maps -/

include xfer in
/-- **The passage of the right outer code through `S ⊗ A ⊗ A` is a member**, at the charts of the shores. -/
theorem strTransferCarrier_pass_mem (positive : 0 < q) (T : List Bool) :
    (((shoreKindCharts M).strCarrier T).tensor (M.AL.tensor M.AL)).pass true ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period true))
          (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).side)
        (Fin.append (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).side
          (shores (outerCodeWord D period true)))
        (Fin.append (currents (outerCodeWord D period true))
          (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).current)
        (Fin.append (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).current
          (currents (outerCodeWord D period true)))
        (orderedProductChart (outerCodeChart S.charts true)
          (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).chart)
        (orderedProductChart
          (((shoreKindCharts M).legString T).tensor ((legAWord D period).tensor (legAWord D period))).chart
          (outerCodeChart S.charts true)) := by
  rw [CodeFamily.Carrier.tensor_pass]
  have pAA := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts true) (leg_iso D period 0) (leg_iso D period 0) (legAL_pass_mem M xfer)
    (legAL_pass_mem M xfer) (leg_wire C positive 0) (leg_wire C positive 0)
  have wAA := (legAWord_wire (D := D) C positive).tensor_one (legAWord_wire (D := D) C positive)
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
    (outerCodeChart_iso S.charts true) ((shoreKindCharts M).legString T).iso
    ((legAWord D period).tensor (legAWord D period)).iso
    (strCarrier_pass_mem M xfer C positive T) pAA (legString_wire (M := M) C positive T) wAA

include xfer roots conj keep in
/-- **The gluing map `Θ_{S,S'} : S^p ⊗_𝒩 𝒥 ⊗_𝒩 S'^p → (S S')^p` is realisable** (7f), at the charts of the
shores. -/
theorem gluing_realisable (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) (S₀ : List Bool) (b b' : Bool)
    (S₁ : List Bool) :
    (((((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString (S₀ ++ [b]))).tensor
          (((shoreKindCharts M).listChart (listR (N + 1))).tensor
            ((legAWord D period).tensor (legAWord D period)))).tensor
        (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString (b' :: S₁)))).Realisable
      (((shoreKindCharts M).listChart (listR (N + 1))).tensor ((shoreKindCharts M).legString ((S₀ ++ [b]) ++ (b' :: S₁))))
      (Corner.gluing M (N + 1) r S₀ b b' S₁) := by
  have wL := listChart_wire (M := M) xfer positive (listR (N + 1))
  have wS := legString_wire (M := M) C positive (S₀ ++ [b])
  have wS' := legString_wire (M := M) C positive (b' :: S₁)
  have wA := legAWord_wire (D := D) C positive
  have wAA := wA.tensor_one wA
  have g1 := ((returning_realisable M xfer roots conj keep C positive N r (S₀ ++ [b])).tensor
    (transferProj_realisable M xfer roots conj keep positive N r)).tensor
    (returning_realisable M xfer roots conj keep C positive N r (b' :: S₁))
  have g2 := (listConcat_realisable M xfer roots conj keep positive N ((shoreKindCharts M).strCarrier (S₀ ++ [b]))
    ((shoreKindCharts M).legString (S₀ ++ [b])) ((legAWord D period).tensor (legAWord D period)) wS wAA
    (strCarrier_pass_mem M xfer C positive (S₀ ++ [b]))).tensor (wL.tensor_one wS')
  have g3 := listConcat_realisable M xfer roots conj keep positive N
    (((shoreKindCharts M).strCarrier (S₀ ++ [b])).tensor (M.AL.tensor M.AL))
    (((shoreKindCharts M).legString (S₀ ++ [b])).tensor ((legAWord D period).tensor (legAWord D period)))
    ((shoreKindCharts M).legString (b' :: S₁)) (wS.tensor_one wAA) wS'
    (strTransferCarrier_pass_mem M xfer positive (S₀ ++ [b]))
  have g4 := wL.tensor (thetaContract_realisable M positive S₀ b b' S₁)
  have g5 := returning_realisable M xfer roots conj keep C positive N r ((S₀ ++ [b]) ++ (b' :: S₁))
  exact g1.comp (g2.comp (g3.comp (g4.comp g5)))

/-! ### The passages of both coarse label wires through a string of legs -/

include xfer in
/-- **The passage of the coarse label wire `s` through a string of legs is a member**, letter by letter, at the
charts of the shores (for the classes of rows, `s = false`, and of columns, `s = true`). -/
theorem strCarrier_pass_mem_side (Cy : FramedCyclicPresentation D period) (positive : 0 < q) (s : Bool) :
    ∀ T : List Bool, ((shoreKindCharts M).strCarrier T).pass s ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legString T).side)
        (Fin.append ((shoreKindCharts M).legString T).side (shores (outerCodeWord D period s)))
        (Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legString T).current)
        (Fin.append ((shoreKindCharts M).legString T).current (currents (outerCodeWord D period s)))
        (orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legString T).chart)
        (orderedProductChart ((shoreKindCharts M).legString T).chart (outerCodeChart S.charts s))
  | [] => by
    have h := outerCode_wire xfer S.charts s
    have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h (Nat.add_zero _)
      (Nat.zero_add _)
      (u' := Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legString []).side)
      (v' := Fin.append ((shoreKindCharts M).legString []).side (shores (outerCodeWord D period s)))
      (p' := Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legString []).current)
      (q' := Fin.append ((shoreKindCharts M).legString []).current (currents (outerCodeWord D period s)))
      (by funext i; simp [KindCharts.legString, emptyWord, Fin.append_right_nil])
      (by funext i; simp [KindCharts.legString, emptyWord, Fin.append_left_nil])
      (by funext i; simp [KindCharts.legString, emptyWord, Fin.append_right_nil])
      (by funext i; simp [KindCharts.legString, emptyWord, Fin.append_left_nil])
      (Equiv.prodPUnit _) (Equiv.punitProd _)
      (A' := orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legString []).chart)
      (B' := orderedProductChart ((shoreKindCharts M).legString []).chart (outerCodeChart S.charts s))
      (by
        ext w ⟨x, u⟩
        change outerCodeChart S.charts s (w ∘ Fin.cast _) x =
          outerCodeChart S.charts s (fun i => w (Fin.castAdd 0 i)) x * 1
        rw [mul_one]; rfl)
      (by
        ext w ⟨u, x⟩
        change outerCodeChart S.charts s (w ∘ Fin.cast _) x =
          1 * outerCodeChart S.charts s (fun j => w (Fin.natAdd 0 j)) x
        rw [one_mul]
        congr 1
        funext j
        exact congrArg w (Fin.ext (by first | rfl | (simp; done) | (simp; rfl) | (simp [Fin.val_cast]; done))))
    have e : ((shoreKindCharts M).strCarrier []).pass s =
        (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ).submatrix (Equiv.punitProd _)
          (Equiv.prodPUnit _) := by
      ext ⟨u, x⟩ ⟨x', u'⟩
      change (1 : Matrix ((shoreFamily M).X s × Unit) ((shoreFamily M).X s × Unit) ℂ) (x, u) (x', u') =
        (1 : Matrix ((shoreFamily M).X s) ((shoreFamily M).X s) ℂ) x x'
      obtain rfl : u = u' := Subsingleton.elim (α := Unit) _ _
      by_cases h : x = x'
      · subst h; simp
      · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
    rw [e]
    exact h2
  | b :: T => by
    rw [KindCharts.strCarrier, CodeFamily.Carrier.tensor_pass]
    have hleg : ((shoreKindCharts M).legCarrier b).pass s ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
          (Fin.append (shores (outerCodeWord D period s)) ((shoreKindCharts M).legWord b).side)
          (Fin.append ((shoreKindCharts M).legWord b).side (shores (outerCodeWord D period s)))
          (Fin.append (currents (outerCodeWord D period s)) ((shoreKindCharts M).legWord b).current)
          (Fin.append ((shoreKindCharts M).legWord b).current (currents (outerCodeWord D period s)))
          (orderedProductChart (outerCodeChart S.charts s) ((shoreKindCharts M).legWord b).chart)
          (orderedProductChart ((shoreKindCharts M).legWord b).chart (outerCodeChart S.charts s)) := by
      cases b
      · exact ChargedBase.pass_mem xfer ⟨false, period - 1, M.Lv, leftLv_eq M⟩ s
      · exact ChargedBase.pass_mem xfer ⟨false, 1, M.L1, leftL1_eq M⟩ s
    exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_successiveCarrierPassage
      (outerCodeChart_iso S.charts s) ((shoreKindCharts M).legWord b).iso ((shoreKindCharts M).legString T).iso
      hleg (strCarrier_pass_mem_side Cy positive s T) (legWord_wire (M := M) Cy positive b)
      (legString_wire (M := M) Cy positive T)

/-! ### The place inserted beside a wire -/

/-- **The insertion of the place `p = γ_𝔯(e_{csup})` beside a wire**: `x ↦ p ⊗ x`, from `X` to `𝒩 ⊗ X`. -/
def listPlaceIns (N : ℕ) (r : Fin (N + 1)) (X : Type) [DecidableEq X] :
    Matrix (CodeFamily.Tup (shoreFamily M) (listR (N + 1)) × X) X ℂ :=
  Matrix.of fun z x => placeOne (shoreFamily M) (listR (N + 1)) r S.charts.right.referenceClass z.1 *
    if z.2 = x then 1 else 0

include xfer roots in
/-- **The place is realisable as a state of the list wire**, from the empty wire. -/
theorem listPoint_realisable (N : ℕ) (r : Fin (N + 1)) :
    (emptyWord (R := FramedCyclicPresentation.localPalette D period)).Realisable
      ((shoreKindCharts M).listChart (listR (N + 1)))
      (Matrix.of fun z (_ : Unit) => placeOne (shoreFamily M) (listR (N + 1)) r S.charts.right.referenceClass z) := by
  have h := list_point_mem M xfer roots N r
  rw [← cableListChart_eq M (listR (N + 1))]
  have h2 := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h rfl rfl
    (u' := (emptyWord (R := FramedCyclicPresentation.localPalette D period)).side)
    (p' := (emptyWord (R := FramedCyclicPresentation.localPalette D period)).current)
    (v' := (cableListChart M (listR (N + 1))).side) (q' := (cableListChart M (listR (N + 1))).current)
    (funext fun i => i.elim0) rfl (funext fun i => i.elim0) rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (emptyWord (R := FramedCyclicPresentation.localPalette D period)).chart)
    (B' := (cableListChart M (listR (N + 1))).chart) (by ext; rfl) (by ext; rfl)
  exact h2

include xfer roots in
/-- **The insertion of the place beside a wire is realisable**, from `X` to `𝒩 ⊗ X`. -/
theorem listPlaceIns_realisable (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) {X : Type} [Fintype X] [DecidableEq X]
    (H : WordChart (FramedCyclicPresentation.localPalette D period) X) (hH : H.Realisable H 1) :
    H.Realisable (((shoreKindCharts M).listChart (listR (N + 1))).tensor H) (listPlaceIns M N r X) := by
  refine (hH.unitLeft.comp ((listPoint_realisable M xfer roots N r).tensor hH)).of_eq ?_
  ext ⟨z, x⟩ x'
  simp [listPlaceIns, Matrix.mul_apply, coordRelabel_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]

include xfer roots conj keep in
/-- **The removal of the place beside a wire is realisable**: the adjoint of the insertion, from `𝒩 ⊗ X` to `X`. -/
theorem listPlaceIns_adjoint_realisable (positive : 0 < q) (N : ℕ) (r : Fin (N + 1)) {X : Type} [Fintype X]
    [DecidableEq X] (H : WordChart (FramedCyclicPresentation.localPalette D period) X) (hH : H.Realisable H 1) :
    (((shoreKindCharts M).listChart (listR (N + 1))).tensor H).Realisable H (listPlaceIns M N r X)ᴴ :=
  (listPlaceIns_realisable M xfer roots positive N r H hH).adjoint C conj keep

end Shores

end SymPlGH.Paper.Section15Steps
