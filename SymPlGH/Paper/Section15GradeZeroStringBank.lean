module

public import SymPlGH.Paper.Section15StepsLiftsLaws
public import SymPlGH.Paper.Section15GradeZeroRealisableActual
public import SymPlGH.Paper.Section15GradeZeroOnes
public import SymPlGH.Paper.Section15GradeZeroKeeps
public import SymPlGH.Paper.Section15GradeZeroNeutralBank
public import SymPlGH.Paper.Section15StepsHostChannel
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Evaluation.Odd.Record.OuterCodeLocal

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30 and Lemma 15.43: the parts of grade zero of strings and of juxtapositions in the local palette

At the matrices `M` of the shores, with a fine code datum `d` and the transfer of the bank of the fine
palette to the local palette:

* `stringLen_append`, `stringWord_append`, `stringChart_append`: the word and the chart of a juxtaposition
  of two strings are those of the two strings side by side, read through `stringAppendEquiv`.
* `stringRealisable_juxt`: **the realisable maps between strings are closed under juxtaposition**.
* `stringRealisable_gradeZeroProj`: **the part of grade zero `P_X` of a string is realisable** in the
  local palette (Lemma 15.30).
* `juxtProj`, `juxtProj_herm`, `juxtProj_idem`, `juxtProj_ones`, `stringRealisable_juxtProj`: the
  juxtaposition `P_A ⊗ P_B` of the parts of grade zero of two strings, read on the juxtaposed string; it
  is a realisable orthogonal projection that fixes `𝟙`.
* `anchorVector_ones_ne`, `anchored_gradeZeroProj`, `anchored_juxtProj`: `𝟙` is a nonzero vector of an
  anchor fixed by `P_X` and by `P_A ⊗ P_B`, so both are anchored projections (Lemma 15.43).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Append

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The number of sites of a juxtaposition. -/
theorem stringLen_append : ∀ A B : List FineLetter, stringLen (A ++ B) = stringLen A + stringLen B
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
      show 1 + stringLen (A ++ B) = (1 + stringLen A) + stringLen B
      rw [stringLen_append A B, Nat.add_assoc]

theorem stringAppendEquiv_cons_apply (l : FineLetter) (A B : List FineLetter) (z : fineWire d l.1)
    (t : stringWire d (A ++ B)) :
    stringAppendEquiv d (l :: A) B (z, t) =
      (((z, (stringAppendEquiv d A B t).1) : stringWire d (l :: A)), (stringAppendEquiv d A B t).2) := rfl

theorem append_cast_nil {α : Type*} {b : ℕ} (w : Fin b → α) (h : b = 0 + b) :
    Fin.append (Fin.elim0 : Fin 0 → α) w ∘ Fin.cast h = w := by
  funext i
  rw [Function.comp_apply, show Fin.cast h i = Fin.natAdd 0 i from Fin.ext (by simp), Fin.append_right]

theorem append_cast_cons {α : Type*} {a b n : ℕ} (s : Fin 1 → α) (wA : Fin a → α) (wB : Fin b → α)
    (w : Fin n → α) (h : n = a + b) (h' : 1 + n = 1 + a + b) (hw : Fin.append wA wB ∘ Fin.cast h = w) :
    Fin.append (Fin.append s wA) wB ∘ Fin.cast h' = Fin.append s w := by
  subst h hw
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · rw [Function.comp_apply, show Fin.cast h' (Fin.castAdd (a + b) j) = Fin.castAdd b (Fin.castAdd a j) from
      Fin.ext rfl, Fin.append_left, Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Function.comp_apply, Function.comp_apply]
    refine Fin.addCases (fun m => ?_) (fun m => ?_) k
    · rw [show Fin.cast h' (Fin.natAdd 1 (Fin.castAdd b m)) = Fin.castAdd b (Fin.natAdd 1 m) from
        Fin.ext rfl, Fin.cast_eq_self, Fin.append_left, Fin.append_left, Fin.append_right]
    · rw [show Fin.cast h' (Fin.natAdd 1 (Fin.natAdd a m)) = Fin.natAdd (1 + a) m from
        Fin.ext (by simp [Nat.add_assoc]), Fin.cast_eq_self, Fin.append_right, Fin.append_right]

/-- **The word of a juxtaposition** is the two words side by side. -/
theorem stringWord_append : ∀ A B : List FineLetter,
    Fin.append (stringWord d A) (stringWord d B) ∘ Fin.cast (stringLen_append A B) = stringWord d (A ++ B)
  | [], B => append_cast_nil (stringWord d B) (stringLen_append [] B)
  | l :: A, B => append_cast_cons (fun _ : Fin 1 => d.F.shore l.1) (stringWord d A) (stringWord d B)
      (stringWord d (A ++ B)) (stringLen_append A B) (stringLen_append (l :: A) B) (stringWord_append A B)

theorem orderedProductChart_apply' {l r n m : ℕ} {Y Z : Type*} (A : Matrix (Fin n → Fin l ⊕ Fin r) Y ℂ)
    (B : Matrix (Fin m → Fin l ⊕ Fin r) Z ℂ) (u : Fin (n + m) → Fin l ⊕ Fin r) (y : Y) (z : Z) :
    orderedProductChart A B u (y, z) = A (fun i => u (Fin.castAdd m i)) y * B (fun i => u (Fin.natAdd n i)) z := rfl

theorem chart_cast_nil {l r b : ℕ} {Y : Type*} (cB : Matrix (Fin b → Fin l ⊕ Fin r) Y ℂ) (e : Y ≃ Unit × Y)
    (he : ∀ y, e y = ((), y)) (h : b = 0 + b) :
    (orderedProductChart (emptyPacketChart : Matrix (Fin 0 → Fin l ⊕ Fin r) Unit ℂ) cB).submatrix
      (fun pins => pins ∘ Fin.cast h.symm) e = cB := by
  ext u y
  rw [Matrix.submatrix_apply, he, orderedProductChart_apply']
  show (1 : ℂ) * _ = _
  rw [one_mul]
  congr 1
  funext i
  exact congrArg u (Fin.ext (by simp))

theorem chart_cast_cons {l r a b n : ℕ} {Z Y₁ Y₂ W : Type*} (cl : Matrix (Fin 1 → Fin l ⊕ Fin r) Z ℂ)
    (cA : Matrix (Fin a → Fin l ⊕ Fin r) Y₁ ℂ) (cB : Matrix (Fin b → Fin l ⊕ Fin r) Y₂ ℂ) (cAB : Matrix (Fin n → Fin l ⊕ Fin r) W ℂ)
    (e : W ≃ Y₁ × Y₂) (e' : Z × W ≃ (Z × Y₁) × Y₂) (he : ∀ z w, e' (z, w) = ((z, (e w).1), (e w).2))
    (h : n = a + b) (h' : 1 + n = 1 + a + b)
    (hc : (orderedProductChart cA cB).submatrix (fun pins => pins ∘ Fin.cast h.symm) e = cAB) :
    (orderedProductChart (orderedProductChart cl cA) cB).submatrix (fun pins => pins ∘ Fin.cast h'.symm) e' =
      orderedProductChart cl cAB := by
  subst h hc
  ext u ⟨z, w⟩
  rw [Matrix.submatrix_apply, he, orderedProductChart_apply', orderedProductChart_apply',
    orderedProductChart_apply', Matrix.submatrix_apply, orderedProductChart_apply', mul_assoc]
  congrm ?_ * (?_ * ?_)
  · congr 1
  · congr 1
  · congr 1; funext i; exact congrArg u (Fin.ext (by simp [Nat.add_assoc]))

/-- **The chart of a juxtaposition** is the ordered product of the two charts, read through
`stringAppendEquiv`. -/
theorem stringChart_append : ∀ A B : List FineLetter,
    (orderedProductChart (stringChart d A) (stringChart d B)).submatrix
        (fun pins => pins ∘ Fin.cast (stringLen_append A B).symm) (stringAppendEquiv d A B) =
      stringChart d (A ++ B)
  | [], B => chart_cast_nil (stringChart d B) (stringAppendEquiv d [] B) (fun _ => rfl) (stringLen_append [] B)
  | l :: A, B => chart_cast_cons (d.F.chart l.1) (stringChart d A) (stringChart d B) (stringChart d (A ++ B))
      (stringAppendEquiv d A B) (stringAppendEquiv d (l :: A) B) (fun _ _ => rfl) (stringLen_append A B)
      (stringLen_append (l :: A) B) (stringChart_append A B)

end Append

section Juxt

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}

/-- **The realisable maps between strings are closed under juxtaposition**: `P ⊗ Q`, read on the juxtaposed
strings through `stringAppendEquiv`. -/
theorem stringRealisable_juxt {A A' B B' : List FineLetter} {f : Matrix (stringWire d A') (stringWire d A) ℂ}
    {g : Matrix (stringWire d B') (stringWire d B) ℂ} (hf : StringRealisable M d A A' f)
    (hg : StringRealisable M d B B' g) :
    StringRealisable M d (A ++ B) (A' ++ B')
      ((f ⊗ₖ g).submatrix (stringAppendEquiv d A' B') (stringAppendEquiv d A B)) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel hf hg
  rw [append_zero_zero, append_zero_zero] at h
  exact (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts h
    (stringLen_append A B) (stringLen_append A' B') (stringWord_append d A B) (stringWord_append d A' B')
    rfl rfl (stringAppendEquiv d A B) (stringAppendEquiv d A' B') (stringChart_append d A B)
    (stringChart_append d A' B')

/-- The same, for `P ⊗ Q` on strings that are kept (the form used for projections). -/
theorem stringRealisable_juxt_self {A B : List FineLetter} {f : Matrix (stringWire d A) (stringWire d A) ℂ}
    {g : Matrix (stringWire d B) (stringWire d B) ℂ} (hf : StringRealisable M d A A f)
    (hg : StringRealisable M d B B g) :
    StringRealisable M d (A ++ B) (A ++ B)
      ((f ⊗ₖ g).submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B)) :=
  stringRealisable_juxt hf hg

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

/-- **Lemma 15.30, in the local palette**: the part of grade zero `P_X` of every string of fine classes of
both sides and their duals is realisable on the string. -/
theorem stringRealisable_gradeZeroProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (L : List FineLetter) : StringRealisable M d L L (gradeZeroProj d L) :=
  SymPlGH.Evaluation.Odd.Record.fineToLocal_zero xfer (gradeZeroProj_actual d L)

end Juxt

section Proj

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- **The juxtaposition `P_A ⊗ P_B`** of the parts of grade zero of two strings, on the string `A B`. -/
def juxtProj (A B : List FineLetter) : Matrix (stringWire d (A ++ B)) (stringWire d (A ++ B)) ℂ :=
  (gradeZeroProj d A ⊗ₖ gradeZeroProj d B).submatrix (stringAppendEquiv d A B) (stringAppendEquiv d A B)

theorem juxtProj_herm (A B : List FineLetter) : (juxtProj d A B)ᴴ = juxtProj d A B := by
  unfold juxtProj
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, gradeZeroProj_herm, gradeZeroProj_herm]

theorem juxtProj_idem (A B : List FineLetter) : juxtProj d A B * juxtProj d A B = juxtProj d A B := by
  unfold juxtProj
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, gradeZeroProj_idem, gradeZeroProj_idem]

theorem juxtProj_ones (A B : List FineLetter) : juxtProj d A B *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
  funext t
  have hA := gradeZeroProj_ones d A
  have hB := gradeZeroProj_ones d B
  unfold juxtProj
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply]
  have e : (gradeZeroProj d A ⊗ₖ gradeZeroProj d B) *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext p
    have hA' := congrFun hA p.1
    have hB' := congrFun hB p.2
    simp only [Matrix.mulVec, dotProduct, mul_one] at hA' hB' ⊢
    rw [Fintype.sum_prod_type]
    simp only [kroneckerMap_apply]
    calc ∑ x, ∑ y, gradeZeroProj d A p.1 x * gradeZeroProj d B p.2 y
        = ∑ x, gradeZeroProj d A p.1 x * ∑ y, gradeZeroProj d B p.2 y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by rw [hB']; simpa using hA'
  exact congrFun e _

end Proj

section Anchors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left}
  {N : ℕ} {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc (padded T)}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}

variable (d) in
/-- The vector `𝟙` of a string is nonzero. -/
theorem ones_ne_zero_string (L : List FineLetter) : (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 := by
  intro h
  obtain ⟨x⟩ := stringWire_nonempty d L
  exact one_ne_zero (congrFun h x)

/-- **`𝟙` is a nonzero vector of an anchor** on every string. -/
theorem anchorVector_ones_ne (L : List FineLetter) :
    (fun _ : stringWire d L => (1 : ℂ)) ≠ 0 ∧ AnchorVector M d sort pc FP L (fun _ => 1) :=
  ⟨ones_ne_zero_string d L, AnchorVector.ones L⟩

theorem stringRealisable_juxtProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (A B : List FineLetter) : StringRealisable M d (A ++ B) (A ++ B) (juxtProj d A B) :=
  stringRealisable_juxt (stringRealisable_gradeZeroProj xfer A) (stringRealisable_gradeZeroProj xfer B)

/-- **The part of grade zero of a string is an anchored projection**: it is realisable, an orthogonal
projection, and fixes the vector `𝟙` of an anchor. -/
theorem anchored_gradeZeroProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (L : List FineLetter) : Anchored M d sort pc FP L (gradeZeroProj d L) :=
  ⟨stringRealisable_gradeZeroProj xfer L, gradeZeroProj_herm d L, gradeZeroProj_idem d L,
    fun _ => 1, ones_ne_zero_string d L, gradeZeroProj_ones d L, AnchorVector.ones L⟩

/-- **The juxtaposition `P_A ⊗ P_B` is an anchored projection** on the string `A B`: it is realisable, an
orthogonal projection, and fixes the nonzero vector `𝟙` of an anchor. -/
theorem anchored_juxtProj (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
    (A B : List FineLetter) : Anchored M d sort pc FP (A ++ B) (juxtProj d A B) :=
  ⟨stringRealisable_juxtProj xfer A B, juxtProj_herm d A B, juxtProj_idem d A B,
    fun _ => 1, ones_ne_zero_string d (A ++ B), juxtProj_ones d A B, AnchorVector.ones (A ++ B)⟩

end Anchors

end SymPlGH.Paper.Section15Steps
