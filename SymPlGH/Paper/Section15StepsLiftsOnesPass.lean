module

public import SymPlGH.Paper.Section15StepsLiftsOnesTransparent
public import SymPlGH.Paper.Section15StepsLiftsHostUnitLaws

/-!
# Section 15.11, Lemma 15.43 ((L2)): the vector `ι^* 𝟙` of an object of grade zero passes every padded string

The insertion of `𝟙` into a string is a map of `𝔉₁` from the empty string, so by (15.passingnat) the passage of the
string through a padded string `T⁺` carries `𝟙 ⊗ s` to `s ⊗ 𝟙` for `s` in the padded string returning to the place
(the passage of the empty string is the cut). The passages of an object of grade zero keep the object, so,
compressed to the object, its passage carries `v ⊗ s` to `E s ⊗ v` for `v = ι^* 𝟙`.

* `cutStringThrough_ones`: `c_{L, T⁺} (𝟙 ⊗ s) = E s ⊗ 𝟙`.
* `GradeZeroRange.pass_ones`: `c_{X, T⁺} (v ⊗ s) = E s ⊗ v`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {d : FineCodeData M.X charts.right charts.left} {N : ℕ}
  {sort : Fin N → Bool} {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}
  {FPc : ∀ T : List Bool, FinePasses (shoreKindCharts M) sort (shoreFineWires M d) pc T}

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

section Vectors

variable {α β γ : Type} [Fintype β] [Fintype γ] [DecidableEq γ]

/-- `(A ⊗ 1) (𝟙 ⊗ s) = A 𝟙 ⊗ s`. -/
theorem kron_one_mulVec_snd (A : Matrix α β ℂ) (s : γ → ℂ) :
    (A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ (fun p : β × γ => s p.2) = fun p => (A *ᵥ fun _ => (1 : ℂ)) p.1 * s p.2 := by
  funext ⟨a, c⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]

/-- `(1 ⊗ A) (s ⊗ 𝟙) = s ⊗ A 𝟙`. -/
theorem one_kron_mulVec_fst (A : Matrix α β ℂ) (s : γ → ℂ) :
    ((1 : Matrix γ γ ℂ) ⊗ₖ A) *ᵥ (fun p : γ × β => s p.1) = fun p => s p.1 * (A *ᵥ fun _ => (1 : ℂ)) p.2 := by
  funext ⟨c, a⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_eq_single c (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Vectors

/-- **The passage of the empty string through `T⁺`, on a vector**: `c_{∅, T⁺} (𝟙 ⊗ s) = E s ⊗ 𝟙`. -/
theorem cutStringThrough_nil_mulVec (T : List Bool) (s : G × strType q (padded T) → ℂ) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T [] *ᵥ
        (fun p : stringWire d [] × (G × strType q (padded T)) => s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 := by
  let _ : Unique (stringWire d []) := inferInstanceAs (Unique Unit)
  funext ⟨x, u⟩
  rw [cutStringThrough, stringThrough, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Subsingleton.elim u default, ite_true, one_mul, stringPass, Matrix.of_apply]
  obtain ⟨x₁, x₂⟩ := x
  simp [Prod.ext_iff, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The vector `𝟙` of a string passes every padded string** (15.passingnat for the insertion of `𝟙`):
`c_{L, T⁺} (𝟙 ⊗ s) = E s ⊗ 𝟙`. -/
theorem cutStringThrough_ones (h39 : FinePasses39 M d sort pc FPc) (L : List FineLetter) (T : List Bool)
    (s : G × strType q (padded T) → ℂ) :
    cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T L *ᵥ
        (fun p : stringWire d L × (G × strType q (padded T)) => s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 := by
  have hn := FineMap.stringNatural h39 (fineMap_onesIns (M := M) (d := d) (sort := sort) (pc := pc)
    (FP := fun T => FPc (padded T)) L) T
  have h1 : onesInsString d L *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext x; simp [onesInsString, Matrix.mulVec, dotProduct]
  have hins : (fun p : stringWire d L × (G × strType q (padded T)) => s p.2) =
      (onesInsString d L ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *ᵥ
        (fun p : stringWire d [] × (G × strType q (padded T)) => s p.2) := by
    rw [kron_one_mulVec_snd, h1]
    funext p; simp
  rw [hins, Matrix.mulVec_mulVec, hn, ← Matrix.mulVec_mulVec, cutStringThrough_nil_mulVec, one_kron_mulVec_fst, h1]
  funext r; simp

/-- **The vector `v = ι^* 𝟙` of an object of grade zero passes every padded string**: `c_{X, T⁺} (v ⊗ s) = E s ⊗ v`,
the passages of the string keeping the object. -/
theorem GradeZeroRange.pass_ones (h39 : FinePasses39 M d sort pc FPc)
    (X : GradeZeroRange M d sort pc (fun T => FPc (padded T))) (hk : X.KeepsAll) (T : List Bool)
    (s : G × strType q (padded T) → ℂ) :
    X.pass T *ᵥ (fun p : X.Xo × (G × strType q (padded T)) => (X.inclᴴ *ᵥ fun _ => (1 : ℂ)) p.1 * s p.2) =
      fun r => (returning (shoreKindCharts M) sort pc (padded T) *ᵥ s) r.1 * (X.inclᴴ *ᵥ fun _ => (1 : ℂ)) r.2 := by
  set Cw := cutStringThrough (M := M) (d := d) (sort := sort) (pc := pc) (FP := fun T => FPc (padded T)) T X.word
    with hCw
  set Q := returning (shoreKindCharts M) sort pc (padded T) with hQ
  set v := X.inclᴴ *ᵥ fun _ => (1 : ℂ) with hv
  have hkT : ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) * Cw =
      Cw * ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) := hk T
  have e1 : (X.incl ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *ᵥ
      (fun p : X.Xo × (G × strType q (padded T)) => v p.1 * s p.2) =
      ((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *ᵥ
        (fun p => s p.2) := by
    rw [kron_mulVec_prodVec, Matrix.one_mulVec, kron_one_mulVec_snd, hv, Matrix.mulVec_mulVec]
  have e2 : ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ X.inclᴴ) *ᵥ
      (((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *ᵥ
        (fun r : (G × strType q (padded T)) × stringWire d X.word => (Q *ᵥ s) r.1)) =
      fun r => (Q *ᵥ s) r.1 * v r.2 := by
    rw [one_kron_mulVec_fst, kron_mulVec_prodVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      X.iso, Matrix.one_mul]
  have e3 : Cw *ᵥ (((X.incl * X.inclᴴ) ⊗ₖ (1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ)) *ᵥ
      (fun p : stringWire d X.word × (G × strType q (padded T)) => s p.2)) =
      ((1 : Matrix (G × strType q (padded T)) (G × strType q (padded T)) ℂ) ⊗ₖ (X.incl * X.inclᴴ)) *ᵥ
        (Cw *ᵥ (fun p : stringWire d X.word × (G × strType q (padded T)) => s p.2)) := by
    rw [Matrix.mulVec_mulVec, ← hkT, ← Matrix.mulVec_mulVec]
  rw [GradeZeroRange.pass_eq_cut, ← hCw, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, e3, hCw,
    cutStringThrough_ones h39, e2]

end SymPlGH.Paper.Section15Steps
