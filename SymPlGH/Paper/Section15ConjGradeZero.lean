module

public import SymPlGH.Paper.Section15ConjPass
public import SymPlGH.Paper.Section15StepsNeutral

/-!
# Conjugation fixes the part of grade zero of a string of fine classes

The projection `P_X` of Lemma 15.30 is fixed by entrywise complex conjugation. Conjugation permutes the
minimal projections of the algebra `𝒜` of each side by an involution `σ` fixing the label `0`
(`P̄_x = P_{σ x}`), and fixes the passage of the label wire of `𝒜` through a fine wire up to this
relabelling (`FineCodeData.pass_conj_apply`, from the uniqueness of Corollary 13.8(b)). The copying
tensor is real. Hence every ingredient of the explicit formula for `P_X` is carried by conjugation to
the same ingredient at the relabelled labels: the labels read on the second letter, the table `ϑ` of
Step 4, the running table and the table of `Θ_N`, the labels read on the string; and the sum over the
labels of a string is invariant under the relabelling.

* `secondLabel_map_conj`, `gradeTable_conj`, `dualHead_map_conj`, `letterRead_map_conj`,
  `placeRead_map_conj`, `labelsRead_map_conj`, `zeroTable_conj`: the ingredients;
* `sideZeroProj_map_conj`, **`gradeZeroProj_map_conj`**: `conj P_X = P_X`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

local notation "χ" => starRingEnd ℂ

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-! ### Matrix identities of conjugation -/

theorem kron_map_conj {a b c e : Type} (A : Matrix a b ℂ) (B : Matrix c e ℂ) :
    (A ⊗ₖ B).map χ = A.map χ ⊗ₖ B.map χ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]

theorem conjTranspose_map_conj {a b : Type} (A : Matrix a b ℂ) : (Aᴴ).map χ = (A.map χ)ᴴ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply, starRingEnd_apply]

theorem smul_map_conj {a b : Type} (c : ℂ) (A : Matrix a b ℂ) : (c • A).map χ = star c • A.map χ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, starRingEnd_apply]

theorem one_map_conj {a : Type} [DecidableEq a] : (1 : Matrix a a ℂ).map χ = 1 :=
  Matrix.map_one χ (map_zero χ) (map_one χ)

theorem trace_star_map_conj {a : Type} [Fintype a] (A : Matrix a a ℂ) : star A.trace = (A.map χ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, star_sum, starRingEnd_apply]

theorem list_prod_map_conj {a : Type} [Fintype a] [DecidableEq a] (l : List (Matrix a a ℂ)) :
    l.prod.map χ = (l.map fun M => M.map χ).prod := by
  induction l with
  | nil => exact one_map_conj
  | cons M l ih => rw [List.prod_cons, Matrix.map_mul, ih, List.map_cons, List.prod_cons]

theorem star_list_prod_map {ι : Type} (l : List ι) (f : ι → ℂ) :
    star (l.map f).prod = (l.map fun i => star (f i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, star_mul', ih, List.map_cons, List.prod_cons]

theorem coordinateCopy_map_conj {C : Type} [DecidableEq C] :
    (coordinateCopy (C := C)).map χ = coordinateCopy (C := C) := by
  ext p a
  simp only [Matrix.map_apply, coordinateCopy]
  split_ifs <;> simp

/-! ### The labels of the grades under conjugation -/

/-- The relabelling `σ` of the labels of a side. -/
abbrev gσ (b : Bool) : Equiv.Perm (Fin (fineCount d b)) := d.atomConj b

theorem gσ_gσ (b : Bool) (x : Fin (fineCount d b)) : gσ d b (gσ d b x) = x := d.atomConj_atomConj b x

theorem gσ_zero (b : Bool) : gσ d b (fineZero d b) = fineZero d b := d.atomConj_root b

theorem gσ_eq_zero_iff (b : Bool) (x : Fin (fineCount d b)) : gσ d b x = fineZero d b ↔ x = fineZero d b :=
  d.atomConj_eq_root_iff b x

theorem fineLabel_map_conj (b : Bool) (x : Fin (fineCount d b)) :
    (fineLabel d b x).map χ = fineLabel d b (gσ d b x) :=
  d.codeAtom_map_star b x

theorem pass_star_relabel (c p : Bool) (f u : fineWire d p) (y x : Fin (fineCount d c)) :
    star (d.pass c p (f, y) (x, u)) = d.pass c p (f, gσ d c y) (gσ d c x, u) := by
  have h := d.pass_conj_apply c p f u (gσ d c y) (gσ d c x)
  rw [gσ_gσ, gσ_gσ] at h
  exact h

theorem passageBlock_pass_map_conj (c p : Bool) (y x : Fin (fineCount d c)) :
    (passageBlock (d.pass c p) y x).map χ = passageBlock (d.pass c p) (gσ d c y) (gσ d c x) := by
  ext f u
  exact pass_star_relabel d c p f u y x

theorem fineMul_map_conj (b : Bool) : (fineMul d b).map χ = fineMul d b := by
  rw [fineMul, conjTranspose_map_conj, coordinateCopy_map_conj]

/-- **The label read on the second letter under conjugation.** -/
theorem secondLabel_map_conj (p' p : Bool) (x : Fin (fineCount d p)) :
    (secondLabel d p' p x).map χ = secondLabel d p' p (gσ d p x) := by
  unfold secondLabel
  rw [← FineCodeData.sum_map_conj]
  simp only [kron_map_conj, conjTranspose_map_conj, passageBlock_pass_map_conj, fineLabel_map_conj]
  exact Equiv.sum_comp (gσ d p) (fun y => (passageBlock (d.pass p p') y (gσ d p x))ᴴ ⊗ₖ fineLabel d p y)

/-- **The table `ϑ` of Step 4 under conjugation.** -/
theorem gradeTable_conj (b : Bool) (a c e : Fin (fineCount d b)) :
    star (gradeTable d b a c e) = gradeTable d b (gσ d b a) (gσ d b c) (gσ d b e) := by
  unfold gradeTable
  rw [star_mul', trace_star_map_conj, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, kron_map_conj,
    fineLabel_map_conj, fineLabel_map_conj, one_map_conj, secondLabel_map_conj, fineMul_map_conj,
    conjTranspose_map_conj, fineMul_map_conj, star_div₀, star_natCast, star_natCast]

/-- The label read on a dual letter under conjugation. -/
theorem dualHead_map_conj (b : Bool) (x : Fin (fineCount d b)) :
    (dualHead d b x).map χ = dualHead d b (gσ d b x) := by
  unfold dualHead
  rw [← FineCodeData.sum_map_conj]
  simp only [smul_map_conj, fineLabel_map_conj, gradeTable_conj, gσ_zero]
  exact Equiv.sum_comp (gσ d b) (fun a => gradeTable d b (gσ d b x) a (fineZero d b) • fineLabel d b a)

theorem letterRead_map_conj (l : FineLetter) (b : Bool) (x : Fin (fineCount d b)) :
    (letterRead d l b x).map χ = letterRead d l b (gσ d b x) := by
  obtain ⟨s, du⟩ := l
  cases s <;> cases b <;> cases du <;>
    simp only [letterRead, Bool.false_eq_true, ite_true, ite_false] <;>
    first | exact fineLabel_map_conj d _ _ | exact dualHead_map_conj d _ _ | exact one_map_conj

theorem passageBlock_labelCross_map_conj (l : FineLetter) (b : Bool) (y x : Fin (fineCount d b)) :
    (passageBlock (labelCross d l b) y x).map χ = passageBlock (labelCross d l b) (gσ d b y) (gσ d b x) := by
  unfold labelCross
  split_ifs
  · ext f u
    simp only [Matrix.map_apply, passageBlock, labelPassDual, Matrix.of_apply, starRingEnd_apply, star_star]
    rw [← pass_star_relabel d b l.1 f u x y, star_star]
  · exact passageBlock_pass_map_conj d b l.1 y x

/-- **The label of a letter read on the string under conjugation.** -/
theorem placeRead_map_conj : ∀ (L : List FineLetter) (k : ℕ) (b : Bool) (x : Fin (fineCount d b)),
    (placeRead d L k b x).map χ = placeRead d L k b (gσ d b x)
  | [], _, _, _ => one_map_conj
  | l :: L, 0, b, x => by
      show (letterRead d l b x ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)).map χ =
        letterRead d l b (gσ d b x) ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)
      rw [kron_map_conj, letterRead_map_conj, one_map_conj]
  | l :: L, k + 1, b, x => by
      show (∑ y, (passageBlock (labelCross d l b) y x)ᴴ ⊗ₖ placeRead d L k b y).map χ =
        ∑ y, (passageBlock (labelCross d l b) y (gσ d b x))ᴴ ⊗ₖ placeRead d L k b y
      rw [← FineCodeData.sum_map_conj]
      simp only [kron_map_conj, conjTranspose_map_conj, passageBlock_labelCross_map_conj,
        placeRead_map_conj L k b]
      exact Equiv.sum_comp (gσ d b)
        (fun y => (passageBlock (labelCross d l b) y (gσ d b x))ᴴ ⊗ₖ placeRead d L k b y)

/-! ### The relabelling of the labels of a string -/

/-- The labels of a string relabelled letter by letter by `σ`. -/
def labelsConj : (L : List FineLetter) → stringLabels d L → stringLabels d L
  | [], x => x
  | l :: L, x => (gσ d l.1 x.1, labelsConj L x.2)

theorem labelsConj_involutive : ∀ L : List FineLetter, Function.Involutive (labelsConj d L)
  | [], _ => rfl
  | l :: L, x => by
      show (gσ d l.1 (gσ d l.1 x.1), labelsConj d L (labelsConj d L x.2)) = x
      rw [gσ_gσ, labelsConj_involutive L x.2]
      rfl

/-- The relabelling as a permutation of the labels of a string. -/
def labelsConjPerm (L : List FineLetter) : Equiv.Perm (stringLabels d L) :=
  (labelsConj_involutive d L).toPerm

/-- The relabelling of a side and a label. -/
def sideLabelConj (p : Σ b : Bool, Fin (fineCount d b)) : Σ b : Bool, Fin (fineCount d b) :=
  ⟨p.1, gσ d p.1 p.2⟩

theorem labelList_labelsConj : ∀ (L : List FineLetter) (x : stringLabels d L),
    labelList d L (labelsConj d L x) = (labelList d L x).map fun p => (p.1, sideLabelConj d p.2)
  | [], _ => rfl
  | l :: L, x => by
      simp only [labelList, labelsConj, List.map_cons, List.map_map, labelList_labelsConj L x.2]
      rfl

theorem labelList₀_labelsConj : ∀ (L : List FineLetter) (x : stringLabels d L),
    labelList₀ d L (labelsConj d L x) = (labelList₀ d L x).map (sideLabelConj d)
  | [], _ => rfl
  | l :: L, x => by
      simp only [labelList₀, labelsConj, List.map_cons, labelList₀_labelsConj L x.2]
      rfl

/-- **The labels read on the string under conjugation.** -/
theorem labelsRead_map_conj (b : Bool) (L : List FineLetter) (x : stringLabels d L) :
    (labelsRead d b L x).map χ = labelsRead d b L (labelsConj d L x) := by
  unfold labelsRead
  rw [list_prod_map_conj, labelList_labelsConj, List.filter_map, List.map_map, List.map_reverse,
    List.map_map]
  congr 3
  · funext p
    simp only [Function.comp_apply, placeRead_map_conj]
    rfl

/-- The running table under conjugation. -/
theorem runStep_conj (l : FineLetter) (x : Fin (fineCount d l.1)) (ρ ρ' : Fin (fineCount d l.1) → ℂ)
    (hρ : ∀ z, ρ' (gσ d l.1 z) = star (ρ z)) (z' : Fin (fineCount d l.1)) :
    runStep d l (gσ d l.1 x) ρ' (gσ d l.1 z') = star (runStep d l x ρ z') := by
  unfold runStep
  rw [star_sum, ← Equiv.sum_comp (gσ d l.1)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hρ, star_mul']
  congr 1
  split_ifs
  · rw [star_sum, ← Equiv.sum_comp (gσ d l.1)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', gradeTable_conj, gradeTable_conj, gσ_zero]
  · rw [gradeTable_conj]

theorem runTable_conj : ∀ (L : List FineLetter) (x : stringLabels d L)
    (ρ ρ' : ∀ b : Bool, Fin (fineCount d b) → ℂ), (∀ b z, ρ' b (gσ d b z) = star (ρ b z)) →
    ∀ b z, runTable d L (labelsConj d L x) ρ' b (gσ d b z) = star (runTable d L x ρ b z)
  | [], _, _, _, h => h
  | l :: L, x, ρ, ρ', h => by
      simp only [runTable, labelsConj]
      refine runTable_conj L x.2 _ _ fun b z => ?_
      by_cases hb : b = l.1
      · subst hb
        simp only [Function.update_self]
        exact runStep_conj d l x.1 (ρ l.1) (ρ' l.1) (h l.1) z
      · rw [Function.update_of_ne hb, Function.update_of_ne hb]
        exact h b z

/-- **The table of `Θ_N` under conjugation.** -/
theorem zeroTable_conj (b : Bool) (L : List FineLetter) (x : stringLabels d L) :
    star (zeroTable d b L x) = zeroTable d b L (labelsConj d L x) := by
  unfold zeroTable
  rw [star_mul', labelList₀_labelsConj, List.filter_map, List.map_map, star_list_prod_map]
  congr 1
  · have h := runTable_conj d L x (fun b' z => if z = fineZero d b' then 1 else 0)
      (fun b' z => if z = fineZero d b' then 1 else 0) (fun b' z => by
        simp only [gσ_eq_zero_iff]
        split_ifs <;> simp) b (fineZero d b)
    rw [gσ_zero] at h
    exact h.symm
  · congr 1
    have hP : ((fun p : Σ b' : Bool, Fin (fineCount d b') => decide (p.1 ≠ b)) ∘ sideLabelConj d) =
        fun p => decide (p.1 ≠ b) := rfl
    rw [hP]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, sideLabelConj, gσ_eq_zero_iff]
    split_ifs <;> simp

/-- **The projection of a side under conjugation.** -/
theorem sideZeroProj_map_conj (b : Bool) (L : List FineLetter) :
    (sideZeroProj d b L).map χ = sideZeroProj d b L := by
  unfold sideZeroProj
  rw [← FineCodeData.sum_map_conj]
  simp only [smul_map_conj, zeroTable_conj, labelsRead_map_conj]
  exact Equiv.sum_comp (labelsConjPerm d L) (fun x => zeroTable d b L x • labelsRead d b L x)

/-- **Conjugation fixes the part of grade zero of a string** (Lemma 15.30): `conj P_X = P_X`. -/
theorem gradeZeroProj_map_conj (L : List FineLetter) :
    (gradeZeroProj d L).map (starRingEnd ℂ) = gradeZeroProj d L := by
  unfold gradeZeroProj
  rw [Matrix.map_mul, sideZeroProj_map_conj, sideZeroProj_map_conj]

end SymPlGH.Paper.Section15Steps
