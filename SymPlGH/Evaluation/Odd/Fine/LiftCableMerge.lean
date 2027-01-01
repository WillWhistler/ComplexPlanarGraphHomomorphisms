module

public import SymPlGH.Evaluation.Odd.Fine.LiftComposite
public import SymPlGH.Evaluation.Odd.Record.MergedWhisker

/-!
# The cable of a lift through a juxtaposition carries the merges to its copies (Lemmas 15.17 and 13.19)

Lemma 15.17, Lemma 13.19.

For a word `T` and a word `W` beside it, a lift with coordinates `L`, a reference with coordinates `R` and a passage
`Π` of the reference through `T`, `liftWordCable Π g Old` is the cable through `T` and `W`: the left tensor rule
through `Π` of a passage `g` of the lift through `W`, after the cable `Old` through `T` beside `W`.

* `liftWordCable_merge`: **for merges `m c : X → K` (`MergeFamily`), the cable of the merged copies `mergedMap m g`
  through a passage `Π′` of the merged reference natural for the merges (`Π′ (m c ⊗ 1) = (1 ⊗ m c) Π`), after the
  merged copies `Σ_c ((m c ⊗ 1) ⊗ 1) Old_c (1 ⊗ (m c ⊗ 1))ᴴ` of cables through `T`, carries each merge `m c ⊗ 1` to
  the cable of `g` through `Π` after `Old_c`.**
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

variable {K X T W L R R' ι : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype T]
  [DecidableEq T] [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R] [Fintype R']
  [DecidableEq R'] [Fintype ι] [DecidableEq ι]

/-- **The cable of a lift through a word `T` and a word `W` beside it**: the left tensor rule through the passage `Π`
of the reference through `T` of the passage `g` of the lift through `W`, after the cable `Old` through `T` beside
`W`. -/
def liftWordCable (Pi : Matrix (T × R) (R × T) ℂ) (g : Matrix (R × (W × L)) (R × (L × W)) ℂ)
    (Old : Matrix ((R × T) × L) (L × (R × T)) ℂ) : Matrix ((R × (T × W)) × L) (L × (R × (T × W))) ℂ :=
  (openWhiskerLeft Pi g).submatrix (fun p => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc R T (L × W)) *
    (cableBesideW (W := W) Old).submatrix id ((Equiv.refl L).prodCongr (Equiv.prodAssoc R T W)).symm

/-- A matrix on the reference beside the identities after the cable beside `W` is the cable beside `W` of the
matrix after the cable. -/
theorem kron_mul_cableBesideW (M : Matrix R' R ℂ) (D : Matrix ((R × T) × L) (L × (R × T)) ℂ) :
    ((M ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix (L × W) (L × W) ℂ)) *
        (cableBesideW (W := W) D).submatrix id ((Equiv.refl L).prodCongr (Equiv.prodAssoc R T W)).symm =
      (cableBesideW (W := W) (((M ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) * D)).submatrix id
        ((Equiv.refl L).prodCongr (Equiv.prodAssoc R T W)).symm := by
  ext ⟨⟨r', t⟩, l, w⟩ ⟨l', r, t', w'⟩
  simp only [cableBesideW, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The cable beside `W` followed by a matrix on the reference beside the identities is the cable beside `W` of
the cable followed by the matrix. -/
theorem cableBesideW_mul_kron (M : Matrix R R' ℂ) (D : Matrix ((K × T) × L) (L × (R × T)) ℂ) :
    (cableBesideW (W := W) D).submatrix id ((Equiv.refl L).prodCongr (Equiv.prodAssoc R T W)).symm *
        ((1 : Matrix L L ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix (T × W) (T × W) ℂ))) =
      (cableBesideW (W := W) (D * ((1 : Matrix L L ℂ) ⊗ₖ (M ⊗ₖ (1 : Matrix T T ℂ))))).submatrix id
        ((Equiv.refl L).prodCongr (Equiv.prodAssoc R' T W)).symm := by
  ext ⟨⟨k, t⟩, l, w⟩ ⟨l', r', t', w'⟩
  simp only [cableBesideW, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- The left tensor rule reassociated, followed by a matrix on the reference beside the identities. -/
theorem whisker_submatrix_mul_kron (M : Matrix R R' ℂ) (F : Matrix (K × (T × (W × L))) (R × (T × (L × W))) ℂ) :
    F.submatrix (fun p : (K × (T × W)) × L => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc R T (L × W)) *
        ((M ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix (L × W) (L × W) ℂ)) =
      (F * (M ⊗ₖ (1 : Matrix (T × (L × W)) (T × (L × W)) ℂ))).submatrix
        (fun p : (K × (T × W)) × L => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc R' T (L × W)) := by
  ext ⟨⟨k, t, w⟩, l⟩ ⟨⟨r', t'⟩, l', w'⟩
  simp only [cableBesideW, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- A matrix on the reference beside the identities, followed by the left tensor rule reassociated. -/
theorem kron_mul_whisker_submatrix (M : Matrix K R ℂ) (F : Matrix (R × (T × (W × L))) (R' × (T × (L × W))) ℂ) :
    ((M ⊗ₖ (1 : Matrix (T × W) (T × W) ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) *
        F.submatrix (fun p : (R × (T × W)) × L => (p.1.1, (p.1.2.1, (p.1.2.2, p.2))))
          (Equiv.prodAssoc R' T (L × W)) =
      ((M ⊗ₖ (1 : Matrix (T × (W × L)) (T × (W × L)) ℂ)) * F).submatrix
        (fun p : (K × (T × W)) × L => (p.1.1, (p.1.2.1, (p.1.2.2, p.2)))) (Equiv.prodAssoc R' T (L × W)) := by
  ext ⟨⟨k, t, w⟩, l⟩ ⟨⟨r', t'⟩, l', w'⟩
  simp only [cableBesideW, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, id]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

variable {m : ι → Matrix K X ℂ}

/-- **The merged copies carry a merge to the copy.** -/
theorem mergedMap_mul_merge (hm : MergeFamily m) {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y]
    [DecidableEq Y] (f : Matrix (X × Z) (X × Y) ℂ) (c : ι) :
    mergedMap m f * (m c ⊗ₖ (1 : Matrix Y Y ℂ)) = (m c ⊗ₖ (1 : Matrix Z Z ℂ)) * f := by
  unfold mergedMap
  rw [Matrix.sum_mul, Finset.sum_eq_single c]
  · rw [Matrix.mul_assoc, merge_kron_adj_mul hm c c, ite_eq_left rfl, Matrix.mul_one]
  · intro d _ hd
    rw [Matrix.mul_assoc, merge_kron_adj_mul hm d c, ite_eq_right hd, Matrix.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- **Merged copies of cables carry a merge beside the lift to the copy.** -/
theorem mergedCables_mul_merge (hm : MergeFamily m) (Old : ι → Matrix ((X × T) × L) (L × (X × T)) ℂ) (c : ι) :
    (∑ d, ((m d ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) * Old d *
        ((1 : Matrix L L ℂ) ⊗ₖ (m d ⊗ₖ (1 : Matrix T T ℂ)))ᴴ) *
        ((1 : Matrix L L ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix T T ℂ))) =
      ((m c ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) * Old c := by
  have horth : ∀ d, ((1 : Matrix L L ℂ) ⊗ₖ (m d ⊗ₖ (1 : Matrix T T ℂ)))ᴴ *
      ((1 : Matrix L L ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix T T ℂ))) = if d = c then 1 else 0 := by
    intro d
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      merge_kron_adj_mul hm d c]
    split_ifs <;> simp
  rw [Matrix.sum_mul, Finset.sum_eq_single c]
  · rw [Matrix.mul_assoc, horth c, ite_eq_left rfl, Matrix.mul_one]
  · intro d _ hd
    rw [Matrix.mul_assoc, horth d, ite_eq_right hd, Matrix.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- **The cable of the merged copies carries each merge to the cable of the copy** (Lemma 15.17): for merges `m`, a
passage `Π′` of the merged reference natural for the merges, `Π′ (m c ⊗ 1) = (1 ⊗ m c) Π`, both unitary, the cable
of `mergedMap m g` through `Π′` after the merged copies of the cables `Old_d` carries `m c ⊗ 1` to the cable of `g`
through `Π` after `Old_c`. -/
theorem liftWordCable_merge (hm : MergeFamily m) {Pm : Matrix (T × K) (K × T) ℂ} {Po : Matrix (T × X) (X × T) ℂ}
    (hnat : ∀ c, Pm * (m c ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ m c) * Po)
    (hPm : Pmᴴ * Pm = 1) (hPo : Po * Poᴴ = 1) (g : Matrix (X × (W × L)) (X × (L × W)) ℂ)
    (Old : ι → Matrix ((X × T) × L) (L × (X × T)) ℂ) (c : ι) :
    liftWordCable Pm (mergedMap m g) (∑ d, ((m d ⊗ₖ (1 : Matrix T T ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) * Old d *
        ((1 : Matrix L L ℂ) ⊗ₖ (m d ⊗ₖ (1 : Matrix T T ℂ)))ᴴ) *
        ((1 : Matrix L L ℂ) ⊗ₖ (m c ⊗ₖ (1 : Matrix (T × W) (T × W) ℂ))) =
      ((m c ⊗ₖ (1 : Matrix (T × W) (T × W) ℂ)) ⊗ₖ (1 : Matrix L L ℂ)) * liftWordCable Po g (Old c) := by
  unfold liftWordCable
  rw [← mergedMap_openWhiskerLeft hnat hPm hPo, Matrix.mul_assoc, cableBesideW_mul_kron,
    mergedCables_mul_merge hm, ← kron_mul_cableBesideW, ← Matrix.mul_assoc, whisker_submatrix_mul_kron,
    mergedMap_mul_merge hm, ← kron_mul_whisker_submatrix, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Fine
