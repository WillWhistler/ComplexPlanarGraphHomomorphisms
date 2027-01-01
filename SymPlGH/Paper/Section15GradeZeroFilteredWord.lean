module

public import SymPlGH.Paper.Section15GradeZeroNumberedSums
public import SymPlGH.Paper.Section15StepsNeutral

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.29: the projection of a side of a string as a contraction of tables

For a string `L` with letters of both sides and a side `b`, the labels of the letters of `b` read on `L`
form a word (`filteredWord`): one letter for each letter of the side `b` of a source string, with its dual
flag and the label read at its place; the letters of the other side are skipped, the place advancing on
both. The projection `sideZeroProj d b L` of the side is the contraction of the tables `ϑ` along this
word (`sideZeroProj_eq_labelExp_filtered`): the labels of the letters of the other side are held at `0`.

* `filteredWord`: the word of the labels of the side `b` read on `L`, from a source string and a place.
* `sum_filtered`: the sum over all labels of a source string of the running table, the off-side
  indicator and the product of the labels read, as the contraction of the tables along the filtered word.
* `sideZeroProj_eq_labelExp_filtered`: **`P_X` of a side is the contraction along the filtered word**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  (d : FineCodeData X CR CL)

/-- **The word of the labels of the side `b` read on `L`**, from the source string `D` at the place `i`:
a letter `(du, placeRead d L i b)` for each letter of the side `b` of `D`, the letters of the other side
skipped; the place advances on both. -/
def filteredWord (L : List FineLetter) (b : Bool) :
    List FineLetter → ℕ → List (Bool × (Fin (fineCount d b) → Matrix (stringWire d L) (stringWire d L) ℂ))
  | [], _ => []
  | l :: D, i => if l.1 = b then (l.2, placeRead d L i b) :: filteredWord L b D (i + 1)
      else filteredWord L b D (i + 1)

/-- The product of the labels of the side `b` of the source `D` read on `L` from the place `i`, the later
letters first. -/
def filteredReads (L : List FineLetter) (b : Bool) (D : List FineLetter) (i : ℕ) (x : stringLabels d D) :
    Matrix (stringWire d L) (stringWire d L) ℂ :=
  (((labelList d D x).filter fun p => p.2.1 = b).map fun p => placeRead d L (i + p.1) p.2.1 p.2.2).reverse.prod

/-- The labels of the letters of the other side are `0`. -/
def offZero (b : Bool) (D : List FineLetter) (x : stringLabels d D) : ℂ :=
  (((labelList₀ d D x).filter fun p => p.1 ≠ b).map
    fun p : Σ b' : Bool, Fin (fineCount d b') => if p.2 = fineZero d p.1 then (1 : ℂ) else 0).prod

theorem filteredReads_cons_self (L : List FineLetter) (b du : Bool) (D : List FineLetter) (i : ℕ)
    (x0 : Fin (fineCount d b)) (x' : stringLabels d D) :
    filteredReads d L b ((b, du) :: D) i (x0, x') = filteredReads d L b D (i + 1) x' * placeRead d L i b x0 := by
  unfold filteredReads
  show (((((0, ⟨b, x0⟩) : ℕ × Σ b : Bool, Fin (fineCount d b)) ::
      ((labelList d D x').map fun p => (p.1 + 1, p.2))).filter fun p => p.2.1 = b).map
        (fun p => placeRead d L (i + p.1) p.2.1 p.2.2)).reverse.prod = _
  rw [List.filter_cons_of_pos (by simp), List.map_cons, List.reverse_cons, List.prod_append,
    List.prod_singleton, List.filter_map, List.map_map]
  congr 3
  refine List.map_congr_left (fun p _ => ?_)
  simp only [Function.comp_apply]
  congr 1
  omega

theorem filteredReads_cons_other (L : List FineLetter) (b c du : Bool) (h : c ≠ b) (D : List FineLetter)
    (i : ℕ) (x0 : Fin (fineCount d c)) (x' : stringLabels d D) :
    filteredReads d L b ((c, du) :: D) i (x0, x') = filteredReads d L b D (i + 1) x' := by
  unfold filteredReads
  show (((((0, ⟨c, x0⟩) : ℕ × Σ b : Bool, Fin (fineCount d b)) ::
      ((labelList d D x').map fun p => (p.1 + 1, p.2))).filter fun p => p.2.1 = b).map
        (fun p => placeRead d L (i + p.1) p.2.1 p.2.2)).reverse.prod = _
  rw [List.filter_cons_of_neg (by simpa using h), List.filter_map, List.map_map]
  congr 2
  refine List.map_congr_left (fun p _ => ?_)
  simp only [Function.comp_apply]
  congr 1
  omega

theorem offZero_cons_self (b du : Bool) (D : List FineLetter) (x0 : Fin (fineCount d b)) (x' : stringLabels d D) :
    offZero d b ((b, du) :: D) (x0, x') = offZero d b D x' := by
  unfold offZero
  show ((((⟨b, x0⟩ : Σ b' : Bool, Fin (fineCount d b')) :: labelList₀ d D x').filter fun p => p.1 ≠ b).map _).prod = _
  rw [List.filter_cons_of_neg (by simp)]

theorem offZero_cons_other (b c du : Bool) (h : c ≠ b) (D : List FineLetter) (x0 : Fin (fineCount d c))
    (x' : stringLabels d D) :
    offZero d b ((c, du) :: D) (x0, x') = (if x0 = fineZero d c then 1 else 0) * offZero d b D x' := by
  unfold offZero
  show ((((⟨c, x0⟩ : Σ b' : Bool, Fin (fineCount d b')) :: labelList₀ d D x').filter fun p => p.1 ≠ b).map _).prod = _
  rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons]

/-- **The sum over the labels of a source string**: the running table, the off-side indicator and the
product of the labels read are contracted along the filtered word. -/
theorem sum_filtered (L : List FineLetter) (b : Bool) : ∀ (D : List FineLetter) (i : ℕ)
    (ρ : ∀ b' : Bool, Fin (fineCount d b') → ℂ) (M : Matrix (stringWire d L) (stringWire d L) ℂ),
    ∑ x : stringLabels d D, (runTable d D x ρ b (fineZero d b) * offZero d b D x) •
        (filteredReads d L b D i x * M) =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (filteredWord d L b D i) (ρ b) M
  | [], i, ρ, M => by
    show ∑ _x : Unit, (ρ b (fineZero d b) * 1) • ((1 : Matrix _ _ ℂ) * M) = _
    simp [filteredWord, labelExp]
  | (c, du) :: D, i, ρ, M => by
    show ∑ x : Fin (fineCount d c) × stringLabels d D, _ = _
    rw [Fintype.sum_prod_type]
    by_cases h : c = b
    · subst h
      simp only [filteredWord, ite_true]
      show _ = ∑ x0, labelExp _ _ (filteredWord d L c D (i + 1)) _ (placeRead d L i c x0 * M)
      refine Finset.sum_congr rfl fun x0 _ => ?_
      have e := sum_filtered L c D (i + 1) (Function.update ρ c (runStep d (c, du) x0 (ρ c)))
        (placeRead d L i c x0 * M)
      rw [Function.update_self] at e
      refine Eq.trans ?_ (e.trans rfl)
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [filteredReads_cons_self, offZero_cons_self, Matrix.mul_assoc]
      rfl
    · simp only [filteredWord, h, ite_false]
      have hb : b ≠ c := fun e => h e.symm
      rw [Finset.sum_eq_single (fineZero d c)]
      · have e := sum_filtered L b D (i + 1) (Function.update ρ c (runStep d (c, du) (fineZero d c) (ρ c))) M
        rw [Function.update_of_ne hb] at e
        refine Eq.trans ?_ e
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [filteredReads_cons_other d L b c du h, offZero_cons_other d b c du h]
        simp only [ite_true, one_mul]
        rfl
      · intro x0 _ hx0
        refine Finset.sum_eq_zero fun x' _ => ?_
        erw [offZero_cons_other d b c du h]
        simp [hx0]
      · intro hn; exact absurd (Finset.mem_univ _) hn

/-- **`P_X` of a side as the contraction of the tables along the filtered word** (Lemma 15.29): the
labels of the letters of the other side are held at `0`. -/
theorem sideZeroProj_eq_labelExp_filtered (b : Bool) (L : List FineLetter) :
    sideZeroProj d b L =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (filteredWord d L b L 0)
        (fun z => if z = fineZero d b then 1 else 0) 1 := by
  rw [← sum_filtered d L b L 0 (fun b' z => if z = fineZero d b' then 1 else 0) 1]
  unfold sideZeroProj
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_one]
  unfold zeroTable labelsRead filteredReads offZero
  simp only [Nat.zero_add]

end SymPlGH.Paper.Section15Steps
