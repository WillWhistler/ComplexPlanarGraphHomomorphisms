module

public import SymPlGH.Paper.Section15GradeZeroCutMagic
public import SymPlGH.Paper.Section15GradeZeroOnes

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.30 at a component: `P_X` with the numbering adjoined, for a string of one side

For a string `X` of fine classes of the side `b` and their duals, the projection `P_X` of Lemma 15.30 is
`Σ_x zt(x) (label x_N read at N) ⋯ (label x_1 read at 1)`, `zt` the contraction of the tables `ϑ` letter
by letter. At a component, compressed by the coordinates `V` of the component, the sum of the products of
the numbered labels read on the string over the numbers of total grade zero (a dual letter counting with
the negative of its number) is `1 ⊗ P_X` (`numbered_gradeZeroProj`).

* `sideLabels`, `sideReadWord`: the labels of a string of one side with their dual flags; the word of the labels
  read on the string, place by place.
* `runTable_side`, `zeroTable_side`: the running table of the side is the contraction letter by letter.
* `sideZeroProj_eq_labelExp`: `P_X` of the side is the contraction of the tables with the labels read on
  the string, the later letters first.
* `sideZeroProj_other`: the projection of the other side is `1`.
* `numbered_sideZeroProj`, `numbered_gradeZeroProj`: **`P_X` with the numbering adjoined**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Even.Record SymPlGH.TwoSorted MarkedRectangularOperator
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

/-- The string of the side `b` with the dual flags `δ`. -/
abbrev sideString (b : Bool) (δ : List Bool) : List FineLetter := δ.map fun du => (b, du)

/-- **The labels of a string of one side** with their dual flags. -/
def sideLabels (b : Bool) : (δ : List Bool) → stringLabels d (sideString b δ) → List (Bool × Fin (fineCount d b))
  | [], _ => []
  | du :: δ, x => (du, x.1) :: sideLabels b δ x.2

/-- **The word of the labels read on a string**, place by place from the place `off`, with the labels read
at the places of the string `L`. -/
def sideReadWord (L : List FineLetter) (b : Bool) : List Bool → ℕ →
    List (Bool × (Fin (fineCount d b) → Matrix (stringWire d L) (stringWire d L) ℂ))
  | [], _ => []
  | du :: δ, off => (du, placeRead d L off b) :: sideReadWord L b δ (off + 1)

/-- The labels read on a string, place by place from the place `off`. -/
def sideReads (L : List FineLetter) (b : Bool) : (δ : List Bool) → ℕ → stringLabels d (sideString b δ) →
    List (Matrix (stringWire d L) (stringWire d L) ℂ)
  | [], _, _ => []
  | _ :: δ, off, x => placeRead d L off b x.1 :: sideReads L b δ (off + 1) x.2

theorem runTable_side (b : Bool) : ∀ (δ : List Bool) (x : stringLabels d (sideString b δ))
    (ρ : ∀ b' : Bool, Fin (fineCount d b') → ℂ),
    runTable d (sideString b δ) x ρ b =
      MagicUnitary.runWord (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideLabels d b δ x) (ρ b)
  | [], _, _ => rfl
  | du :: δ, x, ρ => by
    show runTable d (sideString b δ) x.2 (Function.update ρ b (runStep d (b, du) x.1 (ρ b))) b = _
    rw [runTable_side b δ x.2, Function.update_self]
    rfl

theorem labelList₀_side (b : Bool) : ∀ (δ : List Bool) (x : stringLabels d (sideString b δ)),
    ∀ p ∈ labelList₀ d (sideString b δ) x, p.1 = b
  | [], _, p, hp => by
    change p ∈ ([] : List (Σ b : Bool, Fin (fineCount d b))) at hp
    cases hp
  | du :: δ, x, p, hp => by
    change p ∈ (⟨b, x.1⟩ :: labelList₀ d (sideString b δ) x.2) at hp
    rcases List.mem_cons.mp hp with h | h
    · rw [h]
    · exact labelList₀_side b δ x.2 p h

theorem zeroTable_side (b : Bool) (δ : List Bool) (x : stringLabels d (sideString b δ)) :
    zeroTable d b (sideString b δ) x =
      MagicUnitary.runWord (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideLabels d b δ x)
        (fun z => if z = fineZero d b then 1 else 0) (fineZero d b) := by
  unfold zeroTable
  rw [runTable_side]
  have : (labelList₀ d (sideString b δ) x).filter (fun p => p.1 ≠ b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simpa using labelList₀_side d b δ x p hp
  rw [this]
  simp

theorem labelList_side (L : List FineLetter) (b : Bool) : ∀ (δ : List Bool) (off : ℕ)
    (x : stringLabels d (sideString b δ)),
    ((labelList d (sideString b δ) x).filter fun p => p.2.1 = b).map
        (fun p => placeRead d L (off + p.1) p.2.1 p.2.2) = sideReads d L b δ off x
  | [], _, _ => rfl
  | du :: δ, off, x => by
    show ((((0, ⟨b, x.1⟩) : ℕ × Σ b : Bool, Fin (fineCount d b)) ::
        ((labelList d (sideString b δ) x.2).map fun p => (p.1 + 1, p.2))).filter fun p => p.2.1 = b).map
          (fun p => placeRead d L (off + p.1) p.2.1 p.2.2) = placeRead d L off b x.1 :: sideReads d L b δ (off + 1) x.2
    rw [List.filter_cons_of_pos (by simp), List.map_cons, ← labelList_side L b δ (off + 1) x.2,
      List.filter_map]
    congr 1
    · have hf : List.filter ((fun p : ℕ × Σ b' : Bool, Fin (fineCount d b') => decide (p.2.fst = b)) ∘
          fun p => (p.1 + 1, p.2)) (labelList d (sideString b δ) x.2) =
          List.filter (fun p => decide (p.2.fst = b)) (labelList d (sideString b δ) x.2) := rfl
      rw [hf, List.map_map]
      refine List.map_congr_left (fun p _ => ?_)
      simp only [Function.comp_apply]
      congr 1
      omega

theorem labelsRead_side (b : Bool) (δ : List Bool) (x : stringLabels d (sideString b δ)) :
    labelsRead d b (sideString b δ) x = (sideReads d (sideString b δ) b δ 0 x).reverse.prod := by
  unfold labelsRead
  rw [← labelList_side d (sideString b δ) b δ 0 x]
  simp only [Nat.zero_add]

theorem sum_sideReads (L : List FineLetter) (b : Bool) : ∀ (δ : List Bool) (off : ℕ) (ρ : Fin (fineCount d b) → ℂ)
    (M : Matrix (stringWire d L) (stringWire d L) ℂ),
    ∑ x : stringLabels d (sideString b δ),
        MagicUnitary.runWord (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideLabels d b δ x) ρ
          (fineZero d b) • ((sideReads d L b δ off x).reverse.prod * M) =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideReadWord d L b δ off) ρ M
  | [], _, ρ, M => by
    show ∑ _x : Unit, ρ (fineZero d b) • ((1 : Matrix _ _ ℂ) * M) = _
    simp [sideReadWord, labelExp]
  | du :: δ, off, ρ, M => by
    show ∑ x : Fin (fineCount d b) × stringLabels d (sideString b δ), _ = _
    rw [Fintype.sum_prod_type]
    show _ = ∑ x0, labelExp _ _ (sideReadWord d L b δ (off + 1)) _ (placeRead d L off b x0 * M)
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [← sum_sideReads L b δ (off + 1)]
    refine Finset.sum_congr rfl fun x' _ => ?_
    show MagicUnitary.runWord _ _ (sideLabels d b δ x') _ _ •
        ((placeRead d L off b x0 :: sideReads d L b δ (off + 1) x').reverse.prod * M) = _
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc]

/-- **`P_X` of the side as the contraction of the tables with the labels read on the string.** -/
theorem sideZeroProj_eq_labelExp (b : Bool) (δ : List Bool) :
    sideZeroProj d b (sideString b δ) =
      labelExp (fun a b' e => gradeTable d b a b' e) (fineZero d b) (sideReadWord d (sideString b δ) b δ 0)
        (fun z => if z = fineZero d b then 1 else 0) 1 := by
  rw [← sum_sideReads]
  unfold sideZeroProj
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [zeroTable_side, labelsRead_side, Matrix.mul_one]

/-- **The projection of the other side is `1`** on a string of one side. -/
theorem sideZeroProj_other (b : Bool) (δ : List Bool) : sideZeroProj d (!b) (sideString b δ) = 1 := by
  unfold sideZeroProj
  rw [Finset.sum_eq_single (zeros d (sideString b δ))]
  · rw [zeroTable_zeros, one_smul]
    unfold labelsRead
    have : (labelList d (sideString b δ) (zeros d (sideString b δ))).filter (fun p => p.2.1 = !b) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have h := labelList₀_side d b δ _ p.2 (by rw [labelList₀_eq_map]; exact List.mem_map_of_mem hp)
      simp [h]
    rw [this]
    rfl
  · intro x _ hx
    have : ∃ q ∈ labelList₀ d (sideString b δ) x, q.2 ≠ fineZero d q.1 := by
      by_contra hno
      push_neg at hno
      exact hx (eq_zeros_of_labels d _ x hno)
    obtain ⟨q, hq, hq0⟩ := this
    have hqb : q.1 ≠ !b := by
      rw [labelList₀_side d b δ x q hq]
      simp
    have hz : zeroTable d (!b) (sideString b δ) x = 0 := by
      unfold zeroTable
      rw [List.prod_eq_zero, mul_zero]
      rw [List.mem_map]
      exact ⟨q, List.mem_filter.mpr ⟨hq, by simpa using hqb⟩, by simp [hq0]⟩
    rw [hz, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem gradeZeroProj_side (b : Bool) (δ : List Bool) :
    gradeZeroProj d (sideString b δ) = sideZeroProj d b (sideString b δ) := by
  unfold gradeZeroProj
  cases b
  · have h := sideZeroProj_other d false δ
    simp only [Bool.not_false] at h
    rw [h, Matrix.mul_one]
  · have h := sideZeroProj_other d true δ
    simp only [Bool.not_true] at h
    rw [h, Matrix.one_mul]

variable {d} (c : FineCut d)

/-- **`P_X` with the numbering adjoined** at a component, for a string of the side `b`: the sum of the
products of the numbered labels read on the string of total grade zero, compressed to the component, is
`1 ⊗ P_X`. -/
theorem numbered_gradeZeroProj (b : Bool) (δ : List Bool) :
    gradeSumM (fun γ (x : Fin (fineCount d b)) => cutU c b γ x) (sideReadWord d (sideString b δ) b δ 0)
        (fun g => cutU c b g (d.root b) ⊗ₖ (1 : Matrix (stringWire d (sideString b δ))
          (stringWire d (sideString b δ)) ℂ)) 0 =
      (1 : Matrix (Fin c.r) (Fin c.r) ℂ) ⊗ₖ gradeZeroProj d (sideString b δ) := by
  have hu : MagicUnitary (fun γ (x : Fin (fineCount d b)) => cutU c b γ x) := cutU_magic c b
  have hacc : (fun g => cutU c b g (d.root b)) =
      MagicUnitary.acc (fun γ (x : Fin (fineCount d b)) => cutU c b γ x) (fun z => if z = fineZero d b then 1 else 0) := by
    funext g
    unfold MagicUnitary.acc
    simp only [ite_smul, one_smul, zero_smul]
    symm
    refine (Finset.sum_eq_single (fineZero d b) (fun x _ hx => if_neg hx)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    exact if_pos rfl
  have e := hu.gradeSumM_acc (fun a b' e => gradeTable d b a b' e) (fun α β e => cutU_fuse c b α β e)
    (z₀ := fineZero d b) (cutU_zero c b) (sideReadWord d (sideString b δ) b δ 0)
    (fun z => if z = fineZero d b then 1 else 0) 1
  rw [gradeZeroProj_side, sideZeroProj_eq_labelExp, ← e]
  congr 1
  funext g
  rw [show cutU c b g (d.root b) = MagicUnitary.acc (fun γ (x : Fin (fineCount d b)) => cutU c b γ x)
    (fun z => if z = fineZero d b then 1 else 0) g from congrFun hacc g]

end SymPlGH.Paper.Section15Steps
