module

public import SymPlGH.Paper.Section14PlusDiscFamilyInsSeq
public import SymPlGH.Paper.Section14CompositeInsertBlocks

/-!
# Histories of cups placed in allowed gaps, with the induced map of front positions
-/

@[expose] public section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

variable {W A : Type} (K : Kinds W A)


inductive DiscInsAt : Disc W A → Disc W A → (ℕ → ℕ) → Prop
  | refl (d : Disc W A) : DiscInsAt d d id
  | cup {d F : Disc W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      DiscInsAt d F σ → F.Placeable K n → n ≤ (F.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      DiscInsAt d (F.insertCup K n X) (insShift n (2 * X.length) ∘ σ)

inductive BodyInsAt : Body W A → Body W A → (ℕ → ℕ) → Prop
  | refl (b : Body W A) : BodyInsAt b b id
  | cup {b B : Body W A} {σ : ℕ → ℕ} (n : ℕ) (X : List W) :
      BodyInsAt b B σ → B.Placeable K n → n ≤ (B.front K).length → (∀ w ∈ X, ¬ K.colour w) →
      BodyInsAt b (B.insertCup K n X) (insShift n (2 * X.length) ∘ σ)

variable {K} {σ τ : ℕ → ℕ}

theorem insShift_mono (n m : ℕ) {i j : ℕ} (h : i < j) :
    insShift n m i < insShift n m j := by
  unfold insShift
  split_ifs <;> omega

theorem insShift_get (K : Kinds W A) (F X : List W) (n j : ℕ) (hj : j < F.length) :
    (F.take n ++ (X ++ dualStr K X) ++ F.drop n)[insShift n (2 * X.length) j]? = F[j]? := by
  unfold insShift
  split
  · rename_i h
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h]
  · rename_i h
    rw [List.getElem?_append_right (by simp [len_dualStr]; omega), List.getElem?_drop]
    congr 1
    simp only [List.length_append, List.length_take, len_dualStr]
    omega

section
variable {d F G : Disc W A}

theorem DiscInsAt.forget (hi : DiscInsAt K d F σ) : DiscIns K d F σ := by
  induction hi with
  | refl => exact .refl _
  | cup n X _ _ _ _ ih => exact .cup n X ih

theorem DiscInsAt.valid (hi : DiscInsAt K d F σ) (hv : d.Valid K) : F.Valid K := by
  induction hi with
  | refl => exact hv
  | cup n X _ hp _ hX ih => exact Disc.valid_insertCup _ n X hX ih hp

theorem DiscInsAt.trans (hi : DiscInsAt K d F σ) (hi' : DiscInsAt K F G τ) :
    DiscInsAt K d G (τ ∘ σ) := by
  induction hi' with
  | refl => exact hi
  | cup n X _ hp hn hX ih => exact .cup n X ih hp hn hX

theorem DiscInsAt.strict (hi : DiscInsAt K d F σ) {i j : ℕ} (h : i < j) : σ i < σ j := by
  induction hi with
  | refl => exact h
  | cup n X _ _ _ _ ih => exact insShift_mono n _ ih

theorem DiscInsAt.slot (hi : DiscInsAt K d F σ) {j : ℕ} (hj : j < (d.front K).length) :
    σ j < (F.front K).length ∧ (F.front K)[σ j]? = (d.front K)[j]? := by
  induction hi with
  | refl => exact ⟨hj,rfl⟩
  | cup n X _ hp _ _ ih =>
    rw [Disc.front_insertCup _ n X hp, Function.comp_apply]
    refine ⟨?_, (insShift_get K _ X n _ ih.1).trans ih.2⟩
    simp only [List.length_append, List.length_take, List.length_drop, len_dualStr, insShift]
    split <;> omega

end

section
variable {b B C : Body W A}

theorem BodyInsAt.forget (hi : BodyInsAt K b B σ) : BodyIns K b B σ := by
  induction hi with
  | refl => exact .refl _
  | cup n X _ _ _ _ ih => exact .cup n X ih

theorem BodyInsAt.valid (hi : BodyInsAt K b B σ) (hv : b.Valid K) : B.Valid K := by
  induction hi with
  | refl => exact hv
  | cup n X _ hp _ hX ih => exact Body.valid_insertCup _ n X hX ih hp

theorem BodyInsAt.trans (hi : BodyInsAt K b B σ) (hi' : BodyInsAt K B C τ) :
    BodyInsAt K b C (τ ∘ σ) := by
  induction hi' with
  | refl => exact hi
  | cup n X _ hp hn hX ih => exact .cup n X ih hp hn hX

theorem BodyInsAt.strict (hi : BodyInsAt K b B σ) {i j : ℕ} (h : i < j) : σ i < σ j := by
  induction hi with
  | refl => exact h
  | cup n X _ _ _ _ ih => exact insShift_mono n _ ih

theorem BodyInsAt.slot (hi : BodyInsAt K b B σ) {j : ℕ} (hj : j < (b.front K).length) :
    σ j < (B.front K).length ∧ (B.front K)[σ j]? = (b.front K)[j]? := by
  induction hi with
  | refl => exact ⟨hj,rfl⟩
  | cup n X _ hp _ _ ih =>
    rw [Body.front_insertCup _ n X hp, Function.comp_apply]
    refine ⟨?_, (insShift_get K _ X n _ ih.1).trans ih.2⟩
    simp only [List.length_append, List.length_take, List.length_drop, len_dualStr, insShift]
    split <;> omega

end

end SymPlGH.Paper.Section14Composite
