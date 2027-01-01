module

public import SymPlGH.Evaluation.Odd.Typed.OddLeafStates
public import SymPlGH.Decision.Compile.Flat
public import SymPlGH.Decision.Diagram.FlatList

/-!
# The pull back of a tested pair into a list of letters, read on flat columns (Section 44)

See Section 44.

* `IsPaletteMap.mem_homSpan`: a palette map is a generated map;
* `pairPull`, `isPaletteMap_pairPull`, `pairPull_apply`: the encodings of two letters into two lists, joined and
  identified with a list;
* `idx_append_replicate_iff`: the colour lists of two blocks of `h` coordinates numbered as the lists of `h` copies of
  two colours are the blocks of those copies;
* `flat_pull_eq_matFM`: **a state of a list of letters, read on the lists of two colours at their `h`-fold copies, is
  the flat matrix of its pull back by the copies** of the two letters, when the colours of the letters are numbered as
  the colours of the lists.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Typed

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Decision.Compile
  SymPlGH.Decision.Diagram
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {emb : P.field.K →+* ℂ}

/-- **A palette map is a generated map**: a nonzero multiple of the reading of a typed diagram. -/
theorem IsPaletteMap.mem_homSpan {X Y : Word (Letter R)} {M : Mat (fun _ : Letter R => q) X Y}
    (h : IsPaletteMap emb M) : M ∈ (typedAlphabet R emb).homSpan X Y := by
  obtain ⟨F, κ, hκ, e⟩ := h
  have hM : M = κ⁻¹ • (typedAlphabet R emb).read' F := by rw [e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [hM]
  exact Submodule.smul_mem _ _ ((typedAlphabet R emb).read_mem F)

/-- **The pull back of a pair of letters into a list**: the encodings `A`, `B` of the two letters into two lists,
joined and identified with a list. -/
def pairPull {l₁ l₂ l : List (Letter R)} (hl : l₁ ++ l₂ = l)
    (A : Matrix (Index (fun _ : Letter R => q) (lstWord l₁)) (Fin q) ℂ)
    (B : Matrix (Index (fun _ : Letter R => q) (lstWord l₂)) (Fin q) ℂ) :
    Matrix (Index (fun _ : Letter R => q) (lstWord l)) (Fin q × Fin q) ℂ :=
  ofEquiv (lstCast hl) * (ofEquiv (lstAppend l₁ l₂).symm * (A ⊗ₖ B))

/-- **The pull back of a pair of letters is a palette map** when the two encodings are. -/
theorem isPaletteMap_pairPull {l₁ l₂ l : List (Letter R)} (hl : l₁ ++ l₂ = l) {a b : Letter R}
    {A : Matrix (Index (fun _ : Letter R => q) (lstWord l₁)) (Fin q) ℂ}
    {B : Matrix (Index (fun _ : Letter R => q) (lstWord l₂)) (Fin q) ℂ}
    (hA : IsPaletteMap emb (X := .letter a) (Y := lstWord l₁) A)
    (hB : IsPaletteMap emb (X := .letter b) (Y := lstWord l₂) B) :
    IsPaletteMap emb (X := .tensor (.letter a) (.letter b)) (Y := lstWord l) (pairPull hl A B) :=
  ((hA.tensor hB).comp (isPaletteMap_lstAppend_symm l₁ l₂)).comp (isPaletteMap_lstCast hl)

/-- Entry formula for the pullback of a tested pair: the product of the entries of `A` and `B` at
    the two halves of the split index. -/
theorem pairPull_apply {l₁ l₂ l : List (Letter R)} (hl : l₁ ++ l₂ = l)
    (A : Matrix (Index (fun _ : Letter R => q) (lstWord l₁)) (Fin q) ℂ)
    (B : Matrix (Index (fun _ : Letter R => q) (lstWord l₂)) (Fin q) ℂ)
    (z : Index (fun _ : Letter R => q) (lstWord l)) (x₁ x₂ : Fin q) :
    pairPull hl A B z (x₁, x₂) = A (lstAppend l₁ l₂ ((lstCast hl).symm z)).1 x₁ *
      B (lstAppend l₁ l₂ ((lstCast hl).symm z)).2 x₂ := by
  rw [pairPull, ofEquiv_mul, ofEquiv_mul]
  rfl

section Flat

variable {C : Type} [Fintype C] [ColNum C] [Nonempty C]

/-- **Two blocks of `h` colours numbered as `h` copies of two colours are those copies.** -/
theorem idx_append_replicate_iff (col : Fin q ≃ C) {h : ℕ} (cs₁ cs₂ : List (Fin q)) (h₁ : cs₁.length = h)
    (h₂ : cs₂.length = h) (x₁ x₂ : Fin q) :
    idx ((cs₁ ++ cs₂).map col) = idx (List.replicate h (col x₁) ++ List.replicate h (col x₂)) ↔
      (∀ c ∈ cs₁, c = x₁) ∧ (∀ c ∈ cs₂, c = x₂) := by
  have hlen : ((cs₁ ++ cs₂).map col).length = (List.replicate h (col x₁) ++ List.replicate h (col x₂)).length := by
    simp [h₁, h₂]
  constructor
  · intro hi
    have e1 := dec_idx ((cs₁ ++ cs₂).map col)
    rw [hi, hlen, dec_idx] at e1
    rw [List.map_append] at e1
    obtain ⟨e₁, e₂⟩ := List.append_inj e1.symm (by simp [h₁])
    refine ⟨fun c hc => col.injective ?_, fun c hc => col.injective ?_⟩
    · exact (List.eq_replicate_iff.mp e₁).2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · exact (List.eq_replicate_iff.mp e₂).2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · rintro ⟨hc₁, hc₂⟩
    congr 1
    rw [List.map_append]
    congr 1
    · refine List.eq_replicate_iff.mpr ⟨by simp [h₁], fun t ht => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      rw [hc₁ c hc]
    · refine List.eq_replicate_iff.mpr ⟨by simp [h₂], fun t ht => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
      rw [hc₂ c hc]

/-- **A state of a list of letters read on the lists of two colours at their `h`-fold copies is the flat matrix of its
pull back by the copies of two letters** (Section 44), when the colours of the letters are numbered
as the colours of the
lists: the copy of a letter is one exactly at the constant colour lists. -/
theorem flat_pull_eq_matFM [DecidableEq C] (col : Fin q ≃ C) (hcol : ∀ x : Fin q, (ColNum.num (col x) : ℕ) = x)
    (hq : Fintype.card C = q) {l₁ l₂ l : List (Letter R)} (hl : l₁ ++ l₂ = l) {h : ℕ} (h₁ : l₁.length = h)
    (h₂ : l₂.length = h) (a b : Letter R) (Ψ : Matrix (Index (fun _ : Letter R => q) (lstWord l)) Unit ℂ) :
    SymPlGH.Decision.Diagram.flat (C := C) 2 0 (fun ys _ => ∑ z,
        (if idx ((lstColours l z).map col) = idx (ys.flatMap (List.replicate h)) then (1 : ℂ) else 0) * Ψ z ()) =
      matFM (dim := fun _ : Letter R => q) (X := .empty) (Y := .tensor (.letter a) (.letter b))
        ((pairPull hl (lstCopy l₁) (lstCopy l₂))ᴴ * Ψ) := by
  have hbox : Fintype.card C ^ 2 = wsize (fun _ : Letter R => q) (.tensor (.letter a) (.letter b)) := by
    rw [wsize_tensor, wsize_letter, wsize_letter, hq, sq]
  refine Boxed.ext ((boxed_flat 2 0 _).mono hbox ?_) (boxed_matFM _) fun i hi j hj => ?_
  · rw [pow_zero, wsize_empty]
  have hj0 : j = 0 := by rw [wsize_empty] at hj; omega
  subst hj0
  have hq0 : 0 < q := by rw [← hq]; exact Fintype.card_pos
  have hiq : i < q * q := by rw [wsize_tensor, wsize_letter, wsize_letter] at hi; exact hi
  set x₁ : Fin q := ⟨i / q, Nat.div_lt_of_lt_mul hiq⟩ with hx₁
  set x₂ : Fin q := ⟨i % q, Nat.mod_lt _ hq0⟩ with hx₂
  have hidx : idx [col x₁, col x₂] = i := by
    show (ColNum.num (col x₁) : ℕ) * Fintype.card C ^ 1 + ((ColNum.num (col x₂) : ℕ) * Fintype.card C ^ 0 + 0) = i
    rw [hcol, hcol, hq, pow_one, pow_zero, mul_one, add_zero]
    exact Nat.div_add_mod' i q
  have hdec : dec (C := C) 2 i = [col x₁, col x₂] := by
    rw [← hidx]
    exact dec_idx [col x₁, col x₂]
  have hiC : i < Fintype.card C ^ 2 := by rw [hbox]; exact hi
  simp only [SymPlGH.Decision.Diagram.flat]
  rw [ite_eq_left ⟨hiC, by rw [pow_zero]; exact Nat.one_pos⟩, hdec, matFM_apply _ _ _ hi hj, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  show (if idx ((lstColours l z).map col) = idx ([col x₁, col x₂].flatMap (List.replicate h)) then (1 : ℂ) else 0) *
      Ψ z () = star (pairPull hl (lstCopy l₁) (lstCopy l₂) z (x₁, x₂)) * Ψ z ()
  have hcols : lstColours l z = lstColours l₁ (lstAppend l₁ l₂ ((lstCast hl).symm z)).1 ++
      lstColours l₂ (lstAppend l₁ l₂ ((lstCast hl).symm z)).2 := by
    rw [← lstColours_lstCast_symm hl z, lstColours_append]
  have hlen₁ := (length_lstColours l₁ (lstAppend l₁ l₂ ((lstCast hl).symm z)).1).trans h₁
  have hlen₂ := (length_lstColours l₂ (lstAppend l₁ l₂ ((lstCast hl).symm z)).2).trans h₂
  have key := idx_append_replicate_iff col _ _ hlen₁ hlen₂ x₁ x₂
  have hflat : [col x₁, col x₂].flatMap (List.replicate h) =
      List.replicate h (col x₁) ++ List.replicate h (col x₂) := by
    simp
  rw [pairPull_apply, lstCopy_apply, lstCopy_apply, hcols, hflat]
  simp only [key]
  by_cases e₁ : ∀ c ∈ lstColours l₁ (lstAppend l₁ l₂ ((lstCast hl).symm z)).1, c = x₁ <;>
    by_cases e₂ : ∀ c ∈ lstColours l₂ (lstAppend l₁ l₂ ((lstCast hl).symm z)).2, c = x₂
  · rw [ite_eq_left ⟨e₁, e₂⟩, ite_eq_left e₂, ite_eq_left e₁]
    simp
  · simp [e₂]
  · simp [e₁]
  · simp [e₁]

end Flat

end SymPlGH.Evaluation.Odd.Typed
