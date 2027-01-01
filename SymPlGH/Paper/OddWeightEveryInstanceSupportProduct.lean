module

public import SymPlGH.Paper.OddWeightEveryInstanceFrames
public import SymPlGH.Evaluation.Summation.TupleRecoding
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Set

/-!
# A support witness of a product of block records

A table on a concatenation of blocks of labels, `F(z) = ∏_i F_i(z_i)`, read on blocks of letters
(`blockRecord`), is the product of the block records of the factors on the concatenated blocks of
letters. Its support is the product of the supports of the factors, and a support witness of it
is formed from support witnesses of the factors: the unary markers concatenated, and the product
rows of `productRows`.

* `nested_val`: a letter of a code of a label of the `i`-th factor sits at the same place of the
  concatenation whether the letters are grouped by labels or by factors;
* `blockRecord_prod_ne_zero_iff`: the support of the product is the product of the supports;
* `isSupportWitness_prod`: the support witness of the product from those of the factors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open scoped BigOperators Classical
open SymPlGH.Core SymPlGH.Evaluation.Summation

section Nested

variable {m : ℕ} (n : Fin m → ℕ) (W : Fin (∑ i, n i) → ℕ)

/-- The sizes of the codes of the labels of the `i`-th factor. -/
abbrev innerW (i : Fin m) : Fin (n i) → ℕ := fun j => W (finSigmaFinEquiv ⟨i, j⟩)

/-- The number of letters of the `i`-th factor. -/
abbrev factorLetters (i : Fin m) : ℕ := ∑ j, innerW n W i j

theorem sum_nested : ∑ k, W k = ∑ i, factorLetters n W i := by
  rw [← Fintype.sum_equiv finSigmaFinEquiv (fun s => W (finSigmaFinEquiv s)) W (fun _ => rfl),
    Fintype.sum_sigma]

/-- The place of a letter, grouped by factors, read grouped by labels. -/
private def regroup (p : Fin (∑ i, factorLetters n W i)) : Fin (∑ k, W k) :=
  let a := finSigmaFinEquiv.symm p
  let b := finSigmaFinEquiv.symm a.2
  finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨a.1, b.1⟩, b.2⟩ : (k : Fin (∑ i, n i)) × Fin (W k))

private theorem regroup_apply (i : Fin m) (j : Fin (n i)) (l : Fin (W (finSigmaFinEquiv ⟨i, j⟩))) :
    regroup n W (finSigmaFinEquiv ⟨i, finSigmaFinEquiv (⟨j, l⟩ : (j : Fin (n i)) × Fin (innerW n W i j))⟩) =
      finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨i, j⟩, l⟩ : (k : Fin (∑ i, n i)) × Fin (W k)) := by
  simp only [regroup]
  rw [Equiv.symm_apply_apply]
  dsimp only
  rw [Equiv.symm_apply_apply]

private theorem regroup_strictMono : StrictMono (regroup n W) := by
  intro p p' hpp
  obtain ⟨⟨i, mm⟩, rfl⟩ := finSigmaFinEquiv.surjective p
  obtain ⟨⟨i', mm'⟩, rfl⟩ := finSigmaFinEquiv.surjective p'
  obtain ⟨⟨j, l⟩, rfl⟩ := finSigmaFinEquiv.surjective mm
  obtain ⟨⟨j', l'⟩, rfl⟩ := finSigmaFinEquiv.surjective mm'
  erw [regroup_apply, regroup_apply]
  change (finSigmaFinEquiv _).val < (finSigmaFinEquiv _).val
  change (finSigmaFinEquiv _).val < (finSigmaFinEquiv _).val at hpp
  rw [fse_lt_iff] at hpp
  erw [fse_lt_iff]
  rcases hpp with hii | ⟨rfl, hjl⟩
  · exact Or.inl (by erw [fse_lt_iff]; exact Or.inl hii)
  · erw [fse_lt_iff] at hjl
    rcases hjl with hjj | ⟨rfl, hll⟩
    · exact Or.inl (by erw [fse_lt_iff]; exact Or.inr ⟨rfl, hjj⟩)
    · exact Or.inr ⟨rfl, hll⟩

private theorem regroup_surjective : Function.Surjective (regroup n W) := by
  intro k
  obtain ⟨⟨k', l⟩, rfl⟩ := finSigmaFinEquiv.surjective k
  obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k'
  exact ⟨_, regroup_apply n W i j l⟩

/-- **A letter of a code of a label of a factor sits at the same place whether the letters are
grouped by labels or by factors.** -/
theorem nested_val (i : Fin m) (j : Fin (n i)) (l : Fin (W (finSigmaFinEquiv ⟨i, j⟩))) :
    (finSigmaFinEquiv (⟨finSigmaFinEquiv ⟨i, j⟩, l⟩ : (k : Fin (∑ i, n i)) × Fin (W k))).val =
      (finSigmaFinEquiv (⟨i, finSigmaFinEquiv (⟨j, l⟩ : (j : Fin (n i)) × Fin (innerW n W i j))⟩ :
        (i : Fin m) × Fin (factorLetters n W i))).val := by
  rw [← regroup_apply]
  exact Fin.coe_orderIso_apply
    (StrictMono.orderIsoOfSurjective (regroup n W) (regroup_strictMono n W) (regroup_surjective n W)) _

end Nested

section Product

variable {K : Type} [CommMonoidWithZero K] [NoZeroDivisors K] [Nontrivial K]
variable {d D m : ℕ} (n : Fin m → ℕ) (W : Fin (∑ i, n i) → ℕ)
  (β : ∀ k, Fin D → Option (Fin (W k) → Fin d))

omit [NoZeroDivisors K] [Nontrivial K] in
theorem blockRecord_ne_zero_iff {M : ℕ} {s : Fin M → ℕ} {γ : ∀ j, Fin D → Option (Fin (s j) → Fin d)}
    (inj : ∀ j a a' x, γ j a = some x → γ j a' = some x → a = a') (r : (Fin M → Fin D) → K)
    (t : Fin (∑ j, s j) → Fin d) :
    blockRecord s γ r t ≠ 0 ↔ ∃ z, Decodes s γ z t ∧ r z ≠ 0 := by
  unfold blockRecord
  constructor
  · intro h
    split_ifs at h with hz
    · exact ⟨_, Classical.choose_spec hz, h⟩
    · exact absurd rfl h
  · rintro ⟨z, hz, hr⟩
    have hex : ∃ z, Decodes s γ z t := ⟨z, hz⟩
    have e : Classical.choose hex = z := Decodes.unique inj (Classical.choose_spec hex) hz
    rw [dite_eq_left hex, e]
    exact hr

/-- The letters of a tuple grouped by factors. -/
def regrouped (t : Fin (∑ k, W k) → Fin d) : Fin (∑ i, factorLetters n W i) → Fin d :=
  fun p => t (Fin.cast (sum_nested n W).symm p)

theorem blocksOf_regrouped (t : Fin (∑ k, W k) → Fin d) (i : Fin m) (j : Fin (n i)) :
    blocksOf W t (finSigmaFinEquiv ⟨i, j⟩) =
      blocksOf (innerW n W i) (slice (factorLetters n W) (regrouped n W t) i) j := by
  funext l
  simp only [blocksOf, slice, regrouped]
  congr 1
  exact Fin.ext (nested_val n W i j l)

/-- **The support of a product of tables is the product of the supports of the factors.** -/
theorem blockRecord_prod_ne_zero_iff
    (inj : ∀ k a a' x, β k a = some x → β k a' = some x → a = a')
    (F : ∀ i, (Fin (n i) → Fin D) → K) (t : Fin (∑ k, W k) → Fin d) :
    blockRecord W β (fun z => ∏ i, F i (fun j => z (finSigmaFinEquiv ⟨i, j⟩))) t ≠ 0 ↔
      productRelation (factorLetters n W)
        (fun i v => blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i) v ≠ 0)
        (regrouped n W t) := by
  rw [blockRecord_ne_zero_iff inj]
  unfold productRelation
  have hi : ∀ i (v : Fin (factorLetters n W i) → Fin d),
      blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i) v ≠ 0 ↔
        ∃ z, Decodes (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) z v ∧ F i z ≠ 0 :=
    fun i v => blockRecord_ne_zero_iff (fun j => inj (finSigmaFinEquiv ⟨i, j⟩)) (F i) v
  simp only [hi]
  constructor
  · rintro ⟨z, hz, hF⟩ i
    refine ⟨fun j => z (finSigmaFinEquiv ⟨i, j⟩), fun j => ?_, ?_⟩
    · rw [← blocksOf_regrouped]; exact hz _
    · exact (Finset.prod_ne_zero_iff.mp hF) i (Finset.mem_univ _)
  · intro h
    choose z hz hF using h
    refine ⟨glue n z, fun k => ?_, ?_⟩
    · obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      have := hz i j
      rw [← blocksOf_regrouped] at this
      have hg : glue n z (finSigmaFinEquiv ⟨i, j⟩) = z i j := congrFun (slice_glue n z i) j
      rw [hg]
      exact this
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      have e : (fun j => glue n z (finSigmaFinEquiv ⟨i, j⟩)) = z i := slice_glue n z i
      rw [e]
      exact hF i

/-- A Mal'tsev frame along an equality of arities. -/
theorem malTsevFrame_cast {α : Type} {M M' : ℕ} (h : M = M') (R F : (Fin M → α) → Prop)
    (R' F' : (Fin M' → α) → Prop) (hR : ∀ t, R t ↔ R' (fun p => t (Fin.cast h.symm p)))
    (hF : ∀ t, F t ↔ F' (fun p => t (Fin.cast h.symm p))) (frame : MalTsevFrame R' F') :
    MalTsevFrame R F := by
  subst h
  have eR : R = R' := funext fun t => propext ((hR t).trans (by rfl))
  have eF : F = F' := funext fun t => propext ((hF t).trans (by rfl))
  subst eR eF
  exact frame

end Product

/-- **A support witness of a product of block records from support witnesses of the factors**: the
unary markers concatenated and the product rows (Section 12: a witness set of a product of
preserved sets from witness sets of the factors). -/
theorem isSupportWitness_prod {L : PlanarCounting.Statement.ExactFieldPresentation} {d D m : ℕ}
    (n : Fin m → ℕ) (W : Fin (∑ i, n i) → ℕ) (β : ∀ k, Fin D → Option (Fin (W k) → Fin d))
    (inj : ∀ k a a' x, β k a = some x → β k a' = some x → a = a')
    (F : ∀ i, (Fin (n i) → Fin D) → L.K) (wit : Fin m → List Unit × List (List (Fin d)))
    (hwit : ∀ i, IsSupportWitness L
      (blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i)) (wit i)) :
    IsSupportWitness L (blockRecord W β (fun z => ∏ i, F i (fun j => z (finSigmaFinEquiv ⟨i, j⟩))))
      ((List.ofFn fun i => (wit i).1).flatten, productRows (fun i => (wit i).2)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (List.ofFn fun i => (wit i).1).flatten.length = _
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, sum_nested n W]
    exact Finset.sum_congr rfl (fun i _ => (hwit i).arity)
  · intro row hrow
    rw [productRows_length (fun i => (wit i).2) (fun i => (hwit i).rowLengths) row hrow, sum_nested n W]
  · refine malTsevFrame_cast (sum_nested n W) _ _
      (productRelation (factorLetters n W)
        (fun i v => blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i) v ≠ 0))
      (fun t => List.ofFn t ∈ productRows (fun i => (wit i).2))
      (fun t => blockRecord_prod_ne_zero_iff n W β inj F t) (fun t => ?_)
      (productRows_frame _ _ (fun i => (hwit i).rowLengths) (fun i => (hwit i).frame))
    change List.ofFn t ∈ _ ↔ List.ofFn _ ∈ _
    rw [List.ofFn_congr (sum_nested n W) t]

end SymPlGH.Paper.OddWeightEveryInstance
