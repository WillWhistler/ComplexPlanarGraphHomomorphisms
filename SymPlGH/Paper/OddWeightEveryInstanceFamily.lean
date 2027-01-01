module

public import SymPlGH.Paper.OddWeightEveryInstanceSupport

/-!
# One closed family for the tables of every instance (Section 15, Lemma 15.19)

The odd record evaluation fixes one closed family of functions with finitely many rays at the
square arity, which contains, up to a nonzero scalar, the table of every admitted instance read on
the letters (its block record). The same family serves every instance: the block record of the
product of the tables of the components is the product of their block records on disjoint sets of
letters, formed by reindexing and multiplying in the family; the table of a component without an
edge is a scalar; and the table of an instance with a vertex at which the product of the weights
vanishes is zero.

* `blockRecord_prod_eq`: the block record of a product of tables is the product of the block
  records of the factors;
* `prod_slice_mem`: a closed family contains the product of its members on disjoint blocks;
* `everyInstance_member`, `everyInstance_family` (**Lemma 15.19, for every instance**).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Record
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Summation SymPlGH.Core
open scoped BigOperators Classical

section Generic

variable {K : Type} [CommMonoidWithZero K] [NoZeroDivisors K] [Nontrivial K]

omit [NoZeroDivisors K] [Nontrivial K] in
theorem blockRecord_eq_of_decodes {d D M : ℕ} {s : Fin M → ℕ} {γ : ∀ j, Fin D → Option (Fin (s j) → Fin d)}
    (inj : ∀ j a a' x, γ j a = some x → γ j a' = some x → a = a') (r : (Fin M → Fin D) → K)
    {t : Fin (∑ j, s j) → Fin d} {z : Fin M → Fin D} (hz : Decodes s γ z t) :
    blockRecord s γ r t = r z := by
  have hex : ∃ z, Decodes s γ z t := ⟨z, hz⟩
  unfold blockRecord
  rw [dite_eq_left hex, Decodes.unique inj (Classical.choose_spec hex) hz]

omit [NoZeroDivisors K] [Nontrivial K] in
theorem blockRecord_eq_zero_of_not {d D M : ℕ} {s : Fin M → ℕ} {γ : ∀ j, Fin D → Option (Fin (s j) → Fin d)}
    (r : (Fin M → Fin D) → K) {t : Fin (∑ j, s j) → Fin d} (h : ¬ ∃ z, Decodes s γ z t) :
    blockRecord s γ r t = 0 := by
  unfold blockRecord
  rw [dite_eq_right h]

omit [NoZeroDivisors K] [Nontrivial K] in
/-- **The block record of a product of tables is the product of the block records of the factors.** -/
theorem blockRecord_prod_eq {d D m : ℕ} (n : Fin m → ℕ) (W : Fin (∑ i, n i) → ℕ)
    (β : ∀ k, Fin D → Option (Fin (W k) → Fin d))
    (inj : ∀ k a a' x, β k a = some x → β k a' = some x → a = a')
    (F : ∀ i, (Fin (n i) → Fin D) → K) (t : Fin (∑ k, W k) → Fin d) :
    blockRecord W β (fun z => ∏ i, F i (fun j => z (finSigmaFinEquiv ⟨i, j⟩))) t =
      ∏ i, blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i)
        (slice (factorLetters n W) (regrouped n W t) i) := by
  by_cases hex : ∃ z, Decodes W β z t
  · obtain ⟨z, hz⟩ := hex
    rw [blockRecord_eq_of_decodes inj _ hz]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    refine (blockRecord_eq_of_decodes (fun j => inj (finSigmaFinEquiv ⟨i, j⟩)) (F i) ?_).symm
    intro j
    rw [← blocksOf_regrouped]
    exact hz _
  · rw [blockRecord_eq_zero_of_not _ hex]
    by_contra hne
    have hall : ∀ i, ∃ z, Decodes (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) z
        (slice (factorLetters n W) (regrouped n W t) i) := by
      intro i
      by_contra hi
      apply hne
      apply (Finset.prod_eq_zero (Finset.mem_univ i) (blockRecord_eq_zero_of_not _ hi)).symm
    choose z hz using hall
    apply hex
    refine ⟨glue n z, fun k => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    have := hz i j
    rw [← blocksOf_regrouped] at this
    have hg : glue n z (finSigmaFinEquiv ⟨i, j⟩) = z i j := congrFun (slice_glue n z i) j
    rw [hg]
    exact this

/-- **A closed family contains the product of its members on disjoint blocks of variables.** -/
theorem prod_slice_mem {d : ℕ} {P : SymPlGH.Statement.Presentation d} (Fam : ClosedRecordFamily P)
    {m : ℕ} (N : Fin m → ℕ) (g : ∀ i, (Fin (N i) → Fin d) → P.K) (hg : ∀ i, g i ∈ Fam.functions (N i)) :
    (fun t : Fin (∑ i, N i) → Fin d => ∏ i, g i (slice N t i)) ∈ Fam.functions (∑ i, N i) := by
  have e : (fun t : Fin (∑ i, N i) → Fin d => ∏ i, g i (slice N t i)) =
      ∏ i, (fun t : Fin (∑ i, N i) → Fin d => g i (t ∘ fun j => finSigmaFinEquiv ⟨i, j⟩)) := by
    funext t
    rw [Finset.prod_apply]
    rfl
  rw [e]
  refine Finset.prod_induction _ (· ∈ Fam.functions (∑ i, N i)) (fun a b ha hb => Fam.mul ha hb)
    (Fam.one _) (fun i _ => Fam.reindex (hg i) _)

end Generic

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} (E : OddRecordEvaluation D period)

/-- The block record of the table of a component lies in the scaled family, or is zero. -/
theorem part_member (y : Part E) :
    blockRecord (fun j => E.width ((componentData E y.val).2.2 j))
        (fun j => E.decode ((componentData E y.val).2.2 j)) (componentData E y.val).2.1 = 0 ∨
      blockRecord (fun j => E.width ((componentData E y.val).2.2 j))
        (fun j => E.decode ((componentData E y.val).2.2 j)) (componentData E y.val).2.1 ∈
        E.family.scaled.functions (∑ j, E.width ((componentData E y.val).2.2 j)) := by
  by_cases h : IsAdmitted E y.val
  · rw [componentData_of_admitted E y.val h]
    exact E.member _
  · rw [componentData_of_not_admitted E y.val h]
    have hval : ∀ t, blockRecord (fun j : Fin 0 => E.width (Fin.elim0 j)) (fun j => E.decode (Fin.elim0 j))
        (fun _ : Fin 0 → Fin E.d => instanceValue E y.val) t = instanceValue E y.val := fun t =>
      blockRecord_eq_of_decodes (fun j => j.elim0) _ (z := Fin.elim0) (fun j => j.elim0)
    by_cases hc : instanceValue E y.val = 0
    · left
      funext t
      rw [hval, hc]
      rfl
    · right
      refine ⟨instanceValue E y.val, hc, fun _ => 1, E.family.one _, ?_⟩
      funext t
      rw [hval]
      change _ = instanceValue E y.val * 1
      rw [mul_one]

/-- **Lemma 15.19 (Family), for every instance**: the block record of the table of every instance is
zero or lies in the scaled closed family of the odd record evaluation. -/
theorem everyInstance_member (x : Instance E) :
    blockRecord (fun k => E.width (everyInstanceKind E x k)) (fun k => E.decode (everyInstanceKind E x k))
        (everyInstanceTable E x) = 0 ∨
      blockRecord (fun k => E.width (everyInstanceKind E x k)) (fun k => E.decode (everyInstanceKind E x k))
        (everyInstanceTable E x) ∈ E.family.scaled.functions (∑ k, E.width (everyInstanceKind E x k)) := by
  unfold everyInstanceTable everyInstanceKind everyInstanceArity
  by_cases h : IsAdmitted E x
  · rw [everyInstanceTable_of_admitted E x h]
    exact E.member _
  · rw [everyInstanceTable_of_not_admitted E x h]
    let n : Fin x.val.graph.completionComponentParts.length → ℕ :=
      fun i => (componentData E (component E x i)).1
    let κ : Fin (∑ i, n i) → Fin E.kinds := (productData E x).2.2
    let F : ∀ i, (Fin (n i) → Fin E.d) → E.L.K := fun i => (componentData E (component E x i)).2.1
    let W : Fin (∑ i, n i) → ℕ := fun k => E.width (κ k)
    let β : ∀ k, Fin E.d → Option (Fin (W k) → Fin E.q) := fun k => E.decode (κ k)
    have hk : ∀ i (j : Fin (n i)), κ (finSigmaFinEquiv ⟨i, j⟩) = (componentData E (component E x i)).2.2 j := by
      intro i j
      change (componentData E (component E x (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).1)).2.2
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, j⟩)).2 = _
      rw [Equiv.symm_apply_apply]
    let G : ∀ i, (Fin (factorLetters n W i) → Fin E.q) → E.L.K := fun i =>
      blockRecord (innerW n W i) (fun j => β (finSigmaFinEquiv ⟨i, j⟩)) (F i)
    have hG : ∀ i, G i = 0 ∨ G i ∈ E.family.scaled.functions (factorLetters n W i) := by
      intro i
      have e : (fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) = fun j => (componentData E (component E x i)).2.2 j :=
        funext (hk i)
      have := part_member E (numberedPart E x i)
      show blockRecord (fun j => E.width ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j))
          (fun j => E.decode ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j)) (F i) = 0 ∨
        blockRecord (fun j => E.width ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j))
          (fun j => E.decode ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j)) (F i) ∈
          E.family.scaled.functions (∑ j, E.width ((fun j => κ (finSigmaFinEquiv ⟨i, j⟩)) j))
      rw [e]
      exact this
    change blockRecord W β (productData E x).2.1 = 0 ∨
      blockRecord W β (productData E x).2.1 ∈ E.family.scaled.functions (∑ k, W k)
    by_cases hz : x.val.HasZeroMarkState
    · left
      have e : (productData E x).2.1 = fun _ => 0 := by funext z; exact ite_eq_left hz
      rw [e]
      funext t
      unfold blockRecord
      split_ifs <;> rfl
    · have e : (productData E x).2.1 = fun z => ∏ i, F i (fun j => z (finSigmaFinEquiv ⟨i, j⟩)) := by
        funext z; exact ite_eq_right hz
      have hprod : blockRecord W β (productData E x).2.1 =
          fun t => ∏ i, G i (slice (factorLetters n W) (regrouped n W t) i) := by
        funext t
        exact (congrArg (fun r => blockRecord W β r t) e).trans
          (blockRecord_prod_eq n W β (fun k => E.decode_injective (κ k)) F t)
      rw [hprod]
      by_cases hzero : ∃ i, G i = 0
      · left
        obtain ⟨i, hi⟩ := hzero
        funext t
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)
      · right
        have hmem : ∀ i, G i ∈ E.family.scaled.functions (factorLetters n W i) :=
          fun i => (hG i).resolve_left (fun h0 => hzero ⟨i, h0⟩)
        have := prod_slice_mem E.family.scaled (factorLetters n W) G hmem
        have hre := E.family.scaled.reindex this (Fin.cast (sum_nested n W).symm)
        exact hre

/-- **Lemma 15.19 (Family), for every instance**: one closed family, with finitely many rays at the
square arity, contains up to a nonzero scalar the block record of the table of every instance whose
block record is not zero. -/
theorem everyInstance_family :
    (projectiveRay (E.L.toMatrixValuePresentation E.q).K '' E.family.functions (E.q * E.q)).Finite ∧
      ∀ x : Instance E,
        blockRecord (fun k => E.width (everyInstanceKind E x k)) (fun k => E.decode (everyInstanceKind E x k))
            (everyInstanceTable E x) = 0 ∨
          blockRecord (fun k => E.width (everyInstanceKind E x k))
            (fun k => E.decode (everyInstanceKind E x k)) (everyInstanceTable E x) ∈
            E.family.scaled.functions (∑ k, E.width (everyInstanceKind E x k)) :=
  ⟨E.finite, everyInstance_member E⟩

end SymPlGH.Paper.OddWeightEveryInstance
