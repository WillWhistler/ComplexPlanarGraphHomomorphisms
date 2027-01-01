module

public import SymPlGH.Evaluation.Summation.TupleRecoding
public import SymPlGH.Problem.ScaledRecordFamily

/-!
# Marginals of records onto selected variables

See Section 14 with Section 12 (closure of the numerical family under sums over variables and
reindexing). A record on `N` variables is read on `m` selected variables by summing over all
other variables (`marginal`). The marginal has the same total sum (`sum_marginal`), lies in every
closed record family containing the record (`marginal_mem`), and commutes with the reading on
blocks of labels (`blockRecord_marginal`).

The even record (Lemma 14.34) is the marginal of the record of the expanded expression onto the
variables of the strand starts and of the occurrences: the other labels are determined by these
on the consistent labellings and the record vanishes off them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Problem.CaiChen
open scoped BigOperators Classical

variable {α K : Type} [Fintype α] [DecidableEq α] [AddCommMonoid K]

/-- **The marginal** of a record onto the variables selected by `sel`: the sum over all tuples
whose selected entries are `y`. -/
def marginal {N m : ℕ} (sel : Fin m ↪ Fin N) (F : (Fin N → α) → K) (y : Fin m → α) : K :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin N → α => z ∘ sel = y), F z

/-- **The marginal has the total sum of the record.** -/
theorem sum_marginal {N m : ℕ} (sel : Fin m ↪ Fin N) (F : (Fin N → α) → K) :
    ∑ y, marginal sel F y = ∑ z, F z := by
  unfold marginal
  exact Finset.sum_fiberwise Finset.univ (fun z : Fin N → α => z ∘ sel) F

/-- A reordering of the variables putting the selected ones first. -/
def selectFirst {N m : ℕ} (sel : Fin m ↪ Fin N) :
    Fin N ≃ Fin (m + Fintype.card {a : Fin N // a ∉ Set.range sel}) :=
  ((Equiv.sumCompl (fun a : Fin N => a ∈ Set.range sel)).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective sel sel.injective).symm
      (Fintype.equivFin {a : Fin N // a ∉ Set.range sel}))).trans finSumFinEquiv

/-- The first-selection map sends the selected variable `sel j` to `j` in the first block. -/
theorem selectFirst_sel {N m : ℕ} (sel : Fin m ↪ Fin N) (j : Fin m) :
    selectFirst sel (sel j) = Fin.castAdd _ j := by
  unfold selectFirst
  simp only [Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self j)]
  simp only [Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
  congr 1
  exact Equiv.ofInjective_symm_apply sel.injective j

/-- The marginal as a sum over the values of the unselected variables, through any reordering
putting the selected variables first. -/
theorem marginal_eq_sum_append {N m r : ℕ} (sel : Fin m ↪ Fin N) (π : Fin N ≃ Fin (m + r))
    (hπ : ∀ j, π (sel j) = Fin.castAdd r j) (F : (Fin N → α) → K) (y : Fin m → α) :
    marginal sel F y = ∑ c : Fin r → α, F (Fin.append y c ∘ π) := by
  unfold marginal
  rw [Finset.sum_filter]
  let e : (Fin m → α) × (Fin r → α) ≃ (Fin N → α) :=
    (Fin.appendEquiv m r).trans (π.arrowCongr (Equiv.refl α)).symm
  have he : ∀ p, e p = Fin.append p.1 p.2 ∘ π := fun p => by
    funext i
    simp [e, Equiv.arrowCongr]
  rw [← Fintype.sum_equiv e (fun p => if (Fin.append p.1 p.2 ∘ π) ∘ sel = y then
      F (Fin.append p.1 p.2 ∘ π) else 0) _ (fun p => by rw [he])]
  rw [Fintype.sum_prod_type]
  have sel_part : ∀ (a : Fin m → α) (c : Fin r → α), (Fin.append a c ∘ π) ∘ sel = a := by
    intro a c
    funext j
    simp [hπ, Fin.append_left]
  simp only [sel_part]
  rw [Finset.sum_eq_single y]
  · simp
  · intro a _ ne
    simp [ne]
  · intro h
    exact absurd (Finset.mem_univ y) h

variable {d : ℕ} {P : SymPlGH.Statement.Presentation d}

/-- Summing a member of a closed family over its last `r` variables stays in the family. -/
theorem sum_append_mem (family : ClosedRecordFamily P) :
    ∀ (r : ℕ) {n : ℕ} {f : (Fin (n + r) → Fin d) → P.K}, f ∈ family.functions (n + r) →
      (fun a : Fin n → Fin d => ∑ c : Fin r → Fin d, f (Fin.append a c)) ∈ family.functions n
  | 0, n, f, mem => by
      have h := family.reindex mem (Fin.cast (Nat.add_zero n).symm)
      refine (congrArg (· ∈ family.functions n) ?_).mp h
      funext a
      simp only [Finset.univ_unique, Finset.sum_singleton]
      congr 1
      funext i
      simp [Fin.append_right_nil a _ rfl]
  | r + 1, n, f, mem => by
      have last := family.sumLast (n := n + r) mem
      have recursed := sum_append_mem family r last
      refine (congrArg (· ∈ family.functions n) ?_).mp recursed
      funext a
      rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (r + 1) => Fin d))
        (fun p => f (Fin.append a (Fin.snoc p.2 p.1))) _ (fun p => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.append_snoc]

/-- **Marginals of members are members** (Lemma 12.1: closure under reindexing and sums over
variables). -/
theorem marginal_mem (family : ClosedRecordFamily P) {N m : ℕ} (sel : Fin m ↪ Fin N)
    {F : (Fin N → Fin d) → P.K} (mem : F ∈ family.functions N) :
    marginal sel F ∈ family.functions m := by
  have reindexed := family.reindex mem (selectFirst sel)
  have summed := sum_append_mem family _ reindexed
  refine (congrArg (· ∈ family.functions m) ?_).mp summed
  funext y
  exact (marginal_eq_sum_append sel (selectFirst sel) (selectFirst_sel sel) F y).symm


section Blocks

variable {d D N m : ℕ} (s : Fin N → ℕ) (β : ∀ j, Fin D → Option (Fin (s j) → Fin d))

/-- The block coordinates of the selected variables inside the block coordinates of all
variables. -/
def blockSelect (sel : Fin m ↪ Fin N) : Fin (∑ j, s (sel j)) ↪ Fin (∑ j, s j) :=
  (finSigmaFinEquiv.symm.toEmbedding.trans
    (Function.Embedding.sigmaMap sel fun j => Function.Embedding.refl (Fin (s (sel j))))).trans
    finSigmaFinEquiv.toEmbedding

/-- The block selection sends entry `i` of block `j` to entry `i` of block `sel j`. -/
theorem blockSelect_apply (sel : Fin m ↪ Fin N) (j : Fin m) (i : Fin (s (sel j))) :
    blockSelect s sel (finSigmaFinEquiv ⟨j,i⟩) = finSigmaFinEquiv ⟨sel j,i⟩ := by
  simp [blockSelect, Function.Embedding.sigmaMap]
  rfl

variable {s β}

/-- Block `j` of the selected tuple is block `sel j` of the original tuple. -/
theorem blocksOf_select (sel : Fin m ↪ Fin N) (T : Fin (∑ j, s j) → Fin d) (j : Fin m) :
    blocksOf (fun j => s (sel j)) (T ∘ blockSelect s sel) j = blocksOf s T (sel j) := by
  funext i
  simp [blocksOf, blockSelect_apply]

/-- A block record is a sum over the codes decoding to the tuple. -/
theorem blockRecord_eq_sum {K : Type} [AddCommMonoid K]
    (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') (r : (Fin N → Fin D) → K)
    (T : Fin (∑ j, s j) → Fin d) :
    blockRecord s β r T = ∑ z, if Decodes s β z T then r z else 0 := by
  unfold blockRecord
  split_ifs with h
  · rw [Finset.sum_eq_single (Classical.choose h)]
    · simp [Classical.choose_spec h]
    · intro z _ ne
      split_ifs with dz
      · exact absurd (Decodes.unique inj dz (Classical.choose_spec h)) ne
      · rfl
    · intro absent
      exact absurd (Finset.mem_univ _) absent
  · symm
    refine Finset.sum_eq_zero fun z _ => ?_
    split_ifs with dz
    · exact absurd ⟨z,dz⟩ h
    · rfl

/-- **Block reading commutes with marginals**: when the decoders are injective and the record
vanishes at undecodable codes, the block record of the marginal onto `sel` is the marginal of the
block record onto the blocks of the selected variables. -/
theorem blockRecord_marginal {K : Type} [AddCommMonoid K]
    (inj : ∀ j a a' x, β j a = some x → β j a' = some x → a = a') (sel : Fin m ↪ Fin N)
    (F : (Fin N → Fin D) → K) (support : ∀ z, F z ≠ 0 → ∀ j, ∃ x, β j (z j) = some x)
    (t : Fin (∑ j, s (sel j)) → Fin d) :
    blockRecord (fun j => s (sel j)) (fun j => β (sel j)) (marginal sel F) t =
      marginal (blockSelect s sel) (blockRecord s β F) t := by
  have injSel : ∀ (j : Fin m) a a' x, β (sel j) a = some x → β (sel j) a' = some x → a = a' :=
    fun j => inj (sel j)
  have pull : ∀ (q : Prop) [Decidable q] {ι : Type} [Fintype ι] (f : ι → K),
      (if q then ∑ i, f i else 0) = ∑ i, if q then f i else 0 := by
    intro q _ ι _ f
    split_ifs <;> simp
  rw [blockRecord_eq_sum injSel]
  unfold marginal
  simp only [Finset.sum_filter, blockRecord_eq_sum inj, pull]
  rw [Finset.sum_comm (f := fun y z => if Decodes (fun j => s (sel j)) (fun j => β (sel j)) y t then
      (if z ∘ sel = y then F z else 0) else 0)]
  rw [Finset.sum_comm (f := fun T z => if T ∘ blockSelect s sel = t then
      (if Decodes s β z T then F z else 0) else 0)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have left : (∑ y, if Decodes (fun j => s (sel j)) (fun j => β (sel j)) y t then
      (if z ∘ sel = y then F z else 0) else 0) =
      if Decodes (fun j => s (sel j)) (fun j => β (sel j)) (z ∘ sel) t then F z else 0 := by
    rw [Finset.sum_eq_single (z ∘ sel)]
    · simp
    · intro y _ ne
      split_ifs with h1 h2
      · exact absurd h2.symm ne
      · rfl
      · rfl
    · intro absent
      exact absurd (Finset.mem_univ _) absent
  rw [left]
  by_cases zero : F z = 0
  · simp [zero]
  choose blocks hblocks using support z zero
  let T₀ := expand z blocks hblocks
  have dec₀ : Decodes s β z T₀ := fun j => by rw [blocksOf_expand]; exact hblocks j
  have only : ∀ T, Decodes s β z T → T = T₀ := by
    intro T dT
    apply eq_of_blocksOf
    intro j
    have e1 := dT j
    rw [dec₀ j] at e1
    exact (Option.some.inj e1).symm
  have iff : T₀ ∘ blockSelect s sel = t ↔
      Decodes (fun j => s (sel j)) (fun j => β (sel j)) (z ∘ sel) t := by
    constructor
    · intro same j
      change β (sel j) (z (sel j)) = some (blocksOf (fun j => s (sel j)) t j)
      rw [← same,blocksOf_select]
      exact dec₀ (sel j)
    · intro dt
      apply eq_of_blocksOf
      intro j
      rw [blocksOf_select]
      have e1 := dt j
      change β (sel j) (z (sel j)) = _ at e1
      rw [dec₀ (sel j)] at e1
      exact Option.some.inj e1
  rw [Finset.sum_eq_single T₀]
  · by_cases h : T₀ ∘ blockSelect s sel = t
    · simp [h, iff.mp h, dec₀]
    · have h' : ¬ Decodes (fun j => s (sel j)) (fun j => β (sel j)) (z ∘ sel) t := fun h' => h (iff.mpr h')
      simp [h, h']
  · intro T _ ne
    split_ifs with h1 h2
    · exact absurd (only T h2) ne
    · rfl
    · rfl
  · intro absent
    exact absurd (Finset.mem_univ _) absent

end Blocks

end SymPlGH.Evaluation.Summation
