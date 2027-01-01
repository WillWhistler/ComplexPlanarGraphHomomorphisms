module

public import SymPlGH.Evaluation.Summation.FoldDenote
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProgramBasics
public import SymPlGH.Even.Direct.Core.CoreListOps
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# The frame of a domain cut by equalities of combining labels

See Section 14 and Lemmas 12.4 and 12.5: `Z_*` is a conjunction of polynomially many conditions `g(i) = i` on slot
images of group words; each condition is the pullback of the equality relation, preserved by `phi_kappa`, and the
conjunction has witness functions, from the equal-value fibres of each slot image, which Lemma 12.4 computes with the
value at a complete assignment as the label.

On a preserved domain `dom`, let the labels `lab (2k)` and `lab (2k + 1)`, `k < K`, combine under the operation (the
label of the combination of three points is the combination of their labels). The domain cut by the equalities
`lab (2k) = lab (2k + 1)` is a fold (`gateDefs`): the domain; for every `k` the fibres of `lab (2k)` at every value
`v`, the fibres of `lab (2k + 1)` at `v` on them, and their union, which is the set where the two labels agree; and the
intersection of these unions. Its relations (`GateRel`) are preserved (`gateRel_preserved`), every label is a
congruence of the relation it is taken on, and the hypotheses of the fold hold (`gateDefs_hyps`), so the fold prints a
frame of the cut domain as its last frame (`gateFrame_for`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record

section Defs

variable (q : ℕ)

/-- The index of the first definition of the block of the equality `k`. -/
def gateStart (k : ℕ) : ℕ := 1 + k * (2 * q + 1)

/-- The fibres of the label `2k` of the domain at every value. -/
def gateFibA (k : ℕ) : FoldDefs q :=
  (List.finRange q).map fun v => (([] : List FramePiece), some ((0, 2 * k, v) : FibreRef q))

/-- The fibres of the label `2k + 1` at every value `v` on the fibre of the label `2k` at `v`. -/
def gateFibB (k : ℕ) : FoldDefs q :=
  (List.finRange q).map fun v => (([] : List FramePiece), some ((gateStart q k + v.val, 2 * k + 1, v) : FibreRef q))

/-- The union of the fibres of the label `2k + 1` on those of the label `2k`. -/
def gateUnion (k : ℕ) : FoldDef q :=
  ((List.finRange q).map fun v => (([] : List ℕ), [gateStart q k + q + v.val]), none)

/-- **The block of the equality `k`**: the fibres of the label `2k` of the domain at every value, the fibres of the
label `2k + 1` on them at the same value, and the union of the latter. -/
def gateBlock (k : ℕ) : FoldDefs q :=
  gateFibA q k ++ gateFibB q k ++ [gateUnion q k]

/-- Each gate block has `2q + 1` definitions. -/
theorem length_gateBlock (k : ℕ) : (gateBlock q k).length = 2 * q + 1 := by
  simp only [gateBlock, gateFibA, gateFibB, List.length_append, List.length_map, List.length_finRange,
    List.length_singleton]
  omega

/-- **The definitions of the domain cut by the equalities**: the domain, the blocks of the equalities `k < K`, and the
intersection of the unions of the blocks. -/
def gateDefs (K : ℕ) : FoldDefs q :=
  ([([], [])], none) :: ((List.range K).flatMap (gateBlock q) ++
    [([([], (List.range K).map fun k => gateStart q k + 2 * q)], none)])

/-- The gate blocks of `K` gates have `K (2q + 1)` definitions. -/
theorem length_flatMap_gateBlock (K : ℕ) : ((List.range K).flatMap (gateBlock q)).length = K * (2 * q + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, length_gateBlock]
      ring

/-- The gate definitions have `K (2q + 1) + 2` entries. -/
theorem length_gateDefs (K : ℕ) : (gateDefs q K).length = K * (2 * q + 1) + 2 := by
  simp only [gateDefs, List.length_cons, List.length_append, length_flatMap_gateBlock, List.length_nil]

end Defs

section Rel

variable {n q : ℕ} (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin q) (K : ℕ)

/-- **The domain cut by the equalities** `lab (2k) = lab (2k + 1)`, `k < K`. -/
def GateDom (z : Fin n → Fin q) : Prop :=
  dom z ∧ ∀ k < K, lab (2 * k) z = lab (2 * k + 1) z

/-- **The relations of the definitions of the cut domain**, by index. -/
def GateRel (j : ℕ) (z : Fin n → Fin q) : Prop :=
  if j = 0 then dom z else
    if (j - 1) / (2 * q + 1) < K then
      if (j - 1) % (2 * q + 1) < q then dom z ∧ (lab (2 * ((j - 1) / (2 * q + 1))) z).val = (j - 1) % (2 * q + 1)
      else if (j - 1) % (2 * q + 1) < 2 * q then
        dom z ∧ (lab (2 * ((j - 1) / (2 * q + 1))) z).val = (j - 1) % (2 * q + 1) - q ∧
          (lab (2 * ((j - 1) / (2 * q + 1)) + 1) z).val = (j - 1) % (2 * q + 1) - q
      else dom z ∧ lab (2 * ((j - 1) / (2 * q + 1))) z = lab (2 * ((j - 1) / (2 * q + 1)) + 1) z
    else GateDom dom lab K z

/-- The relation at index zero is the domain. -/
theorem gateRel_zero : GateRel dom lab K 0 = dom := by
  funext z
  simp [GateRel]

/-- The gate and offset of an index inside a gate block. -/
theorem gateStart_div_mod (k t : ℕ) (ht : t < 2 * q + 1) :
    (gateStart q k + t - 1) / (2 * q + 1) = k ∧ (gateStart q k + t - 1) % (2 * q + 1) = t := by
  have e : gateStart q k + t - 1 = t + (2 * q + 1) * k := by unfold gateStart; ring_nf; omega
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- For `k < K`, the gate relation at index `gateStart q k + v` holds at `z` iff `z` lies in the
    domain and its label `2 * k` is `v`. -/
theorem gateRel_fibreA {k : ℕ} (hk : k < K) (v : Fin q) (z : Fin n → Fin q) :
    GateRel dom lab K (gateStart q k + v.val) z ↔ dom z ∧ lab (2 * k) z = v := by
  obtain ⟨hd, hm⟩ := gateStart_div_mod (q := q) k v.val (by omega)
  have h0 : gateStart q k + v.val ≠ 0 := by unfold gateStart; omega
  simp only [GateRel, h0, ↓reduceIte, hd, hm, hk, v.isLt, Fin.ext_iff]

/-- For `k < K`, the gate relation at index `gateStart q k + q + v` holds at `z` iff `z` lies in
    the domain and its labels `2 * k` and `2 * k + 1` are both `v`. -/
theorem gateRel_fibreB {k : ℕ} (hk : k < K) (v : Fin q) (z : Fin n → Fin q) :
    GateRel dom lab K (gateStart q k + q + v.val) z ↔ dom z ∧ lab (2 * k) z = v ∧ lab (2 * k + 1) z = v := by
  obtain ⟨hd, hm⟩ := gateStart_div_mod (q := q) k (q + v.val) (by omega)
  have h0 : gateStart q k + q + v.val ≠ 0 := by unfold gateStart; omega
  rw [← Nat.add_assoc] at hd hm
  have h1 : ¬ q + v.val < q := by omega
  have h2 : q + v.val < 2 * q := by omega
  have h3 : q + v.val - q = v.val := by omega
  simp only [GateRel, h0, ↓reduceIte, hd, hm, hk, h1, h2, h3, Fin.ext_iff]

/-- For `k < K`, the gate relation at index `gateStart q k + 2 * q` holds at `z` iff `z` lies in
    the domain and its labels `2 * k` and `2 * k + 1` are equal. -/
theorem gateRel_union {k : ℕ} (hk : k < K) (z : Fin n → Fin q) :
    GateRel dom lab K (gateStart q k + 2 * q) z ↔ dom z ∧ lab (2 * k) z = lab (2 * k + 1) z := by
  obtain ⟨hd, hm⟩ := gateStart_div_mod (q := q) k (2 * q) (by omega)
  have h0 : gateStart q k + 2 * q ≠ 0 := by unfold gateStart; omega
  by_cases hq : q = 0
  · subst hq
    simp only [GateRel, h0, ↓reduceIte, hd, hm, hk, lt_irrefl, Nat.mul_zero]
  · have h1 : ¬ 2 * q < q := by omega
    simp only [GateRel, h0, ↓reduceIte, hd, hm, hk, h1, lt_irrefl]

/-- The gate relation at index `gateStart q K` is the gated domain `GateDom dom lab K`. -/
theorem gateRel_last (z : Fin n → Fin q) :
    GateRel dom lab K (gateStart q K + 0) z ↔ GateDom dom lab K z := by
  obtain ⟨hd, -⟩ := gateStart_div_mod (q := q) K 0 (by omega)
  have h0 : gateStart q K + 0 ≠ 0 := by unfold gateStart; omega
  simp only [GateRel, h0, ↓reduceIte, hd, lt_irrefl]

/-- Every gate relation lies in the domain. -/
theorem dom_of_gateRel {j : ℕ} {z : Fin n → Fin q} (h : GateRel dom lab K j z) : dom z := by
  unfold GateRel at h
  split_ifs at h
  all_goals first | exact h | exact h.1

variable {op : Fin q → Fin q → Fin q → Fin q}

/-- **The relations of the cut domain are preserved** when the domain is and the labels `lab l`, `l < 2K`, combine. -/
theorem gateRel_preserved (malTsev : IsMalTsev op) (hdom : PreservesRelation op dom)
    (hcomb : ∀ l < 2 * K, ∀ z₁ z₂ z₃, dom z₁ → dom z₂ → dom z₃ →
      lab l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab l z₁) (lab l z₂) (lab l z₃)) (j : ℕ) :
    PreservesRelation op (GateRel dom lab K j) := by
  have idem : ∀ x, op x x x = x := fun x => malTsev.1 x x
  intro z₁ z₂ z₃ h₁ h₂ h₃
  have d₁ := dom_of_gateRel dom lab K h₁
  have d₂ := dom_of_gateRel dom lab K h₂
  have d₃ := dom_of_gateRel dom lab K h₃
  have dz := hdom z₁ z₂ z₃ d₁ d₂ d₃
  have hc : ∀ l < 2 * K, lab l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab l z₁) (lab l z₂) (lab l z₃) :=
    fun l hl => hcomb l hl z₁ z₂ z₃ d₁ d₂ d₃
  unfold GateRel at h₁ h₂ h₃ ⊢
  split_ifs at h₁ h₂ h₃ ⊢ with e0 eK et et2
  · exact dz
  · refine ⟨dz, ?_⟩
    rw [hc (2 * ((j - 1) / (2 * q + 1))) (by omega)]
    have : lab (2 * ((j - 1) / (2 * q + 1))) z₁ = lab (2 * ((j - 1) / (2 * q + 1))) z₂ := Fin.ext (h₁.2.trans h₂.2.symm)
    have h3 : lab (2 * ((j - 1) / (2 * q + 1))) z₃ = lab (2 * ((j - 1) / (2 * q + 1))) z₁ :=
      Fin.ext (h₃.2.trans h₁.2.symm)
    rw [← this, h3, idem]
    exact h₁.2
  · refine ⟨dz, ?_, ?_⟩
    · rw [hc (2 * ((j - 1) / (2 * q + 1))) (by omega)]
      have e2 : lab (2 * ((j - 1) / (2 * q + 1))) z₂ = lab (2 * ((j - 1) / (2 * q + 1))) z₁ :=
        Fin.ext (h₂.2.1.trans h₁.2.1.symm)
      have e3 : lab (2 * ((j - 1) / (2 * q + 1))) z₃ = lab (2 * ((j - 1) / (2 * q + 1))) z₁ :=
        Fin.ext (h₃.2.1.trans h₁.2.1.symm)
      rw [e2, e3, idem]
      exact h₁.2.1
    · rw [hc (2 * ((j - 1) / (2 * q + 1)) + 1) (by omega)]
      have e2 : lab (2 * ((j - 1) / (2 * q + 1)) + 1) z₂ = lab (2 * ((j - 1) / (2 * q + 1)) + 1) z₁ :=
        Fin.ext (h₂.2.2.trans h₁.2.2.symm)
      have e3 : lab (2 * ((j - 1) / (2 * q + 1)) + 1) z₃ = lab (2 * ((j - 1) / (2 * q + 1)) + 1) z₁ :=
        Fin.ext (h₃.2.2.trans h₁.2.2.symm)
      rw [e2, e3, idem]
      exact h₁.2.2
  · refine ⟨dz, ?_⟩
    rw [hc (2 * ((j - 1) / (2 * q + 1))) (by omega), hc (2 * ((j - 1) / (2 * q + 1)) + 1) (by omega), h₁.2, h₂.2,
      h₃.2]
  · refine ⟨dz, fun k hk => ?_⟩
    rw [hc (2 * k) (by omega), hc (2 * k + 1) (by omega), h₁.2 k hk, h₂.2 k hk, h₃.2 k hk]

/-- **The cut domain is preserved.** -/
theorem gateDom_preserved (malTsev : IsMalTsev op) (hdom : PreservesRelation op dom)
    (hcomb : ∀ l < 2 * K, ∀ z₁ z₂ z₃, dom z₁ → dom z₂ → dom z₃ →
      lab l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab l z₁) (lab l z₂) (lab l z₃)) :
    PreservesRelation op (GateDom dom lab K) := by
  have h := gateRel_preserved dom lab K malTsev hdom hcomb (gateStart q K + 0)
  have e : GateRel dom lab K (gateStart q K + 0) = GateDom dom lab K :=
    funext fun z => propext (gateRel_last dom lab K z)
  rwa [e] at h

end Rel

section Denote

variable {n q : ℕ} (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin q) (K : ℕ)

/-- Entry `i` of the list `f` mapped over `List.finRange q` is `f i`. -/
theorem getElem_gateMap {α : Type} (f : Fin q → α) (i : ℕ) (h : i < ((List.finRange q).map f).length) :
    ((List.finRange q).map f)[i] = f ⟨i, by simpa using h⟩ := by
  simp

/-- Each gate block denotes its relations. -/
theorem gateBlock_denotes {k : ℕ} (hk : k < K) :
    DenotesAt dom lab (gateStart q k) (gateBlock q k) (GateRel dom lab K) := by
  have hs : 1 ≤ gateStart q k := by unfold gateStart; omega
  have H₁ : DenotesAt dom lab (gateStart q k) (gateFibA q k) (GateRel dom lab K) := by
    unfold gateFibA
    refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
    · rw [getElem_gateMap] at hpc
      exact absurd hpc List.not_mem_nil
    · rw [getElem_gateMap] at href
      obtain rfl := Option.mem_some_iff.mp href
      change 0 < gateStart q k + i
      omega
    · rw [getElem_gateMap] at hn
      exact absurd hn (by simp)
    · rw [getElem_gateMap] at href
      obtain rfl := Option.mem_some_iff.mp href
      rw [gateRel_zero]
      exact gateRel_fibreA dom lab K hk ⟨i, by simpa using h⟩ z
  have H₂ : DenotesAt dom lab (gateStart q k + (gateFibA q k).length) (gateFibB q k) (GateRel dom lab K) := by
    unfold gateFibA gateFibB
    rw [List.length_map, List.length_finRange]
    refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
    · rw [getElem_gateMap] at hpc
      exact absurd hpc List.not_mem_nil
    · rw [getElem_gateMap] at href
      obtain rfl := Option.mem_some_iff.mp href
      have : i < q := by simpa using h
      change gateStart q k + i < gateStart q k + q + i
      omega
    · rw [getElem_gateMap] at hn
      exact absurd hn (by simp)
    · rw [getElem_gateMap] at href
      obtain rfl := Option.mem_some_iff.mp href
      have hi : i < q := by simpa using h
      change GateRel dom lab K (gateStart q k + q + i) z ↔
        GateRel dom lab K (gateStart q k + i) z ∧ lab (2 * k + 1) z = ⟨i, hi⟩
      rw [gateRel_fibreB dom lab K hk ⟨i, hi⟩ z, gateRel_fibreA dom lab K hk ⟨i, hi⟩ z, and_assoc]
  have H₃ : DenotesAt dom lab (gateStart q k + (gateFibA q k ++ gateFibB q k).length) [gateUnion q k]
      (GateRel dom lab K) := by
    unfold gateFibA gateFibB gateUnion
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
    · have hi : i = 0 := by simpa using h
      subst hi
      simp only [List.getElem_cons_zero, List.mem_map, List.mem_finRange, true_and] at hpc
      obtain ⟨v, rfl⟩ := hpc
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [List.mem_singleton] at hj
      subst hj
      have := v.isLt
      omega
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
    · have hi : i = 0 := by simpa using h
      subst hi
      rw [Nat.add_zero, show q + q = 2 * q by ring, gateRel_union dom lab K hk z]
      simp only [List.getElem_cons_zero, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and,
        List.mem_singleton, forall_eq]
      constructor
      · rintro ⟨hd, he⟩
        exact ⟨hd, lab (2 * k) z, (gateRel_fibreB dom lab K hk _ z).mpr ⟨hd, rfl, he.symm⟩⟩
      · rintro ⟨hd, v, hv⟩
        obtain ⟨-, ha, hb⟩ := (gateRel_fibreB dom lab K hk v z).mp hv
        exact ⟨hd, ha.trans hb.symm⟩
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
  exact (H₁.append H₂).append H₃

/-- The gate blocks denote their relations. -/
theorem flatMap_gateBlock_denotes : ∀ K' ≤ K,
    DenotesAt dom lab 1 ((List.range K').flatMap (gateBlock q)) (GateRel dom lab K)
  | 0, _ => ⟨fun i h => by simp at h, fun i h => by simp at h, fun i h => by simp at h, fun i h => by simp at h⟩
  | K' + 1, hK => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine (flatMap_gateBlock_denotes K' (by omega)).append ?_
      rw [length_flatMap_gateBlock]
      exact gateBlock_denotes dom lab K (k := K') (by omega)

/-- The gate definitions denote the gate relations. -/
theorem gateDefs_denotes : Denotes dom lab (gateDefs q K) (GateRel dom lab K) := by
  have H₀ : DenotesAt dom lab 0 [(([([], [])], none) : FoldDef q)] (GateRel dom lab K) := by
    refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
    · have hi : i = 0 := by simpa using h
      subst hi
      simp only [List.getElem_cons_zero, List.mem_singleton] at hpc
      subst hpc
      simp
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
    · have hi : i = 0 := by simpa using h
      subst hi
      simp [gateRel_zero]
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
  have H₂ : DenotesAt dom lab (0 + [(([([], [])], none) : FoldDef q)].length +
        ((List.range K).flatMap (gateBlock q)).length)
      [(([([], (List.range K).map fun k => gateStart q k + 2 * q)], none) : FoldDef q)] (GateRel dom lab K) := by
    rw [length_flatMap_gateBlock, List.length_singleton, Nat.zero_add]
    refine ⟨fun i h pc hpc => ?_, fun i h ref href => ?_, fun i h hn z => ?_, fun i h ref href z => ?_⟩
    · have hi : i = 0 := by simpa using h
      subst hi
      simp only [List.getElem_cons_zero, List.mem_singleton] at hpc
      subst hpc
      refine ⟨rfl, fun j hj => ?_⟩
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨k, hk, rfl⟩ := hj
      unfold gateStart
      have : (k + 1) * (2 * q + 1) ≤ K * (2 * q + 1) := Nat.mul_le_mul_right _ hk
      nlinarith
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
    · have hi : i = 0 := by simpa using h
      subst hi
      have e : 1 + K * (2 * q + 1) + 0 = gateStart q K + 0 := rfl
      rw [e, gateRel_last]
      simp only [List.getElem_cons_zero, List.mem_singleton, exists_eq_left, List.mem_map, List.mem_range,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      constructor
      · rintro ⟨hd, he⟩
        exact ⟨hd, fun k hk => (gateRel_union dom lab K hk z).mpr ⟨hd, he k hk⟩⟩
      · rintro ⟨hd, hu⟩
        exact ⟨hd, fun k hk => ((gateRel_union dom lab K hk z).mp (hu k hk)).2⟩
    · have hi : i = 0 := by simpa using h
      subst hi
      simp at href
  have H₁ : DenotesAt dom lab (0 + [(([([], [])], none) : FoldDef q)].length)
      ((List.range K).flatMap (gateBlock q)) (GateRel dom lab K) := flatMap_gateBlock_denotes dom lab K K le_rfl
  rw [Nat.add_assoc, ← List.length_append] at H₂
  have H := (H₀.append H₁).append H₂
  have e : gateDefs q K = ([(([([], [])], none) : FoldDef q)] ++ (List.range K).flatMap (gateBlock q)) ++
      [(([([], (List.range K).map fun k => gateStart q k + 2 * q)], none) : FoldDef q)] := by
    simp [gateDefs]
  rw [e]
  exact denotes_of_denotesAt H

end Denote

section Hyps

variable {C : Type} {bits : BitEncoding C} {n q : ℕ} {op : Fin q → Fin q → Fin q → Fin q}
  {dom : (Fin n → Fin q) → Prop} {lab : ℕ → (Fin n → Fin q) → Fin q} {K : ℕ}
  {query : Program ((C × ℕ) × List (Fin q)) (Fin q)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q)}
  {c : C} {domCode : RecordFrameCode q}

/-- The labels of the gate definitions. -/
theorem mem_gateDefs_label {df : FoldDef q} (hdf : df ∈ gateDefs q K) {ref : FibreRef q} (href : ref ∈ df.2) :
    ref.2.1 < 2 * K := by
  simp only [gateDefs, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range] at hdf
  rcases hdf with rfl | ⟨k, hk, hb⟩ | rfl | hnil
  · simp at href
  · simp only [gateBlock, gateFibA, gateFibB, gateUnion, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hb
    rcases hb with (⟨v, rfl⟩ | ⟨v, rfl⟩) | rfl
    · obtain rfl := Option.mem_some_iff.mp href
      change 2 * k < 2 * K
      omega
    · obtain rfl := Option.mem_some_iff.mp href
      change 2 * k + 1 < 2 * K
      omega
    · simp at href
  · simp at href
  · simp at hnil

/-- **The hypotheses of the fold of the cut domain** (Section 12): a frame of the preserved domain, the labels
`lab l`, `l < 2K`, combining on the domain and read by the query on its tuples. -/
theorem gateDefs_hyps (malTsev : IsMalTsev op) (hdomFor : RecordFrameFor dom domCode)
    (hdomClosed : PreservesRelation op dom)
    (hcomb : ∀ l < 2 * K, ∀ z₁ z₂ z₃, dom z₁ → dom z₂ → dom z₃ →
      lab l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab l z₁) (lab l z₂) (lab l z₃))
    (hread : ∀ l < 2 * K, ∀ a, dom a → query.run ((c, l), List.ofFn a) = lab l a) :
    FoldHyps op dom (fun _ _ => False) lab query c domCode [] (gateDefs q K) := by
  refine foldHyps_of_denote hdomFor hdomClosed (gateDefs_denotes dom lab K)
    (fun i _ _ => gateRel_preserved dom lab K malTsev hdomClosed hcomb i) (fun i hi ref href => ?_)
    (fun i hi ref href a ha => hread _ (mem_gateDefs_label (List.getElem_mem hi) href) a
      (dom_of_gateRel dom lab K ha))
  have hl := mem_gateDefs_label (List.getElem_mem hi) href
  intro a b c' a' b' c'' ha hb hc ha' hb' hc' e₁ e₂ e₃
  unfold tupleTernaryOperation
  rw [hcomb _ hl a b c' (dom_of_gateRel dom lab K ha) (dom_of_gateRel dom lab K hb) (dom_of_gateRel dom lab K hc),
    hcomb _ hl a' b' c'' (dom_of_gateRel dom lab K ha') (dom_of_gateRel dom lab K hb')
      (dom_of_gateRel dom lab K hc'), e₁, e₂, e₃]

/-- **The frame of the cut domain at a context**: the last frame printed by the fold of `gateDefs` over the frame of
the domain. -/
def gateFrame (bits : BitEncoding C) [NeZero q] (fallback : Fin q) (op : Fin q → Fin q → Fin q → Fin q)
    (query : Program ((C × ℕ) × List (Fin q)) (Fin q)
      (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q))
    (c : C) (domCode : RecordFrameCode q) (K : ℕ) : RecordFrameCode q :=
  lastRecordFrameProgram.run ((frameFoldProgram bits fallback op query).run (((domCode, []), c), gateDefs q K))

/-- **The fold prints a frame of the cut domain** (Section 12). -/
theorem gateFrame_for [NeZero q] (fallback : Fin q) (malTsev : IsMalTsev op) (hdomFor : RecordFrameFor dom domCode)
    (hdomClosed : PreservesRelation op dom)
    (hcomb : ∀ l < 2 * K, ∀ z₁ z₂ z₃, dom z₁ → dom z₂ → dom z₃ →
      lab l (fun i => op (z₁ i) (z₂ i) (z₃ i)) = op (lab l z₁) (lab l z₂) (lab l z₃))
    (hread : ∀ l < 2 * K, ∀ a, dom a → query.run ((c, l), List.ofFn a) = lab l a) :
    RecordFrameFor (GateDom dom lab K) (gateFrame bits fallback op query c domCode K) := by
  have H := gateDefs_hyps malTsev hdomFor hdomClosed hcomb hread
  obtain ⟨hlen, hfor⟩ := frameFoldProgram_for fallback malTsev H
  unfold gateFrame
  generalize hout : (frameFoldProgram bits fallback op query).run (((domCode, []), c), gateDefs q K) = out at hlen hfor
  rw [length_gateDefs] at hlen
  have hne : out ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  rw [lastRecordFrameProgram_run out hne]
  have hidx : out.length - 1 < out.length := by omega
  have hf := hfor (out.length - 1) hidx
  have e : FoldRel dom (fun _ _ => False) lab (gateDefs q K) (out.length - 1) = GateDom dom lab K := by
    rw [foldRel_eq_of_denote (gateDefs_denotes dom lab K) _ (by rw [length_gateDefs]; omega)]
    have : out.length - 1 = gateStart q K + 0 := by unfold gateStart; omega
    rw [this]
    exact funext fun z => propext (gateRel_last dom lab K z)
  rwa [e] at hf

end Hyps

section Program

open SymPlGH.Evaluation.Odd.Record.EvenProg (consP consP_run appP appP_run singleProgram singleProgram_run addP addP_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run natProgram natProgram_run natMulProgram natMulProgram_run)

local notation "NB" => natBitEncoding

variable (q : ℕ)

/-- The start of the block of an equality as a program. -/
def gateStartProgram : Program ℕ ℕ NB NB :=
  addP (natProgram 1) (natMulProgram (Program.identity NB) (natProgram (2 * q + 1)))

/-- The gate start program computes the start of a gate block. -/
@[simp] theorem gateStartProgram_run (k : ℕ) : (gateStartProgram q).run k = gateStart q k := by
  simp [gateStartProgram, gateStart]

/-- The value of a label as a number. -/
def gateValProgram : Program (Fin q × ℕ) ℕ (prodBitEncoding (finBitEncoding q) NB) NB :=
  (ofFiniteDomain (finBitEncoding q) NB Fin.val).comp (projectFirst _ _)

/-- The gate value program reads the value. -/
@[simp] theorem gateValProgram_run (x : Fin q × ℕ) : (gateValProgram q).run x = x.1.val := by
  simp [gateValProgram, ofFiniteDomain_run]

/-- The values of the labels. -/
def gateRangeProgram : Program ℕ (List (Fin q)) NB (listBitEncoding (finBitEncoding q)) :=
  constant NB _ (List.finRange q)

/-- The fibres of the label `2k`, as a program of `k`. -/
def gateFibAP : Program ℕ (FoldDefs q) NB (foldDefsBits q) :=
  mapWithProgram (gateRangeProgram q) ((constant _ frameDefBits []).fanout ((optionSome (fibreRefBits q)).comp
    ((constant _ NB 0).fanout ((natMulProgram (natProgram 2) (projectSecond _ _)).fanout (projectFirst _ _)))))

/-- The fibres of the label `2k + 1`, as a program of `k`. -/
def gateFibBP : Program ℕ (FoldDefs q) NB (foldDefsBits q) :=
  mapWithProgram (gateRangeProgram q) ((constant _ frameDefBits []).fanout ((optionSome (fibreRefBits q)).comp
    ((addP ((gateStartProgram q).comp (projectSecond _ _)) (gateValProgram q)).fanout
      ((addP (natMulProgram (natProgram 2) (projectSecond _ _)) (natProgram 1)).fanout (projectFirst _ _)))))

/-- The union of the block, as a program of `k`. -/
def gateUnionProgram : Program ℕ (FoldDef q) NB (foldDefBits q) :=
  (mapWithProgram (gateRangeProgram q) ((constant _ (listBitEncoding NB) []).fanout (singleProgram
    (addP (addP ((gateStartProgram q).comp (projectSecond _ _)) (natProgram q)) (gateValProgram q))))).fanout
    (constant _ (optionBitEncoding (fibreRefBits q)) none)

/-- The block of an equality, as a program of `k`. -/
def gateBlockProgram : Program ℕ (FoldDefs q) NB (foldDefsBits q) :=
  appP (appP (gateFibAP q) (gateFibBP q)) (singleProgram (gateUnionProgram q))

/-- The gate block program computes a gate block. -/
theorem gateBlockProgram_run (k : ℕ) : (gateBlockProgram q).run k = gateBlock q k := by
  simp only [gateBlockProgram, appP_run, singleProgram_run, gateFibAP, gateFibBP, gateUnionProgram, mapWithProgram_run, gateRangeProgram,
    Program.fanout_run, Program.comp_run, constant_run, optionSome_run, natMulProgram_run, natProgram_run, projectFirst_run,
    projectSecond_run, addP_run, gateStartProgram_run, gateValProgram_run, singleProgram_run, gateBlock, gateFibA, gateFibB, gateUnion]

variable {E : Type} (eE : BitEncoding E)

/-- The indices of the entries of a list. -/
def gateIdxProgram : Program (List E) (List ℕ) (listBitEncoding eE) (listBitEncoding NB) :=
  (mapFramedList (projectFirst NB eE)).comp (enumerateFramedList eE)

/-- The gate index program lists the gate indices. -/
theorem gateIdxProgram_run (l : List E) : (gateIdxProgram eE).run l = List.range l.length := by
  simp [gateIdxProgram, List.mapIdx_eq_ofFn, List.ofFn_eq_map, Function.comp_def, List.map_coe_finRange_eq_range]

/-- **The definitions of the cut domain as a program** of a list with one entry for every equality. -/
def gateDefsProgram : Program (List E) (FoldDefs q) (listBitEncoding eE) (foldDefsBits q) :=
  consP (constant _ (foldDefBits q) ([([], [])], none)) (appP
    ((flattenFramedList (foldDefBits q)).comp ((mapFramedList (gateBlockProgram q)).comp (gateIdxProgram eE)))
    (singleProgram ((singleProgram ((constant _ (listBitEncoding NB) []).fanout ((mapFramedList
      (addP (gateStartProgram q) (natProgram (2 * q)))).comp (gateIdxProgram eE)))).fanout
      (constant _ (optionBitEncoding (fibreRefBits q)) none))))

/-- The gate definitions program computes the gate definitions. -/
theorem gateDefsProgram_run (l : List E) : (gateDefsProgram q eE).run l = gateDefs q l.length := by
  simp only [gateDefsProgram, consP_run, appP_run, singleProgram_run, constant_run, Program.comp_run, Program.fanout_run,
    mapFramedList_run, flattenFramedList_run, gateIdxProgram_run, gateDefs, List.flatMap_def]
  have e1 : (gateBlockProgram q).run = gateBlock q := funext (gateBlockProgram_run q)
  have e2 : (addP (gateStartProgram q) (natProgram (2 * q))).run = fun k => gateStart q k + 2 * q :=
    funext fun k => by simp
  rw [e1, e2]

end Program

section FrameProgram

open SymPlGH.Evaluation.Odd.Record.EvenProg (consP)

variable {C : Type} (bits : BitEncoding C) {q : ℕ} [NeZero q] (fallback : Fin q) (op : Fin q → Fin q → Fin q → Fin q)
  (query : Program ((C × ℕ) × List (Fin q)) (Fin q)
    (prodBitEncoding (prodBitEncoding bits natBitEncoding) (listBitEncoding (finBitEncoding q))) (finBitEncoding q))
  (domP : Program C (RecordFrameCode q) bits (recordFrameCodeBits q))
  {E : Type} (eE : BitEncoding E) (esP : Program C (List E) bits (listBitEncoding eE))

/-- **The frame of the cut domain as a program** of the context: the frame of the domain, the definitions of one
equality for every entry of `esP`, the fold with the query, its last frame. -/
def gateFrameProgram : Program C (RecordFrameCode q) bits (recordFrameCodeBits q) :=
  lastRecordFrameProgram.comp ((frameFoldProgram bits fallback op query).comp
    (((domP.fanout (constant bits (listBitEncoding (recordFrameCodeBits q)) [])).fanout (Program.identity bits)).fanout
      ((gateDefsProgram q eE).comp esP)))

/-- The gated frame program computes the gated frame. -/
theorem gateFrameProgram_run (x : C) :
    (gateFrameProgram bits fallback op query domP eE esP).run x =
      gateFrame bits fallback op query x (domP.run x) (esP.run x).length := by
  simp only [gateFrameProgram, gateFrame, Program.comp_run, Program.fanout_run, constant_run, Program.identity_run,
    gateDefsProgram_run]

end FrameProgram

end SymPlGH.Evaluation.Summation
