module

public import SymPlGH.Paper.RealHadamard.CofacialPinsProgramLabels

/-!
# The twin factor and the free vertices of a pinned graph code

The numeric twin factor, read from the degree parities and the pin table, is the
twin factor of the evaluation formula, and the number of free entries of the pin
table is the number of free vertices.
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Problem.GraphMatrix
open SymPlGH.Algorithm.Pfaffian SymPlGH.Core SymPlGH.Complexity.Structured

theorem countProgram_eq_sum {α : Type} (p : α → Bool) : ∀ l : List α,
    l.countP p = ∑ i : Fin l.length, if p l[i] then 1 else 0
  | [] => by simp
  | a :: l => by
    have h := Fin.sum_univ_succ (n := l.length)
      (fun i : Fin (l.length + 1) => if p ((a :: l)[i.val]'(by simp; omega)) then 1 else 0)
    rw [List.countP_cons, countProgram_eq_sum p l]
    refine Eq.trans ?_ h.symm
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases hp : p a = true <;> simp [hp, add_comm]

theorem zip_all_iff {α β : Type} (f : α × β → Bool) : ∀ (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length),
    (l₁.zip l₂).all f = true ↔ ∀ i : Fin l₁.length, f (l₁[i], l₂[i.val]'(h ▸ i.isLt)) = true
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l₁, b :: l₂, h => by
    rw [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, zip_all_iff f l₁ l₂ (by simpa using h)]
    constructor
    · rintro ⟨h0, hs⟩ i
      cases i using Fin.cases with
      | zero => simpa using h0
      | succ i => simpa using hs i
    · intro hall
      exact ⟨by simpa using hall 0, fun i => by simpa using hall i.succ⟩

theorem boolToF2_zip_foldl {α β : Type} (f : α × β → Bool) : ∀ (l₁ : List α) (l₂ : List β)
    (b : Bool)
    (h : l₁.length = l₂.length),
    boolToF2 ((l₁.zip l₂).foldl (fun acc e => acc ^^ f e) b) =
      boolToF2 b + ∑ i : Fin l₁.length, boolToF2 (f (l₁[i], l₂[i.val]'(h ▸ i.isLt)))
  | [], [], b, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: l₁, c :: l₂, b, h => by
    rw [List.zip_cons_cons, List.foldl_cons, boolToF2_zip_foldl f l₁ l₂ _ (by simpa using h)]
    have hs := Fin.sum_univ_succ (n := l₁.length) (fun i : Fin (l₁.length + 1) =>
      boolToF2 (f ((a :: l₁)[i.val]'(by simp; omega), (c :: l₂)[i.val]'(by simp at h ⊢; omega))))
    refine Eq.trans ?_ (congrArg (boolToF2 b + ·) hs.symm)
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      boolToF2_xor, Fin.getElem_fin]
    ring

theorem boolToF2_decide_odd (d : ℕ) : boolToF2 (decide (Odd d)) = (d : ZMod 2) := by
  rcases Nat.even_or_odd d with he | ho
  · rw [(ZMod.natCast_eq_zero_iff_even).mpr he]
    simp [Nat.not_odd_iff_even.mpr he]
  · have : ((d : ℕ) : ZMod 2) = 1 := by
      rcases zmod_two_cases ((d : ℕ) : ZMod 2) with h0 | h1
      · exact absurd ((ZMod.natCast_eq_zero_iff_even).mp h0) (Nat.not_even_iff_odd.mpr ho)
      · exact h1
    rw [this]; simp [ho]

variable (source : PinnedGraphCode 64)

theorem degreeParities_length :
    (degreeParities source.val.1.val.variableCount (codeEdges source)).length =
      source.val.1.val.variableCount := by
  rw [degreeParities, gramRows_eq_ofFn]
  simp [mapIdx_ofFn']

theorem getElem_eq_getD {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) :
    l[i] = l.getD i d := by
  rw [List.getD_eq_getElem _ _ h]

theorem freeVertexCount_eq (hnodup : (source.pins.map Prod.fst).Nodup) :
    freeVertexCount (pinTable source.val.1.val.variableCount source.val.2) =
        (pinnedSet source)ᶜ.card := by
  classical
  set n := source.val.1.val.variableCount
  have hlen := pinTable_length n source.val.2
  unfold freeVertexCount
  rw [countProgram_eq_sum, ← Fintype.sum_equiv (finCongr hlen.symm) (fun v : Fin n =>
    if ((pinTable n source.val.2)[v.val]'(by rw [hlen]; exact v.isLt)).isNone then 1 else 0) _
    (fun v => rfl)]
  have h : ∀ v : Fin n, (((pinTable n source.val.2)[v.val]'(by rw [hlen]; exact v.isLt)).isNone
      = true) ↔ v ∉ pinnedSet source := by
    intro v
    rw [getElem_eq_getD _ none, pinTable_getD source hnodup v]
    by_cases hv : v ∈ pinnedSet source <;> simp [hv]
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (· ∈ pinnedSet source)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∈ pinnedSet source)) fun v hv => by
    simp only [Finset.mem_filter] at hv
    rw [ite_eq_right fun hh => (h v).mp hh hv.2], zero_add]
  rw [Finset.sum_congr rfl fun v hv => by
    simp only [Finset.mem_filter] at hv
    rw [ite_eq_left ((h v).mpr hv.2)]]
  congr 1
  ext v
  simp

theorem degreeParity_eq (j : ℕ) (hj : j < source.val.1.val.variableCount)
    (h : j < (degreeParities source.val.1.val.variableCount (codeEdges source)).length) :
    (degreeParities source.val.1.val.variableCount (codeEdges source))[j]'h =
      decide (Odd (degree (codeGraph source.val.1) ⟨j, hj⟩)) := by
  rw [getElem_eq_getD _ false, bool_eq_iff_boolToF2, boolToF2_decide_odd]
  exact degreeParities_getD source ⟨j, hj⟩

theorem twinBit_eq : ∀ s : Fin 64, (twistColour s).2.2 = s.val.testBit 0 := by decide

theorem neg_one_pow_eq_bitSign (t : Bool) (d : ℕ) :
    (-1 : ℤ) ^ (t.toNat * d) = bitSign ℤ (boolToF2 t * (d : ZMod 2)) := by
  cases t
  · simp [bitSign_zero]
  · simp only [Bool.toNat_true, one_mul, boolToF2_true]
    rcases Nat.even_or_odd d with he | ho
    · rw [he.neg_one_pow, (ZMod.natCast_eq_zero_iff_even).mpr he, bitSign_zero]
    · have : ((d : ℕ) : ZMod 2) = 1 := by
        rcases zmod_two_cases ((d : ℕ) : ZMod 2) with h0 | h1
        · exact absurd ((ZMod.natCast_eq_zero_iff_even).mp h0) (Nat.not_even_iff_odd.mpr ho)
        · exact h1
      rw [ho.neg_one_pow, this, bitSign_one]

theorem ite_neg_one_eq_bitSign (b : Bool) : (if b then (-1 : ℤ) else 1) = bitSign ℤ
    (boolToF2 b) := by
  cases b <;> simp [bitSign_zero, bitSign_one]

/-- **The twin factor is computed from the degree parities and the pin table.** -/
theorem twinFactorValue_eq (hnodup : (source.pins.map Prod.fst).Nodup) :
    twinFactorValue source.val.1.val.variableCount (codeEdges source)
        (pinTable source.val.1.val.variableCount source.val.2) =
      twinFactor (codeGraph source.val.1) (pinnedSet source)
          (fun v => (pinColours source v).2.2) := by
  classical
  set n := source.val.1.val.variableCount
  set G := codeGraph source.val.1
  set table := pinTable n source.val.2
  have hdl := degreeParities_length source
  have htl := pinTable_length n source.val.2
  have hentry : ∀ v : Fin n, table[v.val]'(by rw [htl]; exact v.isLt) =
      if v ∈ pinnedSet source then some (pinState (by norm_num) source v).val else none := by
    intro v
    rw [getElem_eq_getD _ none, pinTable_getD source hnodup v]
  unfold twinFactorValue twinFactor
  congr 1
  · have hiff : freeDegreesEven n (codeEdges source) table = true ↔ ∀ v ∉ pinnedSet source,
        Even (degree G v) := by
      unfold freeDegreesEven
      rw [zip_all_iff _ _ _ (by rw [hdl, htl])]
      constructor
      · intro h v hv
        have := h ⟨v.val, by rw [hdl]; exact v.isLt⟩
        simp only [Fin.getElem_fin] at this
        rw [hentry v, ite_eq_right hv, degreeParity_eq source v.val v.isLt] at this
        simpa [Nat.not_odd_iff_even] using this
      · intro h i
        let v : Fin n := ⟨i.val, lt_of_lt_of_eq i.isLt hdl⟩
        have hi := hentry v
        simp only [v] at hi
        simp only [Fin.getElem_fin]
        rw [hi, degreeParity_eq source i.val v.isLt]
        by_cases hv : v ∈ pinnedSet source
        · simp
          exact Or.inl hv
        · simp
          exact Or.inr (h v hv)
    by_cases he : freeDegreesEven n (codeEdges source) table = true
    · rw [ite_eq_left he, ite_eq_left (hiff.mp he), freeVertexCount_eq source hnodup]
    · rw [ite_eq_right he, ite_eq_right fun h => he (hiff.mpr h)]
  · rw [ite_neg_one_eq_bitSign]
    simp_rw [neg_one_pow_eq_bitSign]
    rw [prod_bitSign]
    congr 1
    unfold twinSignParity
    rw [boolToF2_zip_foldl _ _ _ _ (by rw [hdl, htl]), boolToF2_false, zero_add]
    rw [← Fintype.sum_equiv (finCongr hdl.symm) (fun v : Fin n => boolToF2
      (match table[v.val]'(by rw [htl]; exact v.isLt) with
        | none => false
        | some s => s.testBit 0 && (degreeParities n (codeEdges source))[v.val]'(by
            rw [hdl]; exact v.isLt))) _ (fun v => rfl)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ pinnedSet source)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun v => v ∉ pinnedSet source) fun v hv => by
      simp only [Finset.mem_filter] at hv
      rw [hentry v, ite_eq_right hv.2]; rfl, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [hentry v, ite_eq_left hv, degreeParity_eq source v.val v.isLt]
    simp only [boolToF2_and]
    rw [boolToF2_decide_odd]
    simp only [pinColours, twinBit_eq]
    rfl

end SymPlGH.Paper.RealHadamard
