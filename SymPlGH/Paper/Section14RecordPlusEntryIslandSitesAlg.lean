module

public import SymPlGH.Paper.Section14RecordPlusEntryIslandSitesRoot

/-!
# The island sites of a split pair (Section 14.10; Lemma 14.37)

The island sites of an expansion and an island core depend only on their local tensors and their decoders
(`islandSitesU`). When the local tensors and the decoders both split, the first decoders reading exactly the listed
readouts of the first local tensors, the island sites are those of the two parts concatenated, the sources of the
second part shifted past the variables of the first (`islandSitesU_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct (CExpr)

variable {n : ℕ} {S : CouponSignature n} {d : ℕ}

/-- **The island sites of local tensors and decoders.** -/
def islandSitesU (fc : Fin S.coupons → Bool) (c₁ : Fin d) (U : List (WrapUnit S)) (D : List (Fin S.coupons × ℕ)) :
    List (Option ℕ) × List (Option (Fin d)) :=
  ((D.zipIdx).flatMap fun dm => decoderSrc (readoutUnits fc 0 U)[dm.2]? dm.1.2, unitsForced fc c₁ U)

theorem islandSites_eq_U (fc : Fin S.coupons → Bool) (c₁ : Fin d) (c c' : CExpr S) :
    islandSites fc c₁ c c' = islandSitesU fc c₁ (wrapUnits c) (decoderUnits c') := rfl

theorem unitsForced_append (fc : Fin S.coupons → Bool) (c₁ : Fin d) (U₁ U₂ : List (WrapUnit S)) :
    unitsForced fc c₁ (U₁ ++ U₂) = unitsForced fc c₁ U₁ ++ unitsForced fc c₁ U₂ := by
  simp [unitsForced]

theorem length_unitsForced_eq (fc : Fin S.coupons → Bool) (c₁ : Fin d) :
    ∀ U : List (WrapUnit S), (unitsForced fc c₁ U).length = (U.map WrapUnit.nVars).sum
  | [] => rfl
  | u :: U => by
      rw [unitsForced_cons, List.length_append, length_unitsForced_single, length_unitsForced_eq fc c₁ U]
      simp

theorem readoutUnits_append (fc : Fin S.coupons → Bool) :
    ∀ (off : ℕ) (U₁ U₂ : List (WrapUnit S)), readoutUnits fc off (U₁ ++ U₂) =
      readoutUnits fc off U₁ ++ readoutUnits fc (off + (U₁.map WrapUnit.nVars).sum) U₂
  | off, [], U₂ => by simp [readoutUnits]
  | off, u :: U₁, U₂ => by
      have ih := readoutUnits_append fc (off + u.nVars) U₁ U₂
      simp only [List.cons_append, readoutUnits, ih, List.append_assoc, List.map_cons, List.sum_cons, Nat.add_assoc]

theorem zipIdx_append_flatMap {α β : Type} (l₁ l₂ : List α) (f : α × ℕ → List β) :
    (l₁ ++ l₂).zipIdx.flatMap f = l₁.zipIdx.flatMap f ++ l₂.zipIdx.flatMap fun p => f (p.1, p.2 + l₁.length) := by
  rw [List.zipIdx_append, List.flatMap_append]
  congr 1
  rw [List.zipIdx_eq_map_add, List.flatMap_map]
  refine List.flatMap_congr fun p _ => ?_
  obtain ⟨x, j⟩ := p
  simp [Nat.add_comm]

/-- **The island sites of split local tensors and decoders**, the first decoders reading the readouts of the first
local tensors. -/
theorem islandSitesU_append (fc : Fin S.coupons → Bool) (c₁ : Fin d) (U₁ U₂ : List (WrapUnit S))
    (D₁ D₂ : List (Fin S.coupons × ℕ)) (hl : (readoutUnits fc 0 U₁).length = D₁.length) :
    islandSitesU fc c₁ (U₁ ++ U₂) (D₁ ++ D₂) = catSites (islandSitesU fc c₁ U₁ D₁) (islandSitesU fc c₁ U₂ D₂) := by
  have hR : readoutUnits fc 0 (U₁ ++ U₂) = readoutUnits fc 0 U₁ ++
      (readoutUnits fc 0 U₂).map fun p => (p.1 + (U₁.map WrapUnit.nVars).sum, p.2) := by
    rw [readoutUnits_append, Nat.zero_add, ← readoutUnits_shift fc _ 0 U₂, Nat.zero_add]
  unfold islandSitesU catSites
  refine Prod.ext ?_ ?_
  · simp only [hR, zipIdx_append_flatMap, length_unitsForced_eq, shiftSrc, List.map_flatMap]
    congr 1
    · refine List.flatMap_congr fun dm hdm => ?_
      have hlt : dm.2 < (readoutUnits fc 0 U₁).length := by
        rw [hl]
        have := (List.mem_zipIdx hdm).2.1; omega
      rw [List.getElem?_append_left hlt]
    · refine List.flatMap_congr fun dm _ => ?_
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel, List.getElem?_map, decoderSrc_shift]
      rfl
  · exact unitsForced_append fc c₁ U₁ U₂

theorem mem_readoutUnits_bound (fc : Fin S.coupons → Bool) :
    ∀ (off : ℕ) (U : List (WrapUnit S)) (p : ℕ × WrapUnit S), p ∈ readoutUnits fc off U →
      off ≤ p.1 ∧ p.1 + p.2.nVars ≤ off + (U.map WrapUnit.nVars).sum
  | _, [], p, h => by simp [readoutUnits] at h
  | off, u :: U, p, h => by
      simp only [readoutUnits, List.mem_append] at h
      rcases h with h | h
      · split_ifs at h
        · simp at h
        · simp only [List.mem_singleton] at h
          subst h
          simp
      · have := mem_readoutUnits_bound fc (off + u.nVars) U p h
        simp only [List.map_cons, List.sum_cons]
        omega

theorem count_take_lt (l : List Bool) (o : ℕ) (h : l.getD o false = true) :
    (l.take o).count true < l.count true := by
  induction l generalizing o with
  | nil => simp at h
  | cons b l ih =>
      cases o with
      | zero => simp at h; subst h; simp
      | succ o =>
          simp only [List.getD_cons_succ] at h
          have := ih o h
          cases b <;> simp [List.count_cons] <;> omega

/-- **The sources of the island sites lie among the variables of the local tensors.** -/
theorem islandSitesU_src_bound (fc : Fin S.coupons → Bool) (c₁ : Fin d) (U : List (WrapUnit S))
    (D : List (Fin S.coupons × ℕ)) :
    ∀ s ∈ (islandSitesU fc c₁ U D).1, ∀ i ∈ s, i < (U.map WrapUnit.nVars).sum := by
  intro s hs i hi
  simp only [islandSitesU, List.mem_flatMap] at hs
  obtain ⟨dm, -, hs⟩ := hs
  cases hR : (readoutUnits fc 0 U)[dm.2]? with
  | none =>
      rw [hR] at hs
      simp only [decoderSrc, List.mem_cons, List.mem_replicate] at hs
      rcases hs with rfl | ⟨-, rfl⟩ <;> simp at hi
  | some p =>
      rw [hR] at hs
      obtain ⟨off, u⟩ := p
      have hb := mem_readoutUnits_bound fc 0 U (off, u) (List.mem_of_getElem? hR)
      simp only [Nat.zero_add] at hb
      simp only [decoderSrc, List.mem_cons, List.mem_map, List.mem_range] at hs
      simp only [WrapUnit.nVars] at hb
      rcases hs with rfl | ⟨o, -, rfl⟩
      · simp only [Option.mem_def, Option.some.injEq] at hi
        omega
      · unfold outPos at hi
        split_ifs at hi with ho
        · simp only [Option.mem_def, Option.some.injEq] at hi
          have := count_take_lt _ o ho
          omega
        · simp at hi

end SymPlGH.Paper.Section14Record
