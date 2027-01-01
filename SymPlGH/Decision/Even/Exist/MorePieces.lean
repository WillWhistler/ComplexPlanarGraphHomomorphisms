module

public import SymPlGH.Decision.Even.CertOldGen
public import SymPlGH.Decision.Even.Exist.MoreIds3

@[expose] public section

attribute [local simp] Function.swap

/-!
# The identities of the pieces and of the old generators from their laws

Theorem 42.1, read in the converse direction: at matrices of the
augmented shape with its literals and well-formed piece roles, the laws of the pieces (`PcLaws`: the copies of two
strands and of none, the strips, the decoder pieces and the counits) make every identity of the pieces hold
(`pcIds_of_laws`); with well-formed cup roles, the laws of the old generators (`OGLaws`: the cups are the columns
`Σ_a e_a ⊗ e_a`) make every identity of the old generators hold (`ogIds_of_laws`). These are the converses of
`pcLaws_of` and `ogLaws_of`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert Finset
open SymPlGH.Record.Direct

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {L : List ℝ} {R : EvenRoles} {Q : PRoles}

/-- **The identities of the pieces from their laws** (the converse of `pcLaws_of`). -/
theorem pcIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : pcOK s lay R Q = true) (hlaw : PcLaws s lay R Q A) :
    ∀ e ∈ pcIds s lay R Q, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [pcOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.any_eq_true,
    List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hR, -⟩, -⟩, -⟩, -⟩, -⟩, hpc⟩, -⟩, -⟩, -⟩ := hok
  have hR' := hR
  simp only [rolesOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hdec⟩ := hR'
  have hu := fun a (ha : a < lay.P) => uq_unit (s := s) hl ha
  have hv := fun a (ha : a < lay.P * lay.P) => uqq_unit (s := s) hl ha
  intro e he
  obtain ⟨e, raw, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 raw
  clear raw
  rw [List.mem_range] at hi
  have hT := slotSize_aug (lay := lay) (hpc i hi).2
  have hidx := (hpc i hi).1.1.2
  have hun := (hpc i hi).1.2
  rcases ht : (Q.tag i).1 with _ | _ | _ | _ | f
  · -- the copy of two strands
    simp only [pcTensorIds, ht] at he
    simp only [tagSize, ht] at hT
    obtain ⟨c₁, hc₁, he⟩ := List.mem_flatMap.1 he
    obtain ⟨c₂, hc₂, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hc₁ hc₂ hp
    have hk : c₁ * lay.P + c₂ < lay.P * lay.P := by nlinarith
    obtain ⟨X, eX, vX⟩ := ev_entry (hv _ hk) (hu p hp) hT hk hp
    have key : (evenAug s lay).mat A (pslot (lay.pieces.getD i default)) (c₁ * lay.P + c₂) p =
        if c₁ = p ∧ c₂ = p then 1 else 0 := hlaw.copy2 i hi ht c₁ hc₁ c₂ hc₂ p hp
    by_cases hc : c₁ = p ∧ c₂ = p
    · rw [ite_eq_left hc]
      refine pairAt_of_ev eX (ev_id 1).adj fun a ha b hb => ?_
      obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
      obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      rw [vX, key, ite_eq_left hc]
      simp [fOps, fadj, fid]
    · rw [ite_eq_right hc]
      refine pairAt_of_ev eX (ev_zeroToks 1).adj fun a ha b hb => ?_
      obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
      obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
      rw [vX, key, ite_eq_right hc]
      simp [fOps, fadj]
  · -- the copy of no strand
    simp only [pcTensorIds, ht] at he
    simp only [tagSize, ht] at hT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hp
    refine pairAt_of_ev (ev_colToks (hu p hp) hT) (ev_id 1).adj fun a ha b hb => ?_
    obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
    obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
    rw [col_entry hp zero_lt_one]
    have key : (evenAug s lay).mat A (pslot (lay.pieces.getD i default)) 0 p = 1 := hlaw.copy0 i hi ht p hp
    rw [key]
    simp [fOps, fadj, fid]
  · -- the strips
    simp only [pcTensorIds, ht] at he
    simp only [tagSize, ht] at hT
    simp only [tagIdx, ht, decide_eq_true_eq] at hidx
    simp only [tagUnits, ht, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.all_eq_true,
      List.mem_range] at hun
    obtain ⟨u1, u2, u3⟩ := hun
    obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
    obtain ⟨l, hl', he⟩ := List.mem_flatMap.1 he
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at ha hl' hc hp
    have i1 : a * lay.P * R.dim (Q.tag i).2.2.1 + l * R.dim (Q.tag i).2.2.1 + c <
        R.dim (Q.tag i).2.2.1 * lay.P * R.dim (Q.tag i).2.2.1 := by
      have h1 : a * lay.P * R.dim (Q.tag i).2.2.1 + l * R.dim (Q.tag i).2.2.1 + c <
          (a * lay.P + l + 1) * R.dim (Q.tag i).2.2.1 := by nlinarith
      calc _ < (a * lay.P + l + 1) * R.dim (Q.tag i).2.2.1 := h1
        _ ≤ R.dim (Q.tag i).2.2.1 * lay.P * R.dim (Q.tag i).2.2.1 := Nat.mul_le_mul_right _ (by nlinarith)
    have i2 : a * lay.P + p < R.dim (Q.tag i).2.2.1 * lay.P := by nlinarith
    have i3 : l * R.dim (Q.tag i).2.2.1 + c < lay.P * R.dim (Q.tag i).2.2.1 := by nlinarith
    obtain ⟨X, eX, vX⟩ := ev_entry (unitSlot_aug hl (u1 _ i1)) (hu p hp) hT i1 hp
    have hsz := slotSizes_of_rolesOK hR (W := [((Q.tag i).2.2.1, (Q.tag i).2.2.2)])
      (fun a' ha' => by simp at ha'; rw [ha']; exact hidx) (Q.tag i).2.1 _ (List.mem_singleton_self _)
    obtain ⟨Y, eY, vY⟩ := ev_entry (unitSlot_aug hl (u2 _ i2)) (unitSlot_aug hl (u3 _ i3))
      ⟨hsz.1.trans (by ring), hsz.2.trans (by ring)⟩ i2 i3
    refine pairAt_of_ev eX eY.adj fun a' ha' b' hb' => ?_
    obtain rfl : a' = 0 := Nat.lt_one_iff.mp ha'
    obtain rfl : b' = 0 := Nat.lt_one_iff.mp hb'
    simp only [fOps, fadj, Nat.zero_lt_one, and_self, ↓reduceIte, vX, vY]
    have key := (hlaw.strip i hi ht).2 a ha l hl' c hc p hp
    simp only [pcT] at key
    rw [key]
    simp only [passR, hbOf, passBlock, hp, hl', ha, hc, and_self, ↓reduceIte]
  · -- the decoder pieces
    simp only [pcTensorIds, ht] at he
    simp only [tagSize, ht] at hT
    simp only [tagIdx, ht, Bool.and_eq_true, decide_eq_true_eq] at hidx
    simp only [tagUnits, ht, List.all_eq_true, List.mem_range] at hun
    have hDm : R.decoders.getD (Q.tag i).2.2.1 default ∈ R.decoders := by
      rw [List.getD_eq_getElem _ _ hidx.1]; exact List.getElem_mem _
    obtain ⟨hDs, -⟩ := hdec _ hDm
    have key := (hlaw.dec i hi ht).2.2
    obtain ⟨z, hz, he⟩ := List.mem_flatMap.1 he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hz hp
    obtain ⟨X, eX, vX⟩ := ev_entry (hu p hp) (unitSlot_aug hl (hun z hz)) (slotSize_aug hDs) hp hz
    obtain ⟨Y, eY, vY⟩ := ev_entry (unitSlot_aug hl (hun z hz)) (hu p hp) hT hz hp
    refine pairAt_of_ev eX eY.adj fun a ha b hb => ?_
    obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
    obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
    simpa [fOps, fadj, vX, vY, pcT] using (congrArg star (key z hz p hp)).symm
  · -- the counits
    have hf : f = 0 := by
      simp only [tagIdx, ht, decide_eq_true_eq] at hidx
      omega
    subst hf
    simp only [pcTensorIds, ht] at he
    simp only [tagSize, ht] at hT
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    rw [List.mem_range] at hp
    refine pairAt_of_ev (ev_rowToks (hu p hp) hT) (ev_id 1).adj fun a ha b hb => ?_
    obtain rfl : a = 0 := Nat.lt_one_iff.mp ha
    obtain rfl : b = 0 := Nat.lt_one_iff.mp hb
    rw [row_entry hp _ 0 zero_lt_one]
    have key : (evenAug s lay).mat A (pslot (lay.pieces.getD i default)) p 0 = 1 := hlaw.counit i hi ht p hp
    rw [key]
    simp [fOps, fadj, fid]

variable {B : BankRoles} {C : CpnRoles} {G : GRoles}

/-- **The identities of the old generators from their laws** (the converse of `ogLaws_of`). -/
theorem ogIds_of_laws (hl : (evenAug s lay).Lits L A) (hok : ogOK s R Q B C G = true)
    (hlaw : OGLaws s lay R Q B C G A) :
    ∀ e ∈ ogIds R G, PairAt ((evenAug s lay).mat A) (evenAug s lay).rows (evenAug s lay).cols e := by
  simp only [ogOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hok
  obtain ⟨-, hx⟩ := hok
  intro e he
  obtain ⟨x, hxl, he⟩ := List.mem_flatMap.1 he
  obtain ⟨b, -, he⟩ := List.mem_flatMap.1 he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.1 he
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hxl ha ha'
  have hb : slotSizeB s (cupSlot G (x, b)) (R.dim x * R.dim x) 1 = true ∧
      ∀ k < R.dim x * R.dim x, unitSlotB s (R.unitSlots (R.dim x * R.dim x) k) (R.dim x * R.dim x) k = true := by
    have := hx x hxl
    cases b
    · exact ⟨this.1.1.2, this.1.2⟩
    · exact ⟨this.2.1.2, this.2.2⟩
  obtain ⟨hsz, hun⟩ := hb
  have hidx : a * R.dim x + a' < R.dim x * R.dim x := by nlinarith
  have eX := ev_rowToks (mat := (evenAug s lay).mat A) (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols)
    (unitSlot_aug hl (hun _ hidx)) (slotSize_aug (lay := lay) hsz)
  have key := (hlaw.cup x hxl b).2 a ha a' ha'
  by_cases hc : a = a'
  · rw [ite_eq_left hc]
    refine pairAt_of_ev eX (ev_id 1) fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [row_entry hidx _ 0 zero_lt_one, key, ite_eq_left hc]
    simp [fOps, fid]
  · rw [ite_eq_right hc]
    refine pairAt_of_ev eX (ev_zeroToks 1) fun i hi j hj => ?_
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [row_entry hidx _ 0 zero_lt_one, key, ite_eq_right hc]
    rfl

end SymPlGH.Decision.Even.Exist
