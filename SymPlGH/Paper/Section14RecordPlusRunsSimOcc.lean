module

public import SymPlGH.Paper.Section14RecordPlusRunsSimOccParts

/-!
# The simulation of the occurrences, along the parts of the expressions

A simulation of the occurrences (`OccSim`) composes as the simulation of the runs does: the identity is one
(`OccSim.refl`); a juxtaposition (`OccSim.tensor`) and a composite whose parts meet with the same pattern of new
letters (`OccSim.comp`) keep it, the occurrences of each arm going to those of the same arm; two simulations compose
along a simulation of the runs of the middle expression (`OccSim.trans`); an identity layer whose occurrences stand at
the places of occurrences of the source of the next part is absorbed (`OccSim.absorb`); a part of new letters without
occurrences beside a simulation keeps it (`OccSim.padL`, `OccSim.padR`). For a node with a nonempty word, a step of a
chain of a composite lies in an arm or is a band at the composite; in the second case the occurrences of the two arms
are continued by their targets and sources away from the new letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open Classical

section Filtered

/-- The letter at the place `k` of a list, away from the new letters, is the letter at its place among those. -/
theorem filt_place {l : List ((ℕ × ℕ) × Bool)} {N : ℕ × ℕ → Prop} {k : ℕ} {x : ℕ × ℕ} {a : Bool}
    (h : l[k]? = some (x, a)) (hn : ¬ N x) :
    ((l.filter (keepP N)).map Prod.fst)[(l.take k).countP (keepP N)]? = some x := by
  have := (getElem?_filter_iff (keepP N) l _ (x, a)).mpr ⟨k, h, by simp [keepP, hn], rfl⟩
  rw [List.getElem?_map, this]; rfl

theorem filt_get {l : List ((ℕ × ℕ) × Bool)} {N : ℕ × ℕ → Prop} {j : ℕ} {x : ℕ × ℕ}
    (h : ((l.filter (keepP N)).map Prod.fst)[j]? = some x) :
    ∃ k a, l[k]? = some (x, a) ∧ ¬ N x ∧ (l.take k).countP (keepP N) = j := by
  rw [List.getElem?_map] at h
  cases hj : (l.filter (keepP N))[j]? with
  | none => rw [hj] at h; cases h
  | some vb =>
    rw [hj] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨k, hk, hp, hc⟩ := (getElem?_filter_iff (keepP N) l j vb).mp hj
    refine ⟨k, vb.2, by rw [hk, ← h], ?_, hc⟩
    rw [← h]; simpa [keepP] using hp

theorem filt_pattern {l₁ l₂ : List ((ℕ × ℕ) × Bool)} {N₁ N₂ : ℕ × ℕ → Prop}
    (h : l₁.map (keepP N₁) = l₂.map (keepP N₂)) {k : ℕ} {x : ℕ × ℕ} {a : Bool} (hx : l₁[k]? = some (x, a))
    (hn : ¬ N₁ x) : ∃ y b, l₂[k]? = some (y, b) ∧
      ((l₂.filter (keepP N₂)).map Prod.fst)[(l₁.take k).countP (keepP N₁)]? = some y := by
  obtain ⟨⟨y, b⟩, hy, -, -, hj⟩ := filter_place_of_pattern h hx (by simp [keepP, hn])
  exact ⟨y, b, hy, by rw [List.getElem?_map, hj]; rfl⟩

theorem filt_false (l : List ((ℕ × ℕ) × Bool)) : l.filter (keepP (fun _ => False)) = l := by
  rw [List.filter_eq_self]; intro vb _; simp [keepP]

theorem filt_true (l : List ((ℕ × ℕ) × Bool)) : l.filter (keepP (fun _ => True)) = [] := by
  rw [List.filter_eq_nil_iff]; intro vb _; simp [keepP]

theorem newC_false (L : ℕ) : newC L (fun _ => False) (fun _ => False) = fun _ => False := by
  funext x; unfold newC; split <;> rfl

end Filtered

/-! ## The identity, and the moved maps of the occurrences -/

section Basic

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram}

/-- The map of the occurrences of a composite or a juxtaposition: by the first map on the first arm, by the second,
moved, on the second. -/
def backBC (L M : ℕ) (b₁ b₂ : ℕ → OccBlock → OccBlock) (q : ℕ) (B : OccBlock) : OccBlock :=
  if B.leaf < L then b₁ q B else shiftB M (b₂ q (unshiftB L B))

theorem backBC_lt {L M : ℕ} {b₁ b₂ : ℕ → OccBlock → OccBlock} {q : ℕ} {B : OccBlock} (h : B.leaf < L) :
    backBC L M b₁ b₂ q B = b₁ q B := by simp [backBC, h]

theorem backBC_ge {L M : ℕ} {b₁ b₂ : ℕ → OccBlock → OccBlock} {q : ℕ} {B : OccBlock} (h : L ≤ B.leaf) :
    backBC L M b₁ b₂ q B = shiftB M (b₂ q (unshiftB L B)) := by simp [backBC, not_lt.mpr h]

theorem backBC_shift (L M : ℕ) (b₁ b₂ : ℕ → OccBlock → OccBlock) (q : ℕ) (B : OccBlock) :
    backBC L M b₁ b₂ q (shiftB L B) = shiftB M (b₂ q B) := by
  rw [backBC_ge (by simp [shiftB]), unshiftB_shiftB]

theorem OccSim.refl (A : CExpr S) (addr : ℕ → ℕ) (GO GB : ℕ → Prop) :
    OccSim W A A id (fun _ => False) (fun _ => False) addr GO GB (fun _ => id) (fun _ => id) where
  occ _ _ _ x hx := ⟨id, x, hx, Relation.EqvGen.refl _⟩
  occNewB _ _ _ _ _ := id
  block _ _ _ h := h
  step _ _ _ _ h1 h2 h3 := Relation.EqvGen.rel _ _ ⟨h1, h2, h3⟩
  backFwd _ _ _ _ := Relation.EqvGen.refl _
  tgtBlock _ _ _ β _ hβ hks := ⟨β, hβ, hks, Relation.EqvGen.refl _⟩
  srcBlock _ _ _ β _ hβ hks := ⟨β, hβ, hks, Relation.EqvGen.refl _⟩

/-- A place list split at the leaf `M`: an occurrence below `M` stands in the first part, one at or above it in the
second, moved. -/
theorem split_block {l₁ l₂ : List (ℕ × ℕ)} {M : ℕ} (h₁ : ∀ y ∈ l₁, y.1 < M) {Q m : ℕ} {β : OccBlock}
    {ks : ℕ → ℕ} (h : ∀ p < m, (l₁ ++ l₂.map (shiftL M))[ks p]? = some (blockLetter W Q β p)) :
    (β.leaf < M → ∀ p < m, l₁[ks p]? = some (blockLetter W Q β p)) ∧
    (M ≤ β.leaf → ∀ p < m, l₁.length ≤ ks p ∧ l₂[ks p - l₁.length]? = some (blockLetter W Q (unshiftB M β) p)) := by
  refine ⟨fun hl p hp => ?_, fun hl p hp => ?_⟩
  · rcases getElem?_append_shift h₁ (h p hp) with ⟨-, h⟩ | ⟨h', -⟩
    · exact h
    · exact absurd h' (by rw [blockLetter_fst]; omega)
  · rcases getElem?_append_shift h₁ (h p hp) with ⟨h', -⟩ | ⟨-, hk, h⟩
    · exact absurd h' (by rw [blockLetter_fst]; omega)
    · exact ⟨hk, by rw [blockLetter_unshift]; exact h⟩

theorem join_block_left {l₁ l₂ : List (ℕ × ℕ)} {L Q m : ℕ} {D : OccBlock} {ks : ℕ → ℕ}
    (h : ∀ p < m, l₁[ks p]? = some (blockLetter W Q D p)) :
    ∀ p < m, (l₁ ++ l₂.map (shiftL L))[ks p]? = some (blockLetter W Q D p) := by
  intro p hp
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp (h p hp)
  rw [List.getElem?_append_left hlt]; exact h p hp

theorem join_block_right {l₁ l₂ : List (ℕ × ℕ)} {L Q m j : ℕ} {D : OccBlock} {ks : ℕ → ℕ} (hj : l₁.length = j)
    (hk : ∀ p < m, j ≤ ks p) (h : ∀ p < m, l₂[ks p - j]? = some (blockLetter W Q D p)) :
    ∀ p < m, (l₁ ++ l₂.map (shiftL L))[ks p]? = some (blockLetter W Q (shiftB L D) p) := by
  intro p hp
  rw [List.getElem?_append_right (by rw [hj]; exact hk p hp), hj, blockLetter_shift]
  exact getElem?_map_shiftL_of (h p hp)

theorem tgtN_mem_lt {c : CExpr S} {N : ℕ × ℕ → Prop} : ∀ y ∈ tgtN W c N, y.1 < leafCount c := fun _ h => tgtN_lt h

theorem srcN_mem_lt {c : CExpr S} {N : ℕ × ℕ → Prop} : ∀ y ∈ srcN W c N, y.1 < leafCount c := fun _ h => srcN_lt h

end Basic

/-! ## Juxtapositions -/

section Tensor

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A₁ A₂ B₁ B₂ : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ}
  {NA₁ NA₂ NB₁ NB₂ : ℕ × ℕ → Prop} {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB₁ bB₂ bF₁ bF₂ : ℕ → OccBlock → OccBlock}

/-- **A juxtaposition keeps the simulation of the occurrences**, for nodes with nonempty words, when the first arms
have as many letters away from the new letters in their targets and in their sources. -/
theorem OccSim.tensor (h₁ : OccSim W A₁ B₁ b₁ NA₁ NB₁ addr GO GB bB₁ bF₁)
    (h₂ : OccSim W A₂ B₂ b₂ NA₂ NB₂ addr GO GB bB₂ bF₂) (hpos : ∀ q, GB q → 0 < (W.word (addr q)).length)
    (hT : (tgtN W A₁ NA₁).length = (tgtN W B₁ NB₁).length) (hS : (srcN W A₁ NA₁).length = (srcN W B₁ NB₁).length) :
    OccSim W (.tensor A₁ A₂) (.tensor B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) addr GO GB
      (backBC (leafCount A₁) (leafCount B₁) bB₁ bB₂) (backBC (leafCount B₁) (leafCount A₁) bF₁ bF₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq p x hx
    rcases occLetter_tensor0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · obtain ⟨hn, y, hy, hly⟩ := h₁.occ q hq p x hx
      refine ⟨by rw [newC_lt hl]; exact hn, y, occLetter_tensor_left0 hy, ?_⟩
      rw [backC_lt hl]; exact hly.tensor_left
    · obtain ⟨hn, y, hy, hly⟩ := h₂.occ q hq p _ hx
      refine ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, shiftL (leafCount B₁) y, occLetter_tensor_right0 hy, ?_⟩
      rw [← shiftL_unshiftL hl, backC_shift]; exact linkedAt_tensor_right0 hly
  · intro q hq p y hy
    rcases occLetter_tensor0 hy with ⟨hl, hy⟩ | ⟨hl, hy⟩
    · rw [newC_lt hl]; exact h₁.occNewB q hq p y hy
    · rw [← shiftL_unshiftL hl, newC_shift]; exact h₂.occNewB q hq p _ hy
  · intro q hq β hβ
    rcases occAt_tensor0' hβ with ⟨hl, hβ⟩ | ⟨hl, hβ⟩
    · rw [backBC_lt hl]; exact occAt_tensor_left0 (h₁.block q hq β hβ)
    · rw [backBC_ge hl]; exact occAt_tensor_right0 (h₂.block q hq _ hβ)
  · intro q hq β β' hβ hβ' hs
    rcases chainStep_tensor0_cases B₁ B₂ (hpos q hq) hs with ⟨l1, l2, hs⟩ | ⟨l1, l2, hs⟩
    · rw [backBC_lt l1, backBC_lt l2]
      exact chainLinked_tensor_left0 _ _ (h₁.step q hq β β' (occAt_tensor_lt hβ l1) (occAt_tensor_lt hβ' l2) hs)
    · rw [backBC_ge l1, backBC_ge l2]
      exact chainLinked_tensor_right0 _ _ (h₂.step q hq _ _ (occAt_tensor_ge hβ l1) (occAt_tensor_ge hβ' l2) hs)
  · intro q hq β hβ
    rcases occAt_tensor0' hβ with ⟨hl, hβ1⟩ | ⟨hl, hβ1⟩
    · have hlt := occAt_leaf_lt W (h₁.block q hq β hβ1)
      rw [backBC_lt hl, backBC_lt hlt]
      exact chainLinked_tensor_left0 _ _ (h₁.backFwd q hq β hβ1)
    · rw [backBC_ge hl, backBC_shift]
      have := chainLinked_tensor_right0 A₁ A₂ (h₂.backFwd q hq _ hβ1)
      rwa [shiftB_unshiftB hl] at this
  · intro q hq hp0 β ks hβ hks
    simp only [tgtN_tensor0] at hks ⊢
    obtain ⟨hlo, hhi⟩ := split_block tgtN_mem_lt hks
    by_cases hl : β.leaf < leafCount B₁
    · obtain ⟨D, hD, hDk, hDc⟩ := h₁.tgtBlock q hq hp0 β ks (occAt_tensor_lt hβ hl) (hlo hl)
      exact ⟨D, occAt_tensor_left0 hD, join_block_left hDk, by rw [backBC_lt hl]; exact chainLinked_tensor_left0 _ _ hDc⟩
    · have hge := not_lt.mp hl
      obtain ⟨D, hD, hDk, hDc⟩ := h₂.tgtBlock q hq hp0 _ (fun p => ks p - (tgtN W B₁ NB₁).length)
        (occAt_tensor_ge hβ hge) (fun p hp => (hhi hge p hp).2)
      exact ⟨shiftB (leafCount A₁) D, occAt_tensor_right0 hD, join_block_right hT (fun p hp => (hhi hge p hp).1) hDk,
        by rw [backBC_ge hge]; exact chainLinked_tensor_right0 _ _ hDc⟩
  · intro q hq hp0 β ks hβ hks
    simp only [srcN_tensor0] at hks ⊢
    obtain ⟨hlo, hhi⟩ := split_block srcN_mem_lt hks
    by_cases hl : β.leaf < leafCount B₁
    · obtain ⟨D, hD, hDk, hDc⟩ := h₁.srcBlock q hq hp0 β ks (occAt_tensor_lt hβ hl) (hlo hl)
      exact ⟨D, occAt_tensor_left0 hD, join_block_left hDk, by rw [backBC_lt hl]; exact chainLinked_tensor_left0 _ _ hDc⟩
    · have hge := not_lt.mp hl
      obtain ⟨D, hD, hDk, hDc⟩ := h₂.srcBlock q hq hp0 _ (fun p => ks p - (srcN W B₁ NB₁).length)
        (occAt_tensor_ge hβ hge) (fun p hp => (hhi hge p hp).2)
      exact ⟨shiftB (leafCount A₁) D, occAt_tensor_right0 hD, join_block_right hS (fun p hp => (hhi hge p hp).1) hDk,
        by rw [backBC_ge hge]; exact chainLinked_tensor_right0 _ _ hDc⟩

end Tensor

/-! ## Composites -/

section Comp

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A₁ A₂ B₁ B₂ : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ}
  {NA₁ NA₂ NB₁ NB₂ : ℕ × ℕ → Prop} {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB₁ bB₂ bF₁ bF₂ : ℕ → OccBlock → OccBlock}

/-- **A composite whose parts meet with the same pattern of new letters keeps the simulation of the occurrences**, for
nodes with nonempty words, when no occurrence of the first arm of `B` reads a new letter of its target. -/
theorem OccSim.comp (h₁ : OccSim W A₁ B₁ b₁ NA₁ NB₁ addr GO GB bB₁ bF₁)
    (h₂ : OccSim W A₂ B₂ b₂ NA₂ NB₂ addr GO GB bB₂ bF₂) (hpos : ∀ q, GB q → 0 < (W.word (addr q)).length)
    (hA : (runTgt W A₁ 0).map (keepP NA₁) = (runSrc W A₂ 0).map (keepP NA₂))
    (hB : (runTgt W B₁ 0).map (keepP NB₁) = (runSrc W B₂ 0).map (keepP NB₂))
    (hBn : ∀ q, GB q → ∀ β, OccAt W B₁ (addr q) β → ∀ p < (W.word (addr q)).length, ∀ (k : ℕ) (a : Bool),
      (runTgt W B₁ 0)[k]? = some (blockLetter W (addr q) β p, a) → ¬ NB₁ (blockLetter W (addr q) β p)) :
    OccSim W (.comp A₁ A₂) (.comp B₁ B₂) (backC (leafCount A₁) (leafCount B₁) b₁ b₂)
      (newC (leafCount A₁) NA₁ NA₂) (newC (leafCount B₁) NB₁ NB₂) addr GO GB
      (backBC (leafCount A₁) (leafCount B₁) bB₁ bB₂) (backBC (leafCount B₁) (leafCount A₁) bF₁ bF₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq p x hx
    rcases occLetter_comp0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · obtain ⟨hn, y, hy, hly⟩ := h₁.occ q hq p x hx
      refine ⟨by rw [newC_lt hl]; exact hn, y, occLetter_comp_left0 hy, ?_⟩
      rw [backC_lt hl]; exact hly.comp_left
    · obtain ⟨hn, y, hy, hly⟩ := h₂.occ q hq p _ hx
      refine ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, shiftL (leafCount B₁) y, occLetter_comp_right0 hy, ?_⟩
      rw [← shiftL_unshiftL hl, backC_shift]; exact linkedAt_comp_right0 hly
  · intro q hq p y hy
    rcases occLetter_comp0 hy with ⟨hl, hy⟩ | ⟨hl, hy⟩
    · rw [newC_lt hl]; exact h₁.occNewB q hq p y hy
    · rw [← shiftL_unshiftL hl, newC_shift]; exact h₂.occNewB q hq p _ hy
  · intro q hq β hβ
    rcases occAt_comp0' hβ with ⟨hl, hβ⟩ | ⟨hl, hβ⟩
    · rw [backBC_lt hl]; exact occAt_comp_left0 (h₁.block q hq β hβ)
    · rw [backBC_ge hl]; exact occAt_comp_right0 (h₂.block q hq _ hβ)
  · intro q hq β β' hβ hβ' hs
    rcases chainStep_comp0_cases B₁ B₂ (hpos q hq) hs with ⟨l1, l2, hs⟩ | ⟨l1, l2, hs⟩ | ⟨l2, hband⟩
    · rw [backBC_lt l1, backBC_lt l2]
      exact chainLinked_comp0_mono W _ _ (h₁.step q hq β β' (occAt_comp_lt hβ l1) (occAt_comp_lt hβ' l2) hs)
    · rw [backBC_ge l1, backBC_ge l2]
      exact chainLinked_comp_right0 _ _ (h₂.step q hq _ _ (occAt_comp_ge hβ l1) (occAt_comp_ge hβ' l2) hs)
    · -- a band at the composite
      set m := (W.word (addr q)).length
      have l1 : β.leaf < leafCount B₁ := by
        obtain ⟨k, a, b, hk, -⟩ := hband 0 (hpos q hq)
        have := letterAt_range (runTgt_letter (ws := W) B₁ 0 _ (List.mem_of_getElem? hk))
        simpa [blockLetter_fst] using this.2
      have hβ₁ := occAt_comp_lt hβ l1
      have hβ₂ := occAt_comp_ge hβ' l2
      choose k a b hk1 hk2 using hband
      let j : ℕ → ℕ := fun p => if hp : p < m then ((runTgt W B₁ 0).take (k p hp)).countP (keepP NB₁) else 0
      have hj : ∀ p (hp : p < m), j p = ((runTgt W B₁ 0).take (k p hp)).countP (keepP NB₁) := fun p hp => by
        simp only [j, hp, ↓reduceDIte]
      have ht : ∀ p < m, (tgtN W B₁ NB₁)[j p]? = some (blockLetter W (addr q) β p) := fun p hp => by
        rw [hj p hp]; exact filt_place (hk1 p hp) (hBn q hq β hβ₁ p hp _ _ (hk1 p hp))
      have hs' : ∀ p < m, (srcN W B₂ NB₂)[j p]? = some (blockLetter W (addr q) (unshiftB (leafCount B₁) β') p) := fun p hp => by
        obtain ⟨y, b', hy, hjy⟩ := filt_pattern hB (hk1 p hp) (hBn q hq β hβ₁ p hp _ _ (hk1 p hp))
        rw [hk2 p hp] at hy
        simp only [Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, -⟩ := hy
        rw [hj p hp]; exact hjy
      obtain ⟨D₁, hD₁, hD₁k, hD₁c⟩ := h₁.tgtBlock q hq (hpos q hq) β j hβ₁ ht
      obtain ⟨D₂, hD₂, hD₂k, hD₂c⟩ := h₂.srcBlock q hq (hpos q hq) _ j hβ₂ hs'
      have hbandA : ∀ p < m, ∃ (k' : ℕ) (a' b' : Bool),
          (runTgt W A₁ 0)[k']? = some (blockLetter W (addr q) D₁ p, a') ∧
          (runSrc W A₂ 0)[k']? = some (blockLetter W (addr q) D₂ p, b') := by
        intro p hp
        obtain ⟨k', a', hk', hn', hc'⟩ := filt_get (hD₁k p hp)
        obtain ⟨y, b', hy, hjy⟩ := filt_pattern hA hk' hn'
        rw [hc'] at hjy
        have := hD₂k p hp
        unfold srcN at this
        rw [hjy, Option.some.injEq] at this
        exact ⟨k', a', b', hk', by rw [hy, this]⟩
      rw [backBC_lt l1, backBC_ge l2]
      exact (chainLinked_comp0_mono W _ _ hD₁c).trans _ _ _ ((Relation.EqvGen.rel _ _
        ⟨occAt_comp_left0 hD₁, occAt_comp_right0 hD₂, chainStep_comp_band A₁ A₂ hbandA⟩).trans _ _ _
        (chainLinked_comp_right0 A₁ A₂ hD₂c).symm)
  · intro q hq β hβ
    rcases occAt_comp0' hβ with ⟨hl, hβ1⟩ | ⟨hl, hβ1⟩
    · have hlt := occAt_leaf_lt W (h₁.block q hq β hβ1)
      rw [backBC_lt hl, backBC_lt hlt]
      exact chainLinked_comp0_mono W _ _ (h₁.backFwd q hq β hβ1)
    · rw [backBC_ge hl, backBC_shift]
      have := chainLinked_comp_right0 A₁ A₂ (h₂.backFwd q hq _ hβ1)
      rwa [shiftB_unshiftB hl] at this
  · intro q hq hp0 β ks hβ hks
    simp only [tgtN_comp0] at hks ⊢
    have hge : leafCount B₁ ≤ β.leaf := by
      have := List.mem_of_getElem? (hks 0 hp0)
      obtain ⟨y, -, e⟩ := List.mem_map.mp this
      have e1 := congrArg Prod.fst e
      simp only [shiftL, blockLetter_fst] at e1
      omega
    obtain ⟨D, hD, hDk, hDc⟩ := h₂.tgtBlock q hq hp0 _ ks (occAt_comp_ge hβ hge)
      (fun p hp => by rw [blockLetter_unshift]; exact getElem?_map_unshift (hks p hp))
    exact ⟨shiftB (leafCount A₁) D, occAt_comp_right0 hD, fun p hp => by rw [blockLetter_shift]; exact getElem?_map_shiftL_of (hDk p hp),
      by rw [backBC_ge hge]; exact chainLinked_comp_right0 _ _ hDc⟩
  · intro q hq hp0 β ks hβ hks
    simp only [srcN_comp0] at hks ⊢
    have hl : β.leaf < leafCount B₁ := by
      have := srcN_lt (List.mem_of_getElem? (hks 0 hp0))
      simpa [blockLetter_fst] using this
    obtain ⟨D, hD, hDk, hDc⟩ := h₁.srcBlock q hq hp0 β ks (occAt_comp_lt hβ hl) hks
    exact ⟨D, occAt_comp_left0 hD, hDk, by rw [backBC_lt hl]; exact chainLinked_comp0_mono W _ _ hDc⟩

end Comp

/-! ## Composing simulations -/

section Trans

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B C : CExpr S} {b₁ b₂ : ℕ × ℕ → ℕ × ℕ}
  {NA NB NC : ℕ × ℕ → Prop} {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB₁ bB₂ bF₁ bF₂ : ℕ → OccBlock → OccBlock}

/-- The chains of the middle expression go to chains of the first along the forward map. -/
theorem OccSim.chainFwd {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ} {NA NB : ℕ × ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock}
    (h : OccSim W A B back NA NB addr GO GB bB bF) {q : ℕ} (hq : GB q) {β β' : OccBlock}
    (hc : ChainLinked W B (addr q) β β') : ChainLinked W A (addr q) (bF q β) (bF q β') :=
  chainLinked_map (bF q) (fun _ _ h1 h2 h3 => h.step q hq _ _ h1 h2 h3) hc

/-- **Simulations of the occurrences compose** along a simulation of the runs of the middle expression. -/
theorem OccSim.trans (h₁ : OccSim W A B b₁ NA NB addr GO GB bB₁ bF₁) (h₂ : OccSim W B C b₂ NB NC addr GO GB bB₂ bF₂)
    (hR : RunSim W B C b₂ NB NC) :
    OccSim W A C (b₂ ∘ b₁) NA NC addr GO GB (fun q => bB₂ q ∘ bB₁ q) (fun q => bF₁ q ∘ bF₂ q) := by
  refine ⟨fun q hq p x hx => ?_, fun q hq p y hy => h₂.occNewB q hq p y hy, fun q hq β hβ => ?_,
    fun q hq β β' h1 h2 h3 => ?_, fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_,
    fun q hq hp0 β ks hβ hks => ?_⟩
  · obtain ⟨hn, y, hy, hly⟩ := h₁.occ q hq p x hx
    obtain ⟨-, z, hz, hlz⟩ := h₂.occ q hq p y hy
    exact ⟨hn, z, hz, hlz.trans _ _ _ (hR.linkBack hly (h₁.occNewB q hq p y hy))⟩
  · exact h₂.block q hq _ (h₁.block q hq β hβ)
  · exact h₁.chainFwd hq (h₂.step q hq β β' h1 h2 h3)
  · exact (h₁.backFwd q hq β hβ).trans _ _ _ (h₁.chainFwd hq (h₂.backFwd q hq _ (h₁.block q hq β hβ)))
  · obtain ⟨D, hD, hDk, hDc⟩ := h₂.tgtBlock q hq hp0 β ks hβ hks
    obtain ⟨D', hD', hD'k, hD'c⟩ := h₁.tgtBlock q hq hp0 D ks hD hDk
    exact ⟨D', hD', hD'k, (h₁.chainFwd hq hDc).trans _ _ _ hD'c⟩
  · obtain ⟨D, hD, hDk, hDc⟩ := h₂.srcBlock q hq hp0 β ks hβ hks
    obtain ⟨D', hD', hD'k, hD'c⟩ := h₁.srcBlock q hq hp0 D ks hD hDk
    exact ⟨D', hD', hD'k, (h₁.chainFwd hq hDc).trans _ _ _ hD'c⟩

end Trans

/-! ## Absorbing an identity layer -/

section Absorb

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {I B : CExpr S} {addr : ℕ → ℕ} {GO GB : ℕ → Prop}

/-- The map of the occurrences of `I ; B`: an occurrence of `I` to the chosen occurrence `pk` of `B`, the others
moved back. -/
def absorbB (I : CExpr S) (pk : ℕ → OccBlock → OccBlock) (q : ℕ) (β : OccBlock) : OccBlock :=
  if β.leaf < leafCount I then pk q β else unshiftB (leafCount I) β

theorem srcN_false (A : CExpr S) : srcN W A (fun _ => False) = (runSrc W A 0).map Prod.fst := by
  unfold srcN; rw [filt_false]

theorem tgtN_false (A : CExpr S) : tgtN W A (fun _ => False) = (runTgt W A 0).map Prod.fst := by
  unfold tgtN; rw [filt_false]

theorem getElem?_map_fst_pair {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} {x : ℕ × ℕ} (h : (l.map Prod.fst)[k]? = some x) :
    ∃ a, l[k]? = some (x, a) := by
  rw [List.getElem?_map] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; cases h
  | some vb => rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨vb.2, by rw [← h]⟩

/-- **An identity layer before `B` is absorbed by the occurrences**, when every occurrence of the layer stands at the
places of the source of `B` of an occurrence `pk` of `B`, and every occurrence of `B` at places of its source at the
places of the target and of the source of the layer of an occurrence of the layer. -/
theorem OccSim.absorb (hInd : ((runTgt W I 0).map Prod.fst).Nodup) (hlen : (runTgt W I 0).length = (runSrc W B 0).length)
    (pk : ℕ → OccBlock → OccBlock)
    (hpk : ∀ q, (GO q ∨ GB q) → ∀ β, OccAt W I (addr q) β → OccAt W B (addr q) (pk q β) ∧
      ∀ p < (W.word (addr q)).length, ∃ (k : ℕ) (a b : Bool), (runTgt W I 0)[k]? = some (blockLetter W (addr q) β p, a) ∧
        (runSrc W B 0)[k]? = some (blockLetter W (addr q) (pk q β) p, b))
    (hBI : ∀ q, GB q → 0 < (W.word (addr q)).length → ∀ β (ks : ℕ → ℕ), OccAt W B (addr q) β →
      (∀ p < (W.word (addr q)).length, ((runSrc W B 0).map Prod.fst)[ks p]? = some (blockLetter W (addr q) β p)) →
      ∃ D, OccAt W I (addr q) D ∧ ∀ p < (W.word (addr q)).length, ∃ a b : Bool,
        (runTgt W I 0)[ks p]? = some (blockLetter W (addr q) D p, a) ∧
        (runSrc W I 0)[ks p]? = some (blockLetter W (addr q) D p, b)) :
    OccSim W (.comp I B) B (absorbBack I B W) (fun _ => False) (fun _ => False) addr GO GB (absorbB I pk)
      (fun _ => shiftB (leafCount I)) := by
  refine ⟨fun q hq p x hx => ?_, fun _ _ _ _ _ => id, fun q hq β hβ => ?_, fun q hq β β' h1 h2 h3 => ?_,
    fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_, fun q hq hp0 β ks hβ hks => ?_⟩
  · refine ⟨id, ?_⟩
    rcases occLetter_comp0 hx with ⟨hl, hx⟩ | ⟨hl, hx⟩
    · obtain ⟨hp, β, hβ, rfl⟩ := (occLetter_iff W _ _ p _).mp hx
      obtain ⟨hpkO, hpkL⟩ := hpk q (.inl hq) β hβ
      obtain ⟨k, a, b, hk1, hk2⟩ := hpkL p hp
      obtain ⟨y, b', hy, he⟩ := absorbBack_tgt hInd hlen hk1
      rw [hk2] at hy
      simp only [Option.some.injEq, Prod.mk.injEq] at hy
      obtain ⟨rfl, -⟩ := hy
      exact ⟨_, (occLetter_iff W _ _ p _).mpr ⟨hp, _, hpkO, rfl⟩, by rw [he]; exact Relation.EqvGen.refl _⟩
    · refine ⟨_, hx, ?_⟩
      simp only [absorbBack, show ¬ x.1 < leafCount I from by omega, ↓reduceIte]
      exact Relation.EqvGen.refl _
  · unfold absorbB
    split_ifs with hl
    · exact (hpk q (.inr hq) β (occAt_comp_lt hβ hl)).1
    · exact occAt_comp_ge hβ (not_lt.mp hl)
  · exact Relation.EqvGen.rel _ _ ⟨occAt_comp_right0 h1, occAt_comp_right0 h2, chainStep_comp_right0 I B h3⟩
  · unfold absorbB
    split_ifs with hl
    · have hβI := occAt_comp_lt hβ hl
      obtain ⟨hpkO, hpkL⟩ := hpk q (.inr hq) β hβI
      exact Relation.EqvGen.rel _ _ ⟨hβ, occAt_comp_right0 hpkO, chainStep_comp_band I B hpkL⟩
    · rw [shiftB_unshiftB (not_lt.mp hl)]; exact Relation.EqvGen.refl _
  · refine ⟨shiftB (leafCount I) β, occAt_comp_right0 hβ, fun p hp => ?_, Relation.EqvGen.refl _⟩
    have e := tgtN_comp0 (W := W) I B (fun _ => False) (fun _ => False)
    rw [newC_false] at e
    rw [e, blockLetter_shift]; exact getElem?_map_shiftL_of (hks p hp)
  · rw [srcN_false] at hks
    obtain ⟨D, hD, hDk⟩ := hBI q hq hp0 β ks hβ hks
    refine ⟨D, occAt_comp_left0 hD, fun p hp => ?_, ?_⟩
    · have e := srcN_comp0 (W := W) I B (fun _ => False) (fun _ => False)
      rw [newC_false] at e
      obtain ⟨a, b, -, hb⟩ := hDk p hp
      rw [e, srcN_false, List.getElem?_map, hb]; rfl
    · refine Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨occAt_comp_left0 hD, occAt_comp_right0 hβ,
        chainStep_comp_band I B fun p hp => ?_⟩)
      obtain ⟨a, b, ha, -⟩ := hDk p hp
      obtain ⟨b', hb'⟩ := getElem?_map_fst_pair (hks p hp)
      exact ⟨ks p, a, b', ha, hb'⟩

end Absorb

/-! ## Padding by new letters without occurrences -/

section Pad

variable {n : ℕ} {S : CouponSignature n} {W : WordProgram} {A B : CExpr S} {back : ℕ × ℕ → ℕ × ℕ}
  {NA NB : ℕ × ℕ → Prop} {addr : ℕ → ℕ} {GO GB : ℕ → Prop} {bB bF : ℕ → OccBlock → OccBlock}

theorem tgtN_true (E : CExpr S) : tgtN W E (fun _ => True) = [] := by unfold tgtN; rw [filt_true]; rfl

theorem srcN_true (E : CExpr S) : srcN W E (fun _ => True) = [] := by unfold srcN; rw [filt_true]; rfl

theorem not_occLetter_of {E : CExpr S} {Q : ℕ} (hE : ∀ β, ¬ OccAt W E Q β) {p : ℕ} {x : ℕ × ℕ} :
    ¬ OccLetter W E Q p x := fun h => by
  obtain ⟨-, β, hβ, -⟩ := (occLetter_iff W _ _ p _).mp h; exact hE β hβ

/-- **A part of new letters without occurrences on the left of a simulation of the occurrences.** -/
theorem OccSim.padL (E : CExpr S) (h : OccSim W A B back NA NB addr GO GB bB bF)
    (hE : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W E (addr q) β) :
    OccSim W (.tensor E A) B (fun x => back (unshiftL (leafCount E) x)) (newC (leafCount E) (fun _ => True) NA) NB
      addr GO GB (fun q β => bB q (unshiftB (leafCount E) β)) (fun q β => shiftB (leafCount E) (bF q β)) := by
  refine ⟨fun q hq p x hx => ?_, h.occNewB, fun q hq β hβ => ?_, fun q hq β β' h1 h2 h3 => ?_,
    fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_, fun q hq hp0 β ks hβ hks => ?_⟩
  · rcases occLetter_tensor0 hx with ⟨-, hx⟩ | ⟨hl, hx⟩
    · exact absurd hx (not_occLetter_of (hE q (.inl hq)))
    · obtain ⟨hn, y, hy, hly⟩ := h.occ q hq p _ hx
      exact ⟨by rw [← shiftL_unshiftL hl, newC_shift]; exact hn, y, hy, hly⟩
  · rcases occAt_tensor0' hβ with ⟨-, hβ⟩ | ⟨-, hβ⟩
    · exact absurd hβ (hE q (.inr hq) β)
    · exact h.block q hq _ hβ
  · exact chainLinked_tensor_right0 E A (h.step q hq β β' h1 h2 h3)
  · rcases occAt_tensor0' hβ with ⟨-, hβ1⟩ | ⟨hl, hβ1⟩
    · exact absurd hβ1 (hE q (.inr hq) β)
    · have := chainLinked_tensor_right0 E A (h.backFwd q hq _ hβ1)
      rwa [shiftB_unshiftB hl] at this
  · obtain ⟨D, hD, hDk, hDc⟩ := h.tgtBlock q hq hp0 β ks hβ hks
    refine ⟨shiftB (leafCount E) D, occAt_tensor_right0 hD, fun p hp => ?_, chainLinked_tensor_right0 E A hDc⟩
    rw [tgtN_tensor0, tgtN_true, List.nil_append, blockLetter_shift]; exact getElem?_map_shiftL_of (hDk p hp)
  · obtain ⟨D, hD, hDk, hDc⟩ := h.srcBlock q hq hp0 β ks hβ hks
    refine ⟨shiftB (leafCount E) D, occAt_tensor_right0 hD, fun p hp => ?_, chainLinked_tensor_right0 E A hDc⟩
    rw [srcN_tensor0, srcN_true, List.nil_append, blockLetter_shift]; exact getElem?_map_shiftL_of (hDk p hp)

/-- **A part of new letters without occurrences on the right of a simulation of the occurrences.** -/
theorem OccSim.padR (E : CExpr S) (h : OccSim W A B back NA NB addr GO GB bB bF)
    (hE : ∀ q, (GO q ∨ GB q) → ∀ β, ¬ OccAt W E (addr q) β) :
    OccSim W (.tensor A E) B back (newC (leafCount A) NA (fun _ => True)) NB addr GO GB bB bF := by
  refine ⟨fun q hq p x hx => ?_, h.occNewB, fun q hq β hβ => ?_, fun q hq β β' h1 h2 h3 => ?_,
    fun q hq β hβ => ?_, fun q hq hp0 β ks hβ hks => ?_, fun q hq hp0 β ks hβ hks => ?_⟩
  · rcases occLetter_tensor0 hx with ⟨hl, hx⟩ | ⟨-, hx⟩
    · obtain ⟨hn, y, hy, hly⟩ := h.occ q hq p _ hx
      exact ⟨by rw [newC_lt hl]; exact hn, y, hy, hly⟩
    · exact absurd hx (not_occLetter_of (hE q (.inl hq)))
  · rcases occAt_tensor0' hβ with ⟨-, hβ⟩ | ⟨-, hβ⟩
    · exact h.block q hq _ hβ
    · exact absurd hβ (hE q (.inr hq) _)
  · exact chainLinked_tensor_left0 A E (h.step q hq β β' h1 h2 h3)
  · rcases occAt_tensor0' hβ with ⟨-, hβ1⟩ | ⟨-, hβ1⟩
    · exact chainLinked_tensor_left0 A E (h.backFwd q hq _ hβ1)
    · exact absurd hβ1 (hE q (.inr hq) _)
  · obtain ⟨D, hD, hDk, hDc⟩ := h.tgtBlock q hq hp0 β ks hβ hks
    refine ⟨D, occAt_tensor_left0 hD, fun p hp => ?_, chainLinked_tensor_left0 A E hDc⟩
    rw [tgtN_tensor0, tgtN_true, List.map_nil, List.append_nil]; exact hDk p hp
  · obtain ⟨D, hD, hDk, hDc⟩ := h.srcBlock q hq hp0 β ks hβ hks
    refine ⟨D, occAt_tensor_left0 hD, fun p hp => ?_, chainLinked_tensor_left0 A E hDc⟩
    rw [srcN_tensor0, srcN_true, List.map_nil, List.append_nil]; exact hDk p hp

end Pad

end SymPlGH.Paper.Section14Record
