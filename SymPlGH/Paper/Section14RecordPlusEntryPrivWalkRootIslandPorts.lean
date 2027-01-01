module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkRootPortsC
public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkIslandsLeafWords
public import SymPlGH.Paper.Section14RecordPlusEntryIslandKitLeaf

/-!
# The boundary words of the leaves and of the island cores (Section 14.10)

The source and target words of the expansion of a leaf are its port words, read through the letters of the expansion
(`boundaryIn_table`, `boundaryIn_identity`, `boundaryIn_cup`, `boundaryIn_cap`, `boundaryIn_read`,
`boundaryIn_select`, `boundaryIn_occ`).

An island core reads its source at the port of the bank current and writes its target at the written words of its
strips (the strip word and its dual) and of its listed readouts (`boundaryIn_islandCore`, with the condition
`islandTgtWords`); its decoders read their legs at the port of the strand (`enlargedLegsC_islandCore`). Written after
a program, the written words at those places are the words of the ports of the strips, their duals and the words of
the listed readouts (`islandTgtWords_of_lists`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The leaves -/

section Leaves

variable {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (ws : WordProgram) (good₀ : Fin n → Prop)

/-- The letters of a word are in `good₀` through the letters of the expansion. -/
def WordGood (w : Word) : Prop := ∀ a ∈ w, good₀ (Xc.letterOf a)

variable {Xc ws good₀}

theorem wordGood_append {u v : Word} (hu : WordGood Xc good₀ u) (hv : WordGood Xc good₀ v) :
    WordGood Xc good₀ (u ++ v) := fun a ha => (List.mem_append.mp ha).elim (hu a) (hv a)

theorem tgtIn_table {l : ℕ} {s t : ℕ × Bool} (ht : WordGood Xc good₀ (portWordAt ws t)) :
    CExpr.TgtIn Xc ws good₀ (.table l s t) := by
  intro E ps hE a ha
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact ht x hx

theorem srcIn_table {l : ℕ} {s t : ℕ × Bool} (hs : WordGood Xc good₀ (portWordAt ws s)) :
    CExpr.SrcIn Xc ws good₀ (.table l s t) := by
  intro E ps hE a ha
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact hs x hx

theorem boundaryIn_table {l : ℕ} {s t : ℕ × Bool} (hs : WordGood Xc good₀ (portWordAt ws s))
    (ht : WordGood Xc good₀ (portWordAt ws t)) : CExpr.BoundaryIn Xc ws good₀ (.table l s t) :=
  CExpr.boundaryIn_of (srcIn_table hs) (tgtIn_table ht)

theorem boundaryIn_identity {p : ℕ × Bool} (h : WordGood Xc good₀ (portWordAt ws p)) :
    CExpr.BoundaryIn Xc ws good₀ (.identity p) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;>
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact h x hx

theorem boundaryIn_cup {p : ℕ × Bool} (h : WordGood Xc good₀ (portWordAt ws p))
    (hd : WordGood Xc good₀ (WordNode.dualWord (portWordAt ws p))) : CExpr.BoundaryIn Xc ws good₀ (.cup p) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  refine ⟨fun a ha => absurd ha List.not_mem_nil, fun a ha => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact wordGood_append h hd x hx

theorem boundaryIn_cap {p : ℕ × Bool} (h : WordGood Xc good₀ (portWordAt ws p))
    (hd : WordGood Xc good₀ (WordNode.dualWord (portWordAt ws p))) : CExpr.BoundaryIn Xc ws good₀ (.cap p) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.map_eq_some_iff, Prod.mk.injEq] at hE
  obtain ⟨e, -, rfl, -⟩ := hE
  refine ⟨fun a ha => ?_, fun a ha => absurd ha List.not_mem_nil⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact wordGood_append hd h x hx

theorem boundaryIn_read {a : Fin n} (h : good₀ a) : CExpr.BoundaryIn Xc ws good₀ (.read a) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact ⟨fun b hb => (List.mem_singleton.mp hb) ▸ h, fun b hb => (List.mem_singleton.mp hb) ▸ h⟩

theorem boundaryIn_select {ls : List (Fin n)} (h : ∀ a ∈ ls, good₀ a) :
    CExpr.BoundaryIn Xc ws good₀ (.select ls) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact ⟨h, h⟩

theorem boundaryIn_occ {k : Fin S.coupons} (hi : ∀ a ∈ S.input k, good₀ a) (ho : ∀ a ∈ S.output k, good₀ a) :
    CExpr.BoundaryIn Xc ws good₀ (.occ k) := by
  intro E ps hE
  simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, -⟩ := hE
  exact ⟨hi, ho⟩

end Leaves

/-! ## The island cores -/

section Island

variable {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (ws : WordProgram) (good₀ : Fin n → Prop)
  (I : IslandPorts S)

/-- **The target words of the enlarged recursion of a tree are in `good₀`**: the written strip word and its dual at
every strip, and the written word of every listed readout. -/
def islandTgtWords : GTree → ℕ → Prop
  | .unit, _ => True
  | .prod a b, k => islandTgtWords a k ∧ islandTgtWords b (k + a.islandWords)
  | .strip _ c, k => WordGood Xc good₀ (portWordAt ws (I.wp k)) ∧ WordGood Xc good₀ (portWordAt ws (I.wp (k + 1))) ∧
      islandTgtWords c (k + 3)
  | .dec _ _, k => WordGood Xc good₀ (portWordAt ws (I.wp k))

variable {Xc ws good₀ I}

/-- **The enlarged recursion of a tree has its target words in `good₀`** when its written targets are. -/
theorem tgtIn_islandBody : ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandTgtWords Xc ws good₀ I g k →
    islandBody I g k = some e → CExpr.TgtIn Xc ws good₀ e
  | .unit, _, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, hw, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact tgtIn_islandBody b _ _ hw.2 hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact tgtIn_islandBody a _ _ hw.1 ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact CExpr.tgtIn_comp (CExpr.tgtIn_tensor (tgtIn_islandBody a _ _ hw.1 ha)
                (tgtIn_islandBody b _ _ hw.2 hb))
  | .strip Y c, k, e, hw, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact CExpr.tgtIn_comp (CExpr.tgtIn_tensor (boundaryIn_identity hw.1).tgt_in
        (CExpr.tgtIn_tensor (tgtIn_islandBody c _ _ hw.2.2 he') (boundaryIn_identity hw.2.1).tgt_in))
  | .dec l Z, k, e, hw, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact CExpr.tgtIn_comp (tgtIn_table hw)

/-- **An island core has its boundary words in `good₀`** when the port of the bank current and the written targets of
its recursion carry words in `good₀`. -/
theorem boundaryIn_islandCore {pN : ℕ × Bool} {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c)
    (hN : WordGood Xc good₀ (portWordAt ws pN)) (hw : islandTgtWords Xc ws good₀ I g 0) :
    CExpr.BoundaryIn Xc ws good₀ c := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact CExpr.boundaryIn_of (CExpr.srcIn_comp (srcIn_table hN))
    (CExpr.tgtIn_comp (CExpr.tgtIn_comp (tgtIn_islandBody g 0 e hw he)))

variable (sm : Fin n → Bool) (lo : Letter → Fin n)

/-- **The decoders of the enlarged recursion of a tree read their legs at the port of the strand.** -/
theorem enlargedLegsC_islandBody (hA : ∀ a ∈ portWordAt ws (I.a, false), sm (lo a) = true) :
    ∀ (g : GTree) (k : ℕ) (e : CExpr S), islandBody I g k = some e → EnlargedLegsC sm lo ws e
  | .unit, _, _, h => by simp [islandBody] at h
  | .prod a b, k, e, h => by
      unfold islandBody at h
      cases ha : islandBody I a k with
      | none =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none => rw [ha, hb] at h; simp at h
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact enlargedLegsC_islandBody hA b _ _ hb
      | some ea =>
          cases hb : islandBody I b (k + a.islandWords) with
          | none =>
              rw [ha, hb] at h
              cases h
              exact enlargedLegsC_islandBody hA a _ _ ha
          | some eb =>
              rw [ha, hb] at h
              cases h
              exact ⟨enlargedLegsC_islandBody hA a _ _ ha, enlargedLegsC_islandBody hA b _ _ hb⟩
  | .strip Y c, k, e, h => by
      unfold islandBody at h
      obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨trivial, enlargedLegsC_islandBody hA c _ _ he', trivial⟩
  | .dec l Z, k, e, h => by
      unfold islandBody at h
      obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hA

/-- **The decoders of an island core read their legs at the port of the strand.** -/
theorem enlargedLegsC_islandCore (hA : ∀ a ∈ portWordAt ws (I.a, false), sm (lo a) = true) {pN : ℕ × Bool}
    {g : GTree} {c : CExpr S} (h : islandCore I pN g = some c) : EnlargedLegsC sm lo ws c := by
  unfold islandCore at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  exact enlargedLegsC_islandBody sm lo hA g 0 e he

end Island

/-! ## The written targets of an island core written after a program -/

section Lists

variable {n : ℕ} {S : CouponSignature n} (Xc : CompressedExpansion S) (good₀ : Fin n → Prop)
  (leafP : Letter → ℕ × Bool) (A : Letter) (Zw : ℕ → Word)
  (m : ℕ) (g₀ : GPTree) (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ) (dec : ℕ → Option (Fin S.coupons))
  (W : WordProgram) (word : ℕ → Word) (lab : ℕ → ℕ)

/-- The written targets of the recursion of a subtree, at its offset in the recursion of the tree. -/
theorem islandTgtWords_aux
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    :
    ∀ (t : GPTree) (k : ℕ), (∀ j ξ, (islandLists leafP A Zw t)[j]? = some ξ →
        (islandLists leafP A Zw g₀)[k + j]? = some ξ) →
      (∀ y ∈ t.ports, WordGood Xc good₀ (SymPlGH.Record.Direct.portWord word y) ∧
        WordGood Xc good₀ (SymPlGH.Record.Direct.portWord word (y.1, !y.2))) →
      (∀ d ∈ t.decs, WordGood Xc good₀ (Zw d) ∧ ∀ a ∈ Zw d, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) →
      islandTgtWords Xc W good₀ (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec)
        (t.toG word lab Zw) k
  | .unit, _, _, _, _ => trivial
  | .prod a b, k, hsub, hY, hZ => by
      refine ⟨islandTgtWords_aux hW a k (fun j ξ h => ?_)
        (fun y hy => hY y (List.mem_append_left _ hy)) (fun d hd => hZ d (List.mem_append_left _ hd)), ?_⟩
      · refine hsub j ξ ?_
        simp only [islandLists]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
        exact h
      · rw [GPTree.islandWords_toG]
        refine islandTgtWords_aux hW b (k + a.islandWords) (fun j ξ h => ?_)
          (fun y hy => hY y (List.mem_append_right _ hy)) (fun d hd => hZ d (List.mem_append_right _ hd))
        have h' := hsub (a.islandWords + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by rw [length_islandLists]; omega), length_islandLists]
          simpa using h)
        rwa [← Nat.add_assoc] at h'
  | .strip y c, k, hsub, hY, hZ => by
      have hpl : ∀ j ξ, (islandLists leafP A Zw (.strip y c))[j]? = some ξ →
          W.word (islandAddr leafP A Zw m g₀ (3 + (k + j))) = SymPlGH.Record.Direct.crossWord word ξ := by
        intro j ξ h
        refine hW _ ξ ?_
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using hsub j ξ h
      have h0 := hpl 0 [y] (by simp [islandLists])
      have h1 := hpl 1 [(y.1, !y.2)] (by simp [islandLists])
      refine ⟨?_, ?_, ?_⟩
      · show WordGood Xc good₀ (portWordAt W (islandAddr leafP A Zw m g₀ (3 + k), false))
        rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true)]
        rw [show k = k + 0 from rfl, h0]
        simpa [SymPlGH.Record.Direct.crossWord] using (hY y (by simp [GPTree.ports])).1
      · show WordGood Xc good₀ (portWordAt W (islandAddr leafP A Zw m g₀ (3 + (k + 1)), false))
        rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), h1]
        simpa [SymPlGH.Record.Direct.crossWord] using (hY y (by simp [GPTree.ports])).2
      · refine islandTgtWords_aux hW c (k + 3) (fun j ξ h => ?_)
          (fun y' hy => hY y' (by simp [GPTree.ports, hy])) (fun d hd => hZ d (by simpa [GPTree.decs] using hd))
        have h' := hsub (3 + j) ξ (by
          simp only [islandLists]
          rw [List.getElem?_append_right (by simp)]
          simpa using h)
        rwa [show k + (3 + j) = k + 3 + j by omega] at h'
  | .dec d, k, hsub, _, hZ => by
      have h0 := hsub 0 (wordPorts leafP (Zw d)) (by simp [islandLists])
      have h3 : (islandPortLists leafP A Zw g₀)[3 + k]? = some (wordPorts leafP (Zw d)) := by
        unfold islandPortLists
        rw [List.getElem?_append_right (by simp)]
        simpa using h0
      show WordGood Xc good₀ (portWordAt W (islandAddr leafP A Zw m g₀ (3 + k), false))
      have hd := hZ d (by simp [GPTree.decs])
      rw [portWordAt, ite_eq_right_iff.mpr (fun h => absurd h Bool.false_ne_true), hW _ _ h3,
        crossWord_wordPorts_of _ hd.2]
      exact hd.1

/-- **The written targets of an island core written after a program are in `good₀`** when the written words are the
words of the port lists, the ports of the strips and their duals carry words in `good₀`, and so do the words of the
listed readouts, whose letter ports read their letters. -/
theorem islandTgtWords_of_lists
    (hW : ∀ k ξ, (islandPortLists leafP A Zw g₀)[k]? = some ξ →
      W.word (islandAddr leafP A Zw m g₀ k) = SymPlGH.Record.Direct.crossWord word ξ)
    (hY : ∀ y ∈ g₀.ports, WordGood Xc good₀ (SymPlGH.Record.Direct.portWord word y) ∧
      WordGood Xc good₀ (SymPlGH.Record.Direct.portWord word (y.1, !y.2)))
    (hZ : ∀ d ∈ g₀.decs, WordGood Xc good₀ (Zw d) ∧ ∀ a ∈ Zw d, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) :
    islandTgtWords Xc W good₀ (islandPortsAt leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec)
      (g₀.toG word lab Zw) 0 :=
  islandTgtWords_aux Xc good₀ leafP A Zw m g₀ empty labCl labCu labDp labSl labDl dec W word lab hW g₀ 0
    (fun j ξ h => by simpa using h) hY hZ

end Lists

end SymPlGH.Paper.Section14Record
