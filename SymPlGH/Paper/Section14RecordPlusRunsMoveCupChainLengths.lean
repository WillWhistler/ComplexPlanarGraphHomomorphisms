module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupChainTarget
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTagged
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRotStep

/-!
# The lengths along a chain of placed cups on cut items (Lemma 14.39(d))

On an expression whose target has the letters of the ports of the items `s.1 ++ s.2`, the `k`-th placed cup of the
chain on the cut `s` (`PlusCatalogue.cupData`) reads, before the cup, the letters of the ports of the items before the
cut with the first `k` pieces, and after it those of the duals of the first `k` pieces and of the items after the cut;
the target of the chain after `k` cups has as many letters as both (`length_runTgt_chainE_cupDatas`). The first
letters of the first `k` cups are as many as the letters of the ports of the first `k` pieces
(`length_cupFwdR_cupDatas`). So the chain meets the length premises of `traceR_runTgt_chain` and `traceR_letter` at
the cut `A`, the number of letters of the ports of the items before the cut (`cupDatas_lengths`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

namespace PlusCatalogue

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

theorem length_runTgt_idPorts (ps : List (ℕ × Bool)) (o : ℕ) :
    (runTgt (Cat.plusProgram ws) (Cat.idPorts ws ps) o).length = Cat.pLen ws ps := by
  rw [← length_tgtL]; exact length_tgtL_idPorts' Cat ws ps o

theorem pLen_append_ (a b : List (ℕ × Bool)) : Cat.pLen ws (a ++ b) = Cat.pLen ws a + Cat.pLen ws b := by
  simp [PlusCatalogue.pLen]

theorem ports_append_ (a b : List Item) : Cat.ports ws (a ++ b) = Cat.ports ws a ++ Cat.ports ws b := by
  simp [PlusCatalogue.ports]

theorem pLen_ports_node (p : ℕ) (b : Bool) : Cat.pLen ws (Cat.ports ws [Item.node p b]) = Cat.plen ws (Cat.flatAddr ws p, b) := by
  simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, PlusCatalogue.pLen]

theorem plen_node_true (p : ℕ) : Cat.plen ws (Cat.flatAddr ws p, true) = Cat.plen ws (Cat.flatAddr ws p, false) :=
  plen_dual Cat ws (Cat.flatAddr ws p, false)

/-- **The target of the chain after `k` cups**: as many letters as the ports of the items before the cut with the first
`k` pieces, and of the duals of the first `k` pieces with the items after the cut. -/
theorem length_runTgt_chainE_cupDatas (x : CExpr P.R.signature) (s : List Item × List Item) (pn : List ℕ)
    (hx : (runTgt (Cat.plusProgram ws) x 0).length = Cat.pLen ws (Cat.ports ws (s.1 ++ s.2))) :
    ∀ k ≤ pn.length, (runTgt (Cat.plusProgram ws) (Cat.chainE ws x (Cat.cupDatas ws s pn k)) 0).length =
      Cat.pLen ws (Cat.ports ws (s.1 ++ fwdItems (pn.take k))) +
        Cat.pLen ws (Cat.ports ws (dualRevItems (pn.take k) ++ s.2))
  | 0, _ => by
    simp only [cupDatas, List.range_zero, List.map_nil, chainE, List.take_zero]
    rw [hx, ports_append_, pLen_append_]
    simp [fwdItems, dualRevItems]
  | k + 1, hk => by
    have ih := length_runTgt_chainE_cupDatas x s pn hx k (by omega)
    rw [cupDatas_succ, runTgt_chainE_snoc, runTgt_cupStepM]
    simp only [List.length_append, List.length_reverse, lettersAt, List.length_map, List.length_range,
      length_runTgt_idPorts, cupData]
    rw [fwdItems_take_succ pn k (by omega), dualRevItems_take_succ pn k (by omega)]
    rw [show Item.node (pn.getD k 0) true :: dualRevItems (pn.take k) ++ s.2 =
      [Item.node (pn.getD k 0) true] ++ (dualRevItems (pn.take k) ++ s.2) from rfl]
    simp only [← List.append_assoc, ports_append_, pLen_append_, pLen_ports_node, plen_node_true]
    simp only [PlusCatalogue.plen]
    omega

/-- **The first letters of the first `k` cups** are as many as the letters of the ports of the first `k` pieces. -/
theorem length_cupFwdR_cupDatas (x : CExpr P.R.signature) (s : List Item × List Item) (pn : List ℕ) :
    ∀ k ≤ pn.length, (Cat.cupFwdR ws (Cat.plusProgram ws) x (Cat.cupDatas ws s pn k).reverse).length =
      Cat.pLen ws (Cat.ports ws (fwdItems (pn.take k)))
  | 0, _ => by simp [cupDatas, cupFwdR, fwdItems, PlusCatalogue.ports, PlusCatalogue.pLen]
  | k + 1, hk => by
    have ih := length_cupFwdR_cupDatas x s pn k (by omega)
    rw [cupDatas_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, cupFwdR,
      List.length_append, ih, fwdItems_take_succ pn k (by omega), ports_append_, pLen_append_, pLen_ports_node]
    simp [cupData, PlusCatalogue.plen]

theorem suffix_reverse_cupDatas (s : List Item × List Item) (pn : List ℕ) :
    ∀ (n : ℕ) (l : List CupData), l <:+ (Cat.cupDatas ws s pn n).reverse → ∃ k ≤ n, l = (Cat.cupDatas ws s pn k).reverse
  | 0, l, h => ⟨0, le_refl 0, by simpa [cupDatas] using h⟩
  | n + 1, l, h => by
    rw [cupDatas_succ, List.reverse_append, List.reverse_singleton, List.singleton_append] at h
    rcases List.suffix_cons_iff.mp h with h | h
    · refine ⟨n + 1, le_refl _, ?_⟩
      rw [h, cupDatas_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    · obtain ⟨k, hk, e⟩ := suffix_reverse_cupDatas s pn n l h
      exact ⟨k, by omega, e⟩

/-- **The chain on cut items meets the length premises at the cut `A`** (the letters of the ports of the items before
the cut). -/
theorem cupDatas_lengths (x : CExpr P.R.signature) (s : List Item × List Item) (pn : List ℕ)
    (hx : (runTgt (Cat.plusProgram ws) x 0).length = Cat.pLen ws (Cat.ports ws (s.1 ++ s.2))) :
    ∀ s' ts', s' :: ts' <:+ (Cat.cupDatas ws s pn pn.length).reverse →
      (runTgt (Cat.plusProgram ws) (Cat.idPorts ws s'.1)
          (leafCount (Cat.cupChainR ws x ts'))).length =
        Cat.pLen ws (Cat.ports ws s.1) + (Cat.cupFwdR ws (Cat.plusProgram ws) x ts').length ∧
      (runTgt (Cat.plusProgram ws) (Cat.idPorts ws s'.1) (leafCount (Cat.cupChainR ws x ts'))).length +
        (runTgt (Cat.plusProgram ws) (Cat.idPorts ws s'.2.2)
          (leafCount (Cat.cupChainR ws x ts') + leafCount (Cat.idPorts ws s'.1) + 1)).length =
        (runTgt (Cat.plusProgram ws) (Cat.cupChainR ws x ts') 0).length := by
  intro s' ts' h
  obtain ⟨k, hk, e⟩ := suffix_reverse_cupDatas s pn pn.length _ h
  have hk' : k ≠ 0 := by rintro rfl; simp [cupDatas] at e
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [cupDatas_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hT := length_runTgt_chainE_cupDatas x s pn hx j (by omega)
  rw [chainE_eq_cupChainR] at hT
  simp only [length_runTgt_idPorts, cupData]
  rw [length_cupFwdR_cupDatas x s pn j (by omega), hT, ports_append_, pLen_append_]
  exact ⟨rfl, rfl⟩

end PlusCatalogue

end SymPlGH.Paper.Section14Record
