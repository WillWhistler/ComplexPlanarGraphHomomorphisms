module

public import SymPlGH.Paper.Section14PlusWrapCut

/-! Exact intervals of cup blocks inside the original compressed bend. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

variable {o k i t : ℕ} {b : Bool} {a : Occ}


/-- Reading a flattened decoration node passes through its unique slot unchanged. -/
private theorem occOf_decoAt {X : ℕ} (hi : i < Cat.n0 r.program) (hX : X < i)
    (hn : (Cat.flat r.program).getD i .empty = .cat X i) (a : Occ) :
    Record.flen Cat K r i = Record.flen Cat K r X ∧
    Record.occOf Cat K r (partOcc i 0 a) = Record.occOf Cat K r a := by
  have he : (Record.tws Cat K r).getD i .empty = .cat X i :=
    (tws_getD_flat Cat K r hi).trans hn
  have hlen : Record.flen Cat K r i = Record.flen Cat K r X := by
    unfold Record.flen
    simp [cat_facts he, hX]
  refine ⟨hlen, ?_⟩
  have hs : Record.slotOf Cat K r i 0 = some (X, 0, false) := by
    unfold Record.slotOf
    rw [he]
    rfl
  rw [occOf_partOcc hs, hlen]
  simp [subBlock]

section Flat

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hb : Backward r.program)

include hf ha hb

/-- Both child intervals of a flattened concatenation. Reversal exchanges which
child begins at the common starting point. Empty factors are allowed. -/
theorem occOf_catAddress (h : Record.occOf Cat K r a = ⟨o, k, t, b⟩)
    {l u : ℕ} (hi : i < r.program.length) (hn : r.program.getD i .empty = .cat l u) :
    let L := Record.flen Cat K r (Cat.flatAddr r.program l)
    let U := Record.flen Cat K r (Cat.flatAddr r.program u)
    let X := Cat.flatAddr r.program i
    Record.flen Cat K r X = L + U ∧
    Record.occOf Cat K r (catAddress X 0 a) = ⟨o, k, if b then t+U else t, b⟩ ∧
    Record.occOf Cat K r (catAddress X 1 a) = ⟨o, k, if b then t else t+L, b⟩ := by
  obtain ⟨s, he, ht, hc, hl, hu, hls, hus, -⟩ := flatD_cat wl r.program hb hi hn
  rw [← hf] at ht hc hl hu
  change s + 2 < Cat.n0 r.program at ht
  rw [ha, he]
  have ew := (tws_getD_flat Cat K r ht).trans hc
  have hlen : Record.flen Cat K r (s+2) = Record.flen Cat K r s + Record.flen Cat K r (s+1) := by
    unfold Record.flen
    rw [cat_facts ew, ite_eq_left (by omega), ite_eq_left (by omega), List.length_append]
  have hs : Record.slotOf Cat K r (s + 2) 0 = some (s, 0, false) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r ht, hc]
    rfl
  have hs' : Record.slotOf Cat K r (s + 2) 1 =
      some (s + 1, Record.flen Cat K r s, false) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r ht, hc]
    simp only [show s < s + 2 by omega, ↓reduceIte]
  obtain ⟨eL, e0⟩ := occOf_decoAt (K := K) (by omega) hls hl (partOcc (s+2) 0 a)
  obtain ⟨eU, e1⟩ := occOf_decoAt (K := K) (by omega) (by omega) hu (partOcc (s+2) 1 a)
  simp only [catAddress, Nat.add_sub_cancel, Nat.add_zero, e0, e1, occOf_partOcc hs,
    occOf_partOcc hs', h, hlen, eL, eU]
  cases b <;> simp [subBlock]
  omega

/-- A dual preserves the interval and reverses its reading. -/
theorem occOf_dualAddress (h : Record.occOf Cat K r a = ⟨o, k, t, b⟩)
    {j : ℕ} (hi : i < r.program.length) (hn : r.program.getD i .empty = .dual j) :
    let X := Cat.flatAddr r.program i
    Record.flen Cat K r X = Record.flen Cat K r (Cat.flatAddr r.program j) ∧
    Record.occOf Cat K r (dualAddress X a) = ⟨o, k, t, !b⟩ := by
  obtain ⟨s, he, ht, hd, hj, hjs, -⟩ := flatD_dual wl r.program hb hi hn
  rw [← hf] at ht hd hj
  change s + 1 < Cat.n0 r.program at ht
  rw [ha, he]
  have ew := (tws_getD_flat Cat K r ht).trans hd
  have hlen : Record.flen Cat K r (s+1) = Record.flen Cat K r s := by
    unfold Record.flen
    rw [dual_facts ew, ite_eq_left (by omega), Section14Record.length_dualWord]
  have hs : Record.slotOf Cat K r (s + 1) 0 = some (s, 0, true) := by
    unfold Record.slotOf
    rw [ew]
    rfl
  obtain ⟨eL, e0⟩ := occOf_decoAt (K := K) (by omega) hjs hj (partOcc (s+1) 0 a)
  simp [dualAddress, e0, occOf_partOcc hs, h, hlen, eL, subBlock]

end Flat
end SymPlGH.Paper.Section14Composite
