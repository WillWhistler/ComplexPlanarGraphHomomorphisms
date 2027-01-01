module

public import SymPlGH.Paper.Section14PlusWrapAddress
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14CompositeTreeSplit

/-! Occurrences of blocks exposed by cuts in a compressed word. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- The occurrence of a nonempty band at a given original leaf and port. -/
def BandAddress (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
    (o k X : ℕ) (b : Bool) (a : Occ) : Prop :=
  0 < Record.flen Cat K r X →
    a ∈ (Record.ribbonDiagram Cat K r).path X ∧
    (Record.occOf Cat K r a).leaf = o ∧ (Record.occOf Cat K r a).port = k ∧ (Record.occOf Cat K r a).rev = b

variable {o k i : ℕ} {b : Bool} {a : Occ}

theorem BandAddress.slot (h : BandAddress Cat K r o k i b a)
    (hw : (Record.ribbonDiagram Cat K r).PathsWF)
    {c X d : ℕ} {e : Bool} (hi : i < Cat.n0 r.program) (hX : X < i)
    (hs : Record.slotOf Cat K r i c = some (X, d, e)) :
    BandAddress Cat K r o k X (b != e) (partOcc i c a) := by
  intro hL
  have hlen := (slotAt_len _ (slotAt_of_slotOf Cat K r hs hX)).2
  have hpos : 0 < Record.flen Cat K r i := by
    unfold Record.flen at hL ⊢
    omega
  obtain ⟨ha, ho, hk, hb⟩ := h hpos
  obtain ⟨hm, he⟩ := subBlock_mem_path hw hi hX hs hL ha
  rw [he]
  exact ⟨hm, ho, hk, by simp only [subBlock, hb]⟩

theorem BandAddress.deco (h : BandAddress Cat K r o k i b a)
    (hw : (Record.ribbonDiagram Cat K r).PathsWF)
    {X : ℕ} (hi : i < Cat.n0 r.program) (hX : X < i)
    (hn : (Cat.flat r.program).getD i .empty = .cat X i) :
    BandAddress Cat K r o k X b (partOcc i 0 a) := by
  have t : Record.slotOf Cat K r i 0 = some (X, 0, false) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r hi, hn]
    rfl
  simpa using h.slot hw hi hX t

def catAddress (i c : ℕ) (a : Occ) : Occ := partOcc (i - 2 + c) 0 (partOcc i c a)
def dualAddress (i : ℕ) (a : Occ) : Occ := partOcc (i - 1) 0 (partOcc i 0 a)

section Flat

variable (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hw : (Record.ribbonDiagram Cat K r).PathsWF) (hb : Backward r.program)

include hf ha hw hb

theorem BandAddress.cat (h : BandAddress Cat K r o k (Cat.flatAddr r.program i) b a)
    {l u : ℕ} (hi : i < r.program.length) (hn : r.program.getD i .empty = .cat l u) :
    BandAddress Cat K r o k (Cat.flatAddr r.program l) b (catAddress (Cat.flatAddr r.program i) 0 a) ∧
    BandAddress Cat K r o k (Cat.flatAddr r.program u) b (catAddress (Cat.flatAddr r.program i) 1 a) := by
  obtain ⟨s, he, ht, hc, hl, hu, hls, hus, -⟩ := flatD_cat wl r.program hb hi hn
  rw [← hf] at ht hc hl hu
  change s + 2 < Cat.n0 r.program at ht
  rw [ha, he] at h ⊢
  have hs : Record.slotOf Cat K r (s + 2) 0 = some (s, 0, false) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r ht, hc]
    rfl
  have hs' : Record.slotOf Cat K r (s + 2) 1 =
      some (s + 1, Record.flen Cat K r s, false) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r ht, hc]
    simp only [show s < s + 2 by omega, ↓reduceIte]
  constructor
  · simpa [catAddress] using
      (h.slot hw ht (by omega) hs).deco hw (by omega) hls hl
  · simpa [catAddress] using
      (h.slot hw ht (by omega) hs').deco hw (by omega) (by omega) hu

theorem BandAddress.dual (h : BandAddress Cat K r o k (Cat.flatAddr r.program i) b a)
    {j : ℕ} (hi : i < r.program.length) (hn : r.program.getD i .empty = .dual j) :
    BandAddress Cat K r o k (Cat.flatAddr r.program j) (!b) (dualAddress (Cat.flatAddr r.program i) a) := by
  obtain ⟨s, he, ht, hd, hj, hjs, -⟩ := flatD_dual wl r.program hb hi hn
  rw [← hf] at ht hd hj
  change s + 1 < Cat.n0 r.program at ht
  rw [ha, he] at h ⊢
  have hs : Record.slotOf Cat K r (s + 1) 0 = some (s, 0, true) := by
    unfold Record.slotOf
    rw [tws_getD_flat Cat K r ht, hd]
    rfl
  simpa [dualAddress] using (h.slot hw ht (by omega) hs).deco hw (by omega) hjs hj

end Flat

end SymPlGH.Paper.Section14Composite
