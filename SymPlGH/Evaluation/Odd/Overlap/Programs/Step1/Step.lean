module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.BlockUpdate

/-!
# One update of the corner word

See Section 15.

The state is the word of corners chosen at the positions (`cw`). One update for a block reads the
corners at its positions (`readC`), looks up the corners of the supports of the marginals of the
compressed block (`tableFn`, a fixed finite table), and writes them back at the positions of the block
(`writeBack`, `stepFn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Factor Compress ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

section Lists

variable {α : Type}

/-- The values at the positions `ps` of a list, with a default. -/
def readC (c0 : α) (cw : List α) (ps : List ℕ) : List α := ps.map fun p => cw[p]?.getD c0

/-- The list `cw` with the values `new` written at the positions `ps`. -/
def writeBack (ps : List ℕ) (new cw : List α) : List α :=
  cw.mapIdx fun p c => (new[ps.idxOf p]?).getD c

/-- Writing back preserves the length. -/
theorem length_writeBack (ps : List ℕ) (new cw : List α) : (writeBack ps new cw).length = cw.length := by
  simp [writeBack]

/-- Writing back new entries at positions replaces those entries and keeps the others. -/
theorem getElem_writeBack (ps : List ℕ) (new cw : List α) (p : ℕ) (h : p < (writeBack ps new cw).length) :
    (writeBack ps new cw)[p] = (new[ps.idxOf p]?).getD (cw[p]'(by simpa [length_writeBack] using h)) := by
  simp [writeBack]

/-- Writing back leaves positions outside `ps` unchanged. -/
theorem getElem_writeBack_of_not_mem (ps : List ℕ) (new cw : List α) (hlen : new.length = ps.length)
    (p : ℕ) (h : p < (writeBack ps new cw).length) (hp : p ∉ ps) :
    (writeBack ps new cw)[p] = cw[p]'(by simpa [length_writeBack] using h) := by
  rw [getElem_writeBack, List.idxOf_eq_length hp, List.getElem?_eq_none (by omega)]
  rfl

/-- Writing back sets position `ps[j]` to `new[j]`. -/
theorem getElem_writeBack_of_mem (ps : List ℕ) (new cw : List α) (hlen : new.length = ps.length)
    (nd : ps.Nodup) (j : ℕ) (hj : j < ps.length) (h : ps[j] < (writeBack ps new cw).length) :
    (writeBack ps new cw)[ps[j]] = new[j]'(by omega) := by
  rw [getElem_writeBack, nd.idxOf_getElem j hj, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The entry at `j` of the corners read at the positions `ps` is the corner of `cw` at position
    `ps[j]`, or `c0` if there is none. -/
theorem getElem_readC (c0 : α) (cw : List α) (ps : List ℕ) (j : ℕ) (hj : j < (readC c0 cw ps).length) :
    (readC c0 cw ps)[j] = cw[ps[j]'(by simpa [readC] using hj)]?.getD c0 := by
  simp [readC]

/-- Reading the corner word at `ps` has the length of `ps`. -/
theorem length_readC (c0 : α) (cw : List α) (ps : List ℕ) : (readC c0 cw ps).length = ps.length := by
  simp [readC]

end Lists

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Step

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types)

/-- The key of a block with a list of corners. -/
def keyFn (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types))
    (h : ζs.length = (spinors.sites k).length) : Fin (chis C spinors).size :=
  Compress.cEnum (S' := (Kc C).S') (spinors.map (Kc C).ι) ⟨k, fun j => ζs[j.val]'(by rw [h]; exact j.2)⟩

/-- **The table of supports**: the corners of the supports of the marginals of a compressed block. -/
def tableFn (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types)) : List (Fin (Kc C).S'.types) :=
  if h : ζs.length = (spinors.sites k).length then newList C spinors hsp (keyFn C spinors k ζs h) else ζs

/-- **One update** of the corner word for a block. -/
def stepFn (cw : List (Fin (Kc C).S'.types)) (β : Block spinors.size) : List (Fin (Kc C).S'.types) :=
  writeBack β.2 (tableFn C spinors hsp β.1 (readC c0 cw β.2)) cw

/-- The key of the key function is the block with the given corner sites. -/
theorem keyOf_keyFn (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types))
    (h : ζs.length = (spinors.sites k).length) :
    keyOf C spinors (keyFn C spinors k ζs h) = ⟨k, fun j => ζs[j.val]'(by rw [h]; exact j.2)⟩ :=
  Equiv.symm_apply_apply _ _

/-- The sites of the key function are the given corner sites. -/
theorem sites_keyFn (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types))
    (h : ζs.length = (spinors.sites k).length) : (chis C spinors).sites (keyFn C spinors k ζs h) = ζs := by
  rw [sites_chis, keyOf_keyFn]
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp

/-- One update preserves the length of the corner word. -/
theorem length_stepFn (cw : List (Fin (Kc C).S'.types)) (β : Block spinors.size) :
    (stepFn C spinors hsp c0 cw β).length = cw.length :=
  length_writeBack _ _ _

end Step

end Step1

end SymPlGH.Evaluation.Odd.Overlap
