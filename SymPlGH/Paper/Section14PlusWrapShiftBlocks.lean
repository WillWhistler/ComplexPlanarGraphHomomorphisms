module

public import SymPlGH.Paper.Section14PlusWrapShift

/-!
# Translating the block keys of a compressed cup

Cutting a reference adds slots to the path. Translation at the original
leaf acts only on the terminal code. Thus both operations commute, and
lookup commutes with translation at every index used in the geometry.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (r : Record)

/-- Shift the leaf component of the terminal code of an occurrence. -/
def shiftWrapOcc (u : ℕ) (a : Occ) : Occ := (shiftWrapKey u (0, a)).2

private theorem catAddress_shift (u X c : ℕ) (a : Occ) :
    catAddress X c (shiftWrapOcc u a) = shiftWrapOcc u (catAddress X c a) := rfl

private theorem dualAddress_shift (u X : ℕ) (a : Occ) :
    dualAddress X (shiftWrapOcc u a) = shiftWrapOcc u (dualAddress X a) := rfl

/-- Translation commutes with subdivision at any initial slot path. -/
theorem refsAt_shift (ws : WordProgram) (u f i : ℕ) (b : Bool) (a : Occ) (cuts : List ℕ) :
    refsAt Cat ws f i b (shiftWrapOcc u a) cuts =
      (refsAt Cat ws f i b a cuts).map fun z => (z.1, shiftWrapOcc u z.2) := by
  induction f generalizing i b a cuts with
  | zero => rfl
  | succ f ih =>
    rw [refsAt, refsAt]
    split
    · cases ws.getD i .empty <;> cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, catAddress_shift, dualAddress_shift, ih, List.map_append,
          List.map_cons, List.map_nil]
    · rfl

/-- The blocks keep their order, their reference and the entire slot path. -/
theorem wrapRefs_add (u o i : ℕ) (b : Bool) (cuts : List ℕ) :
    wrapRefs Cat r (u + o) i b cuts =
      (wrapRefs Cat r o i b cuts).map fun z => (z.1, shiftWrapOcc u z.2) := by
  have h : (([], encB ⟨u + o, 0, 0, b⟩) : Occ) = shiftWrapOcc u ([], encB ⟨o, 0, 0, b⟩) := by
    simp [shiftWrapOcc, shiftWrapKey, encB]
  rw [wrapRefs, wrapRefs, h, refsAt_shift]

/-- The length hypothesis ensures that the default key is never read. -/
theorem wrapBlockKey_add (u o i : ℕ) (b : Bool) (cuts : List ℕ) (j : ℕ)
    (hj : j < (refsCut Cat r.program (i+1) i b cuts).length) :
    wrapBlockKey Cat r (u + o) i b cuts j = shiftWrapKey u (wrapBlockKey Cat r o i b cuts j) := by
  have hlen : j < (wrapRefs Cat r o i b cuts).length := by
    rw [← refsAt_map Cat r.program (i+1) i b ([], encB ⟨o, 0, 0, b⟩) cuts, List.length_map] at hj
    exact hj
  unfold wrapBlockKey
  rw [wrapRefs_add]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen,
    Option.map_some, Option.getD_some]
  rfl

/-- Translation of every wrap of a crossing in traversal order. -/
theorem crossWrapsE_add (u o i : ℕ) (b : Bool) (cuts : List ℕ) :
    crossWrapsE Cat r (u + o) i b cuts = shiftWrapEntries u (crossWrapsE Cat r o i b cuts) := by
  simp only [crossWrapsE, shiftWrapEntries, List.map_map]
  apply List.map_congr_left
  intro j hj
  rw [wrapBlockKey_add Cat r u o i b cuts j (List.mem_range.mp hj)]
  rfl

/-- The keys for a placed cup, with exactly the index bound of insCupsE. -/
theorem wrapBlockKey_add_cupBlocks (u o i : ℕ) (G : List ℕ) (j : ℕ)
    (hj : j < (cupBlocks Cat r.program i G).length) :
    let m := (Cat.flatW (r.program.word i)).length
    let cuts := wrapCuts m 0 (G ++ G.map (m + ·))
    wrapBlockKey Cat r (u + o) i false cuts j =
      shiftWrapKey u (wrapBlockKey Cat r o i false cuts j) := by
  rw [cupBlocks, List.length_map] at hj
  exact wrapBlockKey_add Cat r u o i false _ j hj


end SymPlGH.Paper.Section14Composite
