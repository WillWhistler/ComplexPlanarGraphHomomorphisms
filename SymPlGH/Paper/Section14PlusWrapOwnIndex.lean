module

public import SymPlGH.Paper.Section14PlusWrapIntervals
public import SymPlGH.Paper.Section14PlusC1BandRows
public import SymPlGH.Paper.Section14PlusDiscTextGeometryNodes

/-! The beginning of the occurrence of a band in the cup of the expansion. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)

/-- The first oriented letter of the occurrence of the key, in the order in which
its block occurs in the cup. This also defines a starting offset for empty blocks. -/
def bandKeyStart (k : OccKey) : ℕ × ℕ :=
  let B := Record.occOf Cat K r k.2
  (B.leaf, B.port + B.off)

theorem bandKeyStart_ownKey (q : ℕ × Bool) (o : ℕ) :
    bandKeyStart Cat K r (ownKey q o) = (o, 0) := by
  have hb : Record.occOf Cat K r (ownKey q o).2 = ⟨o,0,0,q.2⟩ := decB_encB _
  unfold bandKeyStart
  rw [hb]
  rfl

theorem bandKeyStart_wrapBlockKey (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    {p : ℕ} (hp : p < r.program.length) (o : ℕ) (b : Bool) (cuts : List ℕ) {j : ℕ}
    (hj : j < (refsCut Cat r.program (p+1) p b cuts).length) :
    bandKeyStart Cat K r (wrapBlockKey Cat r o p b cuts j) =
      (o, (((refsCut Cat r.program (p+1) p b cuts).take j).map
        (fun z => (oflat Cat r.program z.1 z.2).length)).sum) := by
  have hlen : j < (wrapRefs Cat r o p b cuts).length := by
    rw [← refsAt_map Cat r.program (p+1) p b ([], encB ⟨o,0,0,b⟩) cuts, List.length_map] at hj
    exact hj
  have hz := List.getElem?_eq_getElem hlen
  generalize (wrapRefs Cat r o p b cuts)[j] = z at hz
  obtain ⟨q,a⟩ := z
  have hoff := wrapRefs_offset (K := K) wl hf ha hb hp hz
  rw [bandKeyStart, wrapBlockKey, List.getD_eq_getElem?_getD, hz, Option.getD_some]
  simp only [hoff, Nat.zero_add]

theorem bandKeyStart_cupBlocks (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    {p : ℕ} (hp : p < r.program.length) (o : ℕ) (G : List ℕ) {j : ℕ}
    (hj : j < (cupBlocks Cat r.program p G).length) :
    let m := (Cat.flatW (r.program.word p)).length
    bandKeyStart Cat K r (wrapBlockKey Cat r o p false (wrapCuts m 0 (G ++ G.map (m + ·))) j) =
      placeKf o (cupBlocks Cat r.program p G) j := by
  simp only [cupBlocks, List.length_map] at hj
  dsimp only
  rw [bandKeyStart_wrapBlockKey Cat K r wl hf ha hb hp _ _ _ hj]
  simp only [placeKf, cupBlocks, ← List.map_take, List.map_map, Function.comp_def]

/-- Convert an oriented offset to the position within the original node. -/
theorem bandKeyStart_letter {k : OccKey} {Y : Word}
    (hw : Y = portWordAt (Record.tws Cat K r) (k.1, (Record.occOf Cat K r k.2).rev))
    {o st : ℕ} (hs : bandKeyStart Cat K r k = (o, st)) {j : ℕ} (hj : j < Y.length) :
    (o, st + j) =
      blockLetter (Record.tws Cat K r) k.1 (Record.occOf Cat K r k.2)
        (if (Record.occOf Cat K r k.2).rev then Y.length - 1 - j else j) := by
  have hlen := congrArg List.length hw
  rw [length_portWordAt] at hlen
  dsimp only at hlen
  simp only [bandKeyStart, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  rw [blockLetter]
  congr 1
  split <;> omega

end SymPlGH.Paper.Section14Composite

open SymPlGH.Paper.Section14Composite
