module

public import SymPlGH.Paper.Section14PlusWrapReferences
public import SymPlGH.Paper.Section14PlusWrapCup

/-! The occurrence addresses of all the parts of a compressed cup, in order. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- One occurrence per block. The last component is the code of the original bend, even
when the component at a child has a different orientation. -/
def wrapRefs (Cat : PlusCatalogue P) (r : Record) (o i : ℕ) (b : Bool) (cuts : List ℕ) :=
  refsAt Cat r.program (i + 1) i b ([], encB ⟨o, 0, 0, b⟩) cuts

/-- The actual word at a reference, before passing to its letters. -/
theorem wrap_oflat_word {i : ℕ} (hi : i < r.program.length) (b : Bool) :
    oflat Cat r.program i b = portWordAt (Record.tws Cat K r) (Cat.flatAddr r.program i, b) := by
  have e := (p36_wrapNode_bounds Cat K r hi b).2.1
  change (Record.tws Cat K r).word (Cat.flatAddr r.program i) = _ at e
  simp only [oflat, portWordAt, e]

/-- Validity, decoding and a size bound at a cut of an actual compressed cup. -/
theorem wrapRefs_get (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program) (hb : Backward r.program)
    (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program)
    {i o : ℕ} {b : Bool} (hi : i < r.program.length)
    (hcup : (o, CExpr.cup (Cat.flatAddr r.program i, b)) ∈ leavesFrom (Record.plusD Cat K r) 0)
    (cuts : List ℕ) {j : ℕ} {q : ℕ × Bool}
    (hq : (refsCut Cat r.program (i + 1) i b cuts)[j]? = some q)
    (hne : oflat Cat r.program q.1 q.2 ≠ []) :
    let Y := Cat.flatAddr r.program q.1
    let D := Record.ribbonDiagram Cat K r
    ∃ a : Occ, (wrapRefs Cat r o i b cuts)[j]? = some (q, a) ∧
      Y < D.nNodes ∧ a ∈ D.path Y ∧
      a.2 = encB ⟨o, 0, 0, b⟩ ∧ a.1.length ≤ 2 * (i + 1) ∧
      (Record.occOf Cat K r a).leaf = o ∧ (Record.occOf Cat K r a).port = 0 ∧
      (Record.occOf Cat K r a).rev = q.2 ∧
      oflat Cat r.program q.1 q.2 = portWordAt (Record.tws Cat K r) (Y, q.2) := by
  let y : Occ := ([], encB ⟨o, 0, 0, b⟩)
  have hs : BandAddress Cat K r o 0 (Cat.flatAddr r.program i) b y := by
    intro hpos
    obtain ⟨-, hm, hd⟩ := bend_own_mem_path_closed htr hcov hc hinv hflat
      (q := (Cat.flatAddr r.program i, b)) (Or.inl rfl) hcup (Cat.flatAddr_lt r.program i hi) hpos
    refine ⟨hm, ?_⟩
    dsimp only [y]
    rw [hd]
    exact ⟨rfl, rfl, rfl⟩
  rw [← refsAt_map Cat r.program (i + 1) i b y cuts, List.getElem?_map] at hq
  obtain ⟨⟨q', a⟩, hz, hq⟩ := Option.map_eq_some_iff.mp hq
  change q' = q at hq
  subst q'
  have hm := List.mem_of_getElem? hz
  have hl := refsAt_bound Cat r.program _ _ _ _ _ hm
  obtain ⟨hqi, hA⟩ := refsAt_address wl hf ha (closed_pathsWF htr hcov hc hinv hflat)
    hb _ i b y cuts hi hs hm
  have he := wrap_oflat_word (Cat := Cat) (K := K) hqi q.2
  have hpos : 0 < Record.flen Cat K r (Cat.flatAddr r.program q.1) := by
    have hlen := List.length_pos_of_ne_nil hne
    rw [he, length_portWordAt] at hlen
    exact hlen
  obtain ⟨hp, ho, hk, hrev⟩ := hA hpos
  exact ⟨a, hz, by rw [nNodes_rd]; exact Cat.flatAddr_lt _ _ hqi, hp, hl.1,
    by simpa [y] using hl.2, ho, hk, hrev, he⟩

end SymPlGH.Paper.Section14Composite
