module

public import SymPlGH.Paper.Section14PlusWrapSlot

/-! Address propagation through the cutting of a word-program reference. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- The original block split, carrying the occurrence down the two flattened edges
at each descent. Reversing a concatenation visits the right slot first. -/
def refsAt (Cat : PlusCatalogue P) (ws : WordProgram) : ℕ → ℕ → Bool → Occ → List ℕ → List ((ℕ × Bool) × Occ)
  | 0, q, b, a, _ => [((q, b), a)]
  | f + 1, q, b, a, cuts =>
      if cuts.any (fun c => decide (0 < c ∧ c < (oflat Cat ws q b).length)) then
        match ws.getD q .empty with
        | .cat x y =>
            if b then
              refsAt Cat ws f y true (catAddress (Cat.flatAddr ws q) 1 a) (cuts.filter fun c => decide (c < (oflat Cat ws y true).length)) ++
                refsAt Cat ws f x true (catAddress (Cat.flatAddr ws q) 0 a) ((cuts.filter fun c => decide ((oflat Cat ws y true).length < c)).map
                  (· - (oflat Cat ws y true).length))
            else
              refsAt Cat ws f x false (catAddress (Cat.flatAddr ws q) 0 a) (cuts.filter fun c => decide (c < (oflat Cat ws x false).length)) ++
                refsAt Cat ws f y false (catAddress (Cat.flatAddr ws q) 1 a) ((cuts.filter fun c => decide ((oflat Cat ws x false).length < c)).map
                  (· - (oflat Cat ws x false).length))
        | .dual x => refsAt Cat ws f x (!b) (dualAddress (Cat.flatAddr ws q) a) cuts
        | _ => [((q, b), a)]
      else [((q, b), a)]

/-- Forgetting addresses is exactly the given list of blocks, including repeats and empty blocks. -/
theorem refsAt_map (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool)
    (a : Occ) (cuts : List ℕ) :
    (refsAt Cat ws f i b a cuts).map Prod.fst = refsCut Cat ws f i b cuts := by
  induction f generalizing i b a cuts with
  | zero => rfl
  | succ f ih =>
    rw [refsAt, refsCut]
    split
    · cases ws.getD i .empty <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
        List.map_append, ih, List.map_cons, List.map_nil]
    · rfl

/-- The key still ends at the same own occurrence. It uses at most two extra slots per level. -/
theorem refsAt_bound (Cat : PlusCatalogue P) (ws : WordProgram) (f i : ℕ) (b : Bool)
    (a : Occ) (cuts : List ℕ) {z : (ℕ × Bool) × Occ} (hz : z ∈ refsAt Cat ws f i b a cuts) :
    z.2.2 = a.2 ∧ z.2.1.length ≤ a.1.length + 2*f := by
  induction f generalizing i b a cuts with
  | zero =>
    simp only [refsAt, List.mem_singleton] at hz
    subst z
    exact ⟨rfl, le_rfl⟩
  | succ f ih =>
    have base (he : z = ((i,b),a)) : z.2.2 = a.2 ∧ z.2.1.length ≤ a.1.length + 2*(f+1) := by
      subst z
      exact ⟨rfl, Nat.le_add_right _ _⟩
    have step {j : ℕ} {b' : Bool} {a' : Occ} {s : List ℕ}
        (hh : z ∈ refsAt Cat ws f j b' a' s) (hl : a'.1.length = a.1.length + 2) (he : a'.2 = a.2) :
        z.2.2 = a.2 ∧ z.2.1.length ≤ a.1.length + 2*(f+1) := by
      obtain ⟨h1,h2⟩ := ih _ _ _ _ hh
      exact ⟨h1.trans he, by omega⟩
    rw [refsAt] at hz
    split at hz
    · cases hn : ws.getD i .empty with
      | empty | letter => rw [hn] at hz; exact base (List.mem_singleton.mp hz)
      | dual => rw [hn] at hz; exact step hz rfl rfl
      | cat =>
        rw [hn] at hz
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hz <;>
          rcases hz with h | h <;> exact step h rfl rfl
    · exact base (List.mem_singleton.mp hz)

/-- Every cut block, indexed by its position, retains the correct ribbon and orientation. -/
theorem refsAt_address (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hw : (Record.ribbonDiagram Cat K r).PathsWF) (hb : Backward r.program)
    {o k : ℕ} (f i : ℕ) (b : Bool) (a : Occ) (cuts : List ℕ) (hi : i < r.program.length)
    (h : BandAddress Cat K r o k (Cat.flatAddr r.program i) b a)
    {z : (ℕ × Bool) × Occ} (hz : z ∈ refsAt Cat r.program f i b a cuts) :
    z.1.1 < r.program.length ∧
    BandAddress Cat K r o k (Cat.flatAddr r.program z.1.1) z.1.2 z.2 := by
  induction f generalizing i b a cuts with
  | zero =>
    simp only [refsAt, List.mem_singleton] at hz
    subst z
    exact ⟨hi,h⟩
  | succ f ih =>
    have base (he : z = ((i,b),a)) :
        z.1.1 < r.program.length ∧ BandAddress Cat K r o k (Cat.flatAddr r.program z.1.1) z.1.2 z.2 := by
      subst z
      exact ⟨hi, h⟩
    rw [refsAt] at hz
    split at hz
    · cases hn : r.program.getD i .empty with
      | empty | letter => rw [hn] at hz; exact base (List.mem_singleton.mp hz)
      | dual j =>
        rw [hn] at hz
        exact ih _ _ _ _ ((word_dual_of_split hb hi hn).2.trans hi) (h.dual wl hf ha hw hb hi hn) hz
      | cat l u =>
        obtain ⟨-, hl, hu⟩ := word_cat_of_split hb hi hn
        obtain ⟨h1,h2⟩ := h.cat wl hf ha hw hb hi hn
        rw [hn] at hz
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append] at hz
        · exact hz.elim (fun hx => ih _ _ _ _ (hl.trans hi) h1 hx) (fun hx => ih _ _ _ _ (hu.trans hi) h2 hx)
        · exact hz.elim (fun hx => ih _ _ _ _ (hu.trans hi) h2 hx) (fun hx => ih _ _ _ _ (hl.trans hi) h1 hx)
    · exact base (List.mem_singleton.mp hz)

end SymPlGH.Paper.Section14Composite
