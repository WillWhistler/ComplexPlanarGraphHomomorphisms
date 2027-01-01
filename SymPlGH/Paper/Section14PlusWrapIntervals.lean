module

public import SymPlGH.Paper.Section14PlusWrapOffset

/-! Cumulative offsets and endpoints for an ordered list of cup blocks. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Paper.Decorations

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

variable {o k i t : ℕ} {b : Bool} {a : Occ}


/-- The entries occupy successive intervals from `start` to `stop` in an original port.
Zero-length blocks keep their positions in the list. -/
def CupIntervals (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) (o k : ℕ) :
    List ((ℕ × Bool) × Occ) → ℕ → ℕ → Prop
  | [], start, stop => start = stop
  | (q, a) :: l, start, stop =>
      Record.occOf Cat K r a = ⟨o, k, start, q.2⟩ ∧
      CupIntervals Cat K r o k l (start + (oflat Cat r.program q.1 q.2).length) stop

variable {l l' : List ((ℕ × Bool) × Occ)} {u v : ℕ}

theorem CupIntervals.append (h : CupIntervals Cat K r o k l t u)
    (h' : CupIntervals Cat K r o k l' u v) : CupIntervals Cat K r o k (l ++ l') t v := by
  induction l generalizing t with
  | nil =>
    simp only [CupIntervals] at h
    exact h.symm ▸ h'
  | cons z l ih =>
    rcases z with ⟨q, a⟩
    rw [CupIntervals] at h
    rw [List.cons_append, CupIntervals]
    exact ⟨h.1, ih h.2⟩

theorem CupIntervals.get {q : ℕ × Bool} {j : ℕ} (h : CupIntervals Cat K r o k l t u)
    (hz : l[j]? = some (q, a)) :
    Record.occOf Cat K r a =
      ⟨o, k, t + (((l.map Prod.fst).take j).map (fun z => (oflat Cat r.program z.1 z.2).length)).sum, q.2⟩ := by
  induction l generalizing t j with
  | nil => simp at hz
  | cons z l ih =>
    rcases z with ⟨p, x⟩
    rw [CupIntervals] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      simpa using h.1
    | succ j =>
      rw [List.getElem?_cons_succ] at hz
      simpa only [List.map_cons, List.take_succ_cons, List.sum_cons, Nat.add_assoc] using ih h.2 hz

/-- A single unsplit occurrence fills its whole interval. -/
theorem single_cupInterval (hi : i < r.program.length) (h : Record.occOf Cat K r a = ⟨o, k, t, b⟩) :
    CupIntervals Cat K r o k [((i,b),a)] t (t + Record.flen Cat K r (Cat.flatAddr r.program i)) := by
  rw [CupIntervals, CupIntervals]
  refine ⟨h, ?_⟩
  simp only [wrap_oflat_word (K := K) hi b, length_portWordAt]

/-- The exact interval partition for any fuel, cut list and chosen initial offset. -/
theorem refsAt_intervals (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hb : Backward r.program) (f i : ℕ) (b : Bool) (a : Occ) (cuts : List ℕ)
    (hi : i < r.program.length) (h : Record.occOf Cat K r a = ⟨o, k, t, b⟩) :
    CupIntervals Cat K r o k (refsAt Cat r.program f i b a cuts) t
      (t + Record.flen Cat K r (Cat.flatAddr r.program i)) := by
  induction f generalizing i b t a cuts with
  | zero => exact single_cupInterval hi h
  | succ f ih =>
    rw [refsAt]
    split
    · cases hn : r.program.getD i .empty with
      | empty | letter => exact single_cupInterval hi h
      | dual j =>
        obtain ⟨hlen, he⟩ := occOf_dualAddress wl hf ha hb h hi hn
        rw [hlen]
        exact ih _ _ _ _ ((word_dual_of_split hb hi hn).2.trans hi) he
      | cat l u =>
        obtain ⟨-, hl, hu⟩ := word_cat_of_split hb hi hn
        obtain ⟨hlen,h1,h2⟩ := occOf_catAddress wl hf ha hb h hi hn
        rw [hlen]
        cases b
        · rw [← Nat.add_assoc]
          exact (ih _ _ _ _ (hl.trans hi) h1).append (ih _ _ _ _ (hu.trans hi) h2)
        · rw [Nat.add_comm (Record.flen Cat K r (Cat.flatAddr r.program l)), ← Nat.add_assoc]
          exact (ih _ _ _ _ (hu.trans hi) h2).append (ih _ _ _ _ (hl.trans hi) h1)
    · exact single_cupInterval hi h

/-- In the presence of repeated or empty blocks, the index still recovers the exact offset
in the original bend. Only backwards references are needed. -/
theorem wrapRefs_offset (wl : ℕ → Word) (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hb : Backward r.program) (hi : i < r.program.length)
    {j : ℕ} {q : ℕ × Bool} {cuts : List ℕ}
    (hz : (wrapRefs Cat r o i b cuts)[j]? = some (q, a)) :
    Record.occOf Cat K r a =
      ⟨o, 0, (((refsCut Cat r.program (i+1) i b cuts).take j).map
        (fun z => (oflat Cat r.program z.1 z.2).length)).sum, q.2⟩ := by
  have h : Record.occOf Cat K r ([], encB ⟨o, 0, 0, b⟩) = ⟨o, 0, 0, b⟩ := decB_encB _
  have hs := (refsAt_intervals wl hf ha hb (i+1) i b _ cuts hi h).get hz
  rw [refsAt_map, Nat.zero_add] at hs
  exact hs

end SymPlGH.Paper.Section14Composite
