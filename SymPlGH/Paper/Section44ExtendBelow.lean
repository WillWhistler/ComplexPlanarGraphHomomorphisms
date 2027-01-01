module

public import SymPlGH.Paper.Section44ExtendDefs
public import SymPlGH.Paper.Section44WithinBoundsVB1

/-!
# The slots read by a certificate within (VB1) lie below its slots (Theorem 44.4)

A certificate within rule (VB1) names slots of its own only: its tables, its layout and its grading part name slots
below the number of its matrices (`VB1At`), and so do the further identities that validity asks for and the
membership witnesses of its requests. Then the completed certificate reads no slot at or after its last one
(`SlotsBelow`), and slots appended after it leave its validity and its sentence unchanged.

* `slotsBelow_fill_of`: `SlotsBelow` at the completion, from (VB1) and the slots of the required identities and of
  the requests.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.PrintedRows

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-- The members of a table within a list of slot indices are below its length. -/
theorem lt_of_tableIn {N r c : ℕ} {t : List (List ℕ)} (h : TableIn (List.range N) r c t) :
    ∀ row ∈ t, ∀ k ∈ row, k < N := fun row hr k hk => List.mem_range.1 ((h.2 row hr).2 k hk)

/-- **The completion of a certificate within (VB1) reads its own slots only**, given that its further identities
after the header are identities that validity asks for and that these and the requests of its grading part name
slots of the shape. -/
theorem slotsBelow_fill_of {c : SheetCode} {w : PrimCert} {s : Shape} {g : GPart} {lay : Cols.ColsLayout}
    {dGr : ℕ} (hlay : s.layout Cols.ColsLayout = some lay) (h : VB1At c w s g lay dGr)
    (hrest : ∃ rest, s.extra = headerPair (Encodable.encode lay) :: rest ∧ ∀ e ∈ rest, e ∈ reqIdsAll c w s g lay)
    (hE : ∀ e ∈ reqIdsAll c w s g lay, ∀ k ∈ tokSlots e.1 ++ tokSlots e.2, k < s.mats.length)
    (hM : ∀ m ∈ reqTable s.fillUniv g, ∀ op ∈ m.drop 2, op.1 = 0 → op.2.1 < s.mats.length) :
    SlotsBelow s.fillUniv (fillReq s.fillUniv g) s.mats.length where
  swaps := lt_of_tableIn h.swaps
  remPass := lt_of_tableIn h.remPass
  actL := lt_of_tableIn h.actL
  actR := lt_of_tableIn h.actR
  bmaps b hb := (h.bmaps b hb).2.2
  eblocks row hr blk hb x hx := ((h.eblocks.2 row hr).2 blk hb x hx).2
  symGens t ht := (h.symGens t ht).1
  catGens e he := (h.catGens.2 e he).1
  lay lay' hl' k hk := by
    have e : s.fillUniv.layout Cols.ColsLayout = s.layout Cols.ColsLayout := rfl
    rw [e, hlay, Option.some.injEq] at hl'
    subst hl'
    exact h.slots_lt.1 k hk
  gslots k hk := h.slots_lt.2 k hk
  extra e he k hk := by
    have hx : s.fillUniv.extra = s.extra := rfl
    rw [hx] at he
    obtain ⟨rest, hrest, hin⟩ := hrest
    rw [hrest] at he
    rcases List.mem_cons.1 he with rfl | he
    · simp [headerPair, tokSlots] at hk
    · exact hE e (hin e he) k hk
  mems m hm op hop h0 := hM m hm op hop h0

/-! ### The slots of the projection token forms -/

section Proj

/-- A member read with a default is a member or the default. -/
theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? h)

theorem tokSlots_append (a b : List MTok) : tokSlots (a ++ b) = tokSlots a ++ tokSlots b := by
  unfold tokSlots; exact List.filterMap_append

theorem tokSlots_cons_ne {t : MTok} (h : t.1 ≠ 0) (ts : List MTok) : tokSlots (t :: ts) = tokSlots ts := by
  unfold tokSlots; rw [List.filterMap_cons, if_neg h]

/-- The slots of a sum of token lists are slots of its terms. -/
theorem mem_tokSlots_sumTerms {k : ℕ} : ∀ {L : List (List MTok)}, k ∈ tokSlots (sumTerms L) →
    ∃ t ∈ L, k ∈ tokSlots t
  | [], h => by simp [sumTerms, tokSlots] at h
  | t :: L, h => by
    rw [sumTerms, tokSlots_append] at h
    rcases List.mem_append.1 h with h | h
    · exact ⟨t, List.mem_cons_self .., h⟩
    · unfold tokSlots at h
      rw [List.filterMap_flatMap] at h
      obtain ⟨t', ht', hk⟩ := List.mem_flatMap.1 h
      refine ⟨t', List.mem_cons_of_mem _ ht', ?_⟩
      rw [List.filterMap_append] at hk
      simpa [tokSlots] using hk

variable (V : LTab)

/-- The slots of the join projection are actions. -/
theorem mem_tokSlots_projJ {k c d : ℕ} (h : k ∈ tokSlots (V.projJ c d)) : ∃ i, k = V.aR c i ∨ k = V.aL d i := by
  unfold LTab.projJ at h
  obtain ⟨t, ht, hk⟩ := mem_tokSlots_sumTerms h
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  simp [tokSlots] at hk
  rcases hk with rfl | rfl
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩

/-- The slots of the states of the projection fold are actions. -/
theorem mem_tokSlots_fPfold {k : ℕ} : ∀ (l : List ℕ) {st : List MTok × ℕ × ℕ × ℕ},
    l.foldr V.fPStep none = some st → k ∈ tokSlots st.1 → ∃ c i, k = V.aR c i ∨ k = V.aL c i
  | [], _, h, _ => by simp at h
  | c :: l, st, h, hk => by
    rw [List.foldr_cons] at h
    cases hl : l.foldr V.fPStep none with
    | none =>
      rw [hl] at h
      simp only [LTab.fPStep, Option.elim, Option.some.injEq] at h
      subst h
      simp [LTab.fPNew, tokSlots] at hk
    | some st' =>
      rw [hl] at h
      simp only [LTab.fPStep, Option.elim, Option.some.injEq] at h
      subst h
      simp only [LTab.fPCons] at hk
      rw [tokSlots_append, tokSlots_append, tokSlots_append] at hk
      simp only [List.mem_append] at hk
      rcases hk with ((hk | hk) | hk) | hk
      · obtain ⟨i, hi | hi⟩ := mem_tokSlots_projJ V hk
        · exact ⟨c, i, Or.inl hi⟩
        · exact ⟨st'.2.1, i, Or.inr hi⟩
      · simp [tokSlots] at hk
      · exact mem_tokSlots_fPfold l hl hk
      · simp [tokSlots] at hk

/-- **The slots of the projection token form of a letter list are actions.** -/
theorem mem_tokSlots_fPT {k : ℕ} {l : List ℕ} (h : k ∈ tokSlots (V.fPT l)) :
    ∃ c i, k = V.aR c i ∨ k = V.aL c i := by
  unfold LTab.fPT at h
  cases hl : l.foldr V.fPStep none with
  | none => rw [hl] at h; simp [tokSlots] at h
  | some st => rw [hl] at h; exact mem_tokSlots_fPfold V l hl h

/-- **The action slots of the letter table of a certificate are below `N`** when its slots are. -/
theorem aLR_lt {s : Shape} {g : GPart} {N : ℕ} (hB : SlotsBelow s g N) (hN : 0 < N) (c i : ℕ) :
    (ltabOf s g).aR c i < N ∧ (ltabOf s g).aL c i < N := by
  have hrow : ∀ (rows : List (List ℕ)) (hr : ∀ row ∈ rows, ∀ k ∈ row, k < N) (outs : List (List ℕ))
      (ho : ∀ row ∈ outs, ∀ k ∈ row, k < N),
      ((((List.range (s.dims.length + 1)).map fun c => rows.getD c []) ++ outs).getD c []).getD i 0 < N := by
    intro rows hr outs ho
    set all := ((List.range (s.dims.length + 1)).map fun c => rows.getD c []) ++ outs with hall
    have hrows : ∀ row ∈ all, ∀ k ∈ row, k < N := by
      intro row hrow k hk
      rcases List.mem_append.1 hrow with h' | h'
      · obtain ⟨c', -, rfl⟩ := List.mem_map.1 h'
        rcases getD_mem_or rows c' [] with h'' | h''
        · exact hr _ h'' _ hk
        · rw [h''] at hk; simp at hk
      · exact ho _ h' _ hk
    rcases getD_mem_or (all.getD c []) i 0 with h | h
    · rcases getD_mem_or all c [] with h' | h'
      · exact hrows _ h' _ h
      · rw [h'] at h; simp at h
    · rw [h]; exact hN
  have hgo : ∀ o ∈ g.outer, ∀ k ∈ o.2.1 ++ o.2.2, k < N := fun o ho k hk =>
    hB.gslots k (by
      unfold gSlots
      simp only [List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨o, ho, List.mem_append.1 hk⟩)
  constructor
  · exact hrow s.actR hB.actR (g.outer.map (·.2.2)) fun row hrw k hk => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hrw
      exact hgo o ho k (List.mem_append_right _ hk)
  · exact hrow s.actL hB.actL (g.outer.map (·.2.1)) fun row hrw k hk => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hrw
      exact hgo o ho k (List.mem_append_left _ hk)

/-- **The projection token forms of a certificate name its slots only.** -/
theorem tokSlots_fPT_lt {s : Shape} {g : GPart} {N : ℕ} (hB : SlotsBelow s g N) (hN : 0 < N) (l : List ℕ) :
    ∀ k ∈ tokSlots ((ltabOf s g).fPT l), k < N := fun k hk => by
  obtain ⟨c, i, h | h⟩ := mem_tokSlots_fPT _ hk
  · rw [h]; exact (aLR_lt hB hN c i).1
  · rw [h]; exact (aLR_lt hB hN c i).2

end Proj

end SymPlGH.Paper.PrintedRows
