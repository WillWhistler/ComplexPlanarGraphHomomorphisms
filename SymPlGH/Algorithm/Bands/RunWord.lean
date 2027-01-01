module

public import SymPlGH.Algorithm.Bands.RunBound

/-!
# The identifier word from the run steps

Section 14, the reconstruction of a complete turn repeated `k` times by
`H_{2m}(X) = H_m(X) T^m(H_m(X))` for `H_m(X) = X (TX) ⋯ (T^{m−1}X)`; for the identifiers `T` is the identity, so the
block `X` read from the slices of the surviving word is repeated by doubling (`WProg.rep`), with `O(log k)` new nodes. A
record of the marked reduction extends the word program by the word it appends (`idRecM_spec`), so the word program of
the records of the reduction by run steps has the identifier word as its expansion and the number of unmarked orbits as
its counter (`idWordR_ids`, `unmarkedCountR_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

namespace WProg

/-- **The word program of a slice** `(s, l, ρ)` of the word at `root`. -/
def sliceNode (wp : WProg) (root : ℕ) (sl : ℕ × ℕ × Bool) : WProg × ℕ :=
  if sl.2.2 then push (slice wp root sl.1 sl.2.1).1 (.rev (slice wp root sl.1 sl.2.1).2)
  else slice wp root sl.1 sl.2.1

/-- The slice node extends the word program and records the slice. -/
theorem sliceNode_spec (wp : WProg) (root : ℕ) (sl : ℕ × ℕ × Bool) :
    (∃ e, (sliceNode wp root sl).1 = wp ++ e) ∧
      ids (sliceNode wp root sl).1 (sliceNode wp root sl).2 = sliceOf (ids wp root) sl := by
  obtain ⟨he, hw⟩ := slice_spec wp root sl.1 sl.2.1
  unfold sliceNode sliceOf ids
  cases sl.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨he, hw id (fun _ => id)⟩
  · simp only [↓reduceIte]
    refine ⟨ext_push he _, ?_⟩
    rw [word_push_last]
    simp only [WNode.read]
    rw [hw]

/-- **The word program of the concatenation of slices** of the word at `root`, after the word at `acc`. -/
def slicesNode : WProg → ℕ → ℕ → List (ℕ × ℕ × Bool) → WProg × ℕ
  | wp, _, acc, [] => (wp, acc)
  | wp, root, acc, sl :: rest =>
      slicesNode (push (sliceNode wp root sl).1 (.cat acc (sliceNode wp root sl).2)).1 root
        (push (sliceNode wp root sl).1 (.cat acc (sliceNode wp root sl).2)).2 rest

/-- The slices node extends the word program and records all slices. -/
theorem slicesNode_spec : ∀ (sls : List (ℕ × ℕ × Bool)) (wp : WProg) (root acc : ℕ), root < wp.length →
    acc < wp.length →
    (∃ e, (slicesNode wp root acc sls).1 = wp ++ e) ∧
      (slicesNode wp root acc sls).2 < (slicesNode wp root acc sls).1.length ∧
      ids (slicesNode wp root acc sls).1 (slicesNode wp root acc sls).2 =
        ids wp acc ++ sls.flatMap (sliceOf (ids wp root))
  | [], wp, root, acc, _, hacc => ⟨⟨[], by simp [slicesNode]⟩, hacc, by simp [slicesNode]⟩
  | sl :: rest, wp, root, acc, hroot, hacc => by
      obtain ⟨he, hw⟩ := sliceNode_spec wp root sl
      have he' := ext_push he (.cat acc (sliceNode wp root sl).2)
      have hroot' := lt_length_of_ext he' hroot
      obtain ⟨h1, h2, h3⟩ := slicesNode_spec rest (push (sliceNode wp root sl).1 (.cat acc (sliceNode wp root sl).2)).1
        root (push (sliceNode wp root sl).1 (.cat acc (sliceNode wp root sl).2)).2 hroot' (push_lt _ _)
      refine ⟨?_, h2, ?_⟩
      · obtain ⟨e1, he1⟩ := he'
        obtain ⟨e2, he2⟩ := h1
        exact ⟨e1 ++ e2, by rw [slicesNode, he2, he1, List.append_assoc]⟩
      · rw [slicesNode, h3]
        unfold ids at hw ⊢
        rw [word_push_last, word_ext _ _ he' hroot]
        simp only [WNode.read]
        rw [hw, word_ext _ _ he hacc, List.flatMap_cons, List.append_assoc]

end WProg

/-- **One record of the reconstruction of the identifier word from the run steps.** -/
def idRecM (st : IdState) : MRecord → IdState
  | .iso w ρ m => idRec (fun _ => m) st (.iso w ρ 0)
  | .move l s ρ => idRec (fun _ => false) st (.move l s ρ 0)
  | .batch k sl =>
      let e := WProg.push st.1 .nil
      let b := WProg.slicesNode e.1 st.2.1 e.2 sl
      let q := WProg.rep b.1 b.2 k
      let r := WProg.push q.1 (.cat st.2.1 q.2)
      (r.1, r.2, st.2.2)

/-- Processing one run record of the identifier computation keeps the root address in range, only
    appends nodes, and keeps the identifier invariant. -/
theorem idRecM_spec (st : IdState) (hst : st.2.1 < st.1.length) (r : MRecord) :
    (idRecM st r).2.1 < (idRecM st r).1.length ∧ (∃ e, (idRecM st r).1 = st.1 ++ e) ∧
      WProg.ids (idRecM st r).1 (idRecM st r).2.1 =
        WProg.ids st.1 st.2.1 ++ mrecPart st.2.2 (WProg.ids st.1 st.2.1) r ∧
      (idRecM st r).2.2 = mrecCount st.2.2 r := by
  cases r with
  | iso w ρ m =>
      obtain ⟨h1, h2, h3, h4⟩ := idRec_spec (fun _ => m) st hst (.iso w ρ 0)
      exact ⟨h1, h2, h3, h4⟩
  | move l s ρ =>
      obtain ⟨h1, h2, h3, h4⟩ := idRec_spec (fun _ => false) st hst (.move l s ρ 0)
      exact ⟨h1, h2, h3, h4⟩
  | batch k sl =>
      obtain ⟨wp, root, c⟩ := st
      simp only at hst
      have he0 : ∃ e, (WProg.push wp .nil).1 = wp ++ e := ⟨[.nil], rfl⟩
      have hroot0 := WProg.lt_length_of_ext he0 hst
      obtain ⟨hb1, hb2, hb3⟩ := WProg.slicesNode_spec sl (WProg.push wp .nil).1 root (WProg.push wp .nil).2 hroot0
        (WProg.push_lt _ _)
      obtain ⟨hq1, hq2, hq3⟩ := WProg.rep_spec _ hb2 k
      have hbe : ∃ e, (WProg.slicesNode (WProg.push wp .nil).1 root (WProg.push wp .nil).2 sl).1 = wp ++ e := by
        obtain ⟨e1, he1⟩ := hb1
        exact ⟨[.nil] ++ e1, by rw [he1, show (WProg.push wp .nil).1 = wp ++ [.nil] from rfl, List.append_assoc]⟩
      have hqe : ∃ e, (WProg.rep (WProg.slicesNode (WProg.push wp .nil).1 root (WProg.push wp .nil).2 sl).1
          (WProg.slicesNode (WProg.push wp .nil).1 root (WProg.push wp .nil).2 sl).2 k).1 = wp ++ e := by
        obtain ⟨e1, he1⟩ := hbe
        obtain ⟨e2, he2⟩ := hq1
        exact ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc]⟩
      refine ⟨WProg.push_lt _ _, WProg.ext_push hqe _, ?_, rfl⟩
      simp only [idRecM]
      unfold WProg.ids at hb3 ⊢
      rw [WProg.word_push_last]
      simp only [WNode.read]
      rw [hq3, hb3, WProg.word_ext _ _ hqe hst, WProg.word_ext _ _ he0 hst, WProg.word_push_last]
      simp only [WNode.read, List.nil_append]
      rfl

/-- Folding the identifier reconstruction over marked records gives the identifier words and
    counter obtained by folding `mexpand` over the records from the initial ones. -/
theorem foldl_idRecM_expand : ∀ (rs : List MRecord) (st : IdState), st.2.1 < st.1.length →
    (WProg.ids (rs.foldl idRecM st).1 (rs.foldl idRecM st).2.1, (rs.foldl idRecM st).2.2) =
      rs.foldl mexpand (WProg.ids st.1 st.2.1, st.2.2)
  | [], _, _ => rfl
  | r :: rs, st, hst => by
      obtain ⟨h1, -, h3, h4⟩ := idRecM_spec st hst r
      rw [List.foldl_cons, List.foldl_cons, foldl_idRecM_expand rs _ h1, h3, h4]
      rfl

/-- The records of the reduction by run steps. -/
def runRecords (S : System Bool) : List MRecord := (rreduce (rFuel (S.size + 1) S.src.length) S).getD []

/-- The state of the reconstruction from the run steps. -/
def idStateR (S : System Bool) : IdState := (runRecords S).foldl idRecM ([.nil], 0, 0)

/-- **The identifier word from the run steps**: a word program and its root. -/
def idWordR (S : System Bool) : WProg × ℕ := ((idStateR S).1, (idStateR S).2.1)

/-- **The number of unmarked orbits from the run steps.** -/
def unmarkedCountR (S : System Bool) : ℕ := (idStateR S).2.2

/-- The identifier state of the reduction expands to the identifier words of the unmarked bands. -/
theorem idStateR_expand {S : System Bool} (hS : S.WF) :
    (WProg.ids (idWordR S).1 (idWordR S).2, unmarkedCountR S) =
      (WProg.ids (idWord S).1 (idWord S).2, unmarkedCount S) := by
  obtain ⟨rs, hrs, -, hexp⟩ := rreduce_spec hS
  have h0 : WProg.ids [WNode.nil] 0 = [] := by
    unfold WProg.ids WProg.word WProg.wordsFrom
    simp [WProg.wordsFrom, WNode.read]
  have := foldl_idRecM_expand rs ([.nil], 0, 0) (by simp)
  rw [h0] at this
  unfold idWordR unmarkedCountR idStateR runRecords
  rw [hrs, Option.getD_some, this, hexp]

/-- **The identifier word from the run steps has the expansion of the identifier word.** -/
theorem idWordR_ids {S : System Bool} (hS : S.WF) :
    WProg.ids (idWordR S).1 (idWordR S).2 = WProg.ids (idWord S).1 (idWord S).2 :=
  (Prod.mk.inj (idStateR_expand hS)).1

/-- **The number of unmarked orbits from the run steps is the number of unmarked orbits.** -/
theorem unmarkedCountR_eq {S : System Bool} (hS : S.WF) : unmarkedCountR S = unmarkedCount S :=
  (Prod.mk.inj (idStateR_expand hS)).2

end SymPlGH.Algorithm.Bands
