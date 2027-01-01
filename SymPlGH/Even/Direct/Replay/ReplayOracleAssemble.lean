module

public import SymPlGH.Even.Direct.Replay.ReplayOracleFinal
public import SymPlGH.Even.Direct.Replay.ReplayOracleReads

/-!
# The ranks of the nodes of a state

See Lemma 14.34. The frames of the nodes of a state are numbered one node after the other (`nodesFrom`);
ranked nodes with their frames below their run counts give ranked nodes with distinct frames over the whole state
(`nInv_nodesFrom`), under the rank that reads every frame in its node (`rankFrom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The rank invariant depends only on the ranks of the frames used. -/
theorem rankInv_congr (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) {rk rk' : ℕ → ℕ}
    {row : List (ℕ × Bool)} {x : NodeW R} (h : ∀ ms ∈ x.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, rk f = rk' f)
    (hx : RankInv ent rd rk rr row x) : RankInv ent rd rk' rr row x := by
  obtain ⟨hf, hnd⟩ := hx
  refine ⟨?_, hnd⟩
  have key : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      (∀ ms ∈ mss, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, rk f = rk' f) →
      List.Forall₂ (PortRank ent rd rk rr) row mss → List.Forall₂ (PortRank ent rd rk' rr) row mss := by
    intro row mss hm h2
    induction h2 with
    | nil => exact .nil
    | cons hq _ ih =>
        refine .cons (fun i hi => ?_) (ih fun ms hms => hm ms (List.mem_cons_of_mem _ hms))
        have hfr := hm _ List.mem_cons_self _ (List.getElem_mem hi)
        refine ⟨fun he => ?_, fun he f hf => ?_⟩
        · rcases (hq i hi).1 he with ⟨P, j, hfm, hP, hj⟩ | hfree
          · refine Or.inl ⟨P, j, hfm, hP, ?_⟩
            rw [← hfr j (by rw [(frameOf_spec _ P j hfm).2]; simp), hj]
          · exact Or.inr hfree
        · rw [← hfr f hf]
          exact (hq i hi).2 he f hf
  exact key row x.2.1 h hf

/-- A term free of frames has none at its end. -/
theorem frameOf_eq_none_of_frames {m : AccTerm} (h : AccTerm.frames m = []) : frameOf m = none := by
  rcases hm : frameOf m with _ | ⟨P, j⟩
  · rfl
  · rw [(frameOf_spec _ P j hm).2] at h
    simp at h

/-- **The rank of the frames of a list of nodes** numbered from `base`: a frame reads the rank of its node. -/
def rankFrom (cnt : MacroVertex → ℕ) (rankL : MacroVertex → ℕ → ℕ) : ℕ → List MacroVertex → ℕ → ℕ
  | _, [], _ => 0
  | base, v :: vs, g =>
      if base ≤ g ∧ g < base + cnt v then rankL v (g - base) else rankFrom cnt rankL (base + cnt v) vs g

/-- Every row frame is a frame of some member. -/
theorem mem_rowFrames_frames (ent : ℕ × Bool → List Bool) : ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)}
    {j : ℕ}, j ∈ rowFrames ent row mss → ∃ ms ∈ mss, ∃ m ∈ ms, j ∈ AccTerm.frames m
  | [], _, _, h => by simp [rowFrames] at h
  | _ :: _, [], _, h => by simp [rowFrames] at h
  | q :: row, ms :: mss, j, h => by
      rw [rowFrames_cons] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, hgi⟩ := List.mem_filterMap.mp h
        have hi' : i < ms.length := List.mem_range.mp hi
        split_ifs at hgi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
          Option.map_eq_some_iff] at hgi
        obtain ⟨⟨P, j'⟩, hfm, rfl⟩ := hgi
        exact ⟨ms, List.mem_cons_self, ms[i], List.getElem_mem hi', by rw [(frameOf_spec _ P _ hfm).2]; simp⟩
      · obtain ⟨ms', hms', m, hm, hj⟩ := mem_rowFrames_frames ent h
        exact ⟨ms', List.mem_cons_of_mem _ hms', m, hm, hj⟩

section NodeRank

variable (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (segs : ℕ → List (ℕ × Bool))

/-- The index of the run `i` of the port `k` among the runs of a row. -/
def runIndex (row : List (ℕ × Bool)) (k i : ℕ) : ℕ := ((row.take k).map fun q => (segs q.1).length).sum + i

/-- The number of runs of a row. -/
def runTotal (row : List (ℕ × Bool)) : ℕ := (row.map fun q => (segs q.1).length).sum

/-- The ranks of the runs of a row, in order. -/
def runRanks (row : List (ℕ × Bool)) : List ℕ := (row.map fun q => (List.range (segs q.1).length).map (rr q)).flatten

/-- **The ranks of a node with its read runs** (`rd`, Lemma 14.34): an entering run is its own frame, or, at a
read run, free of frames (its strand starts at its read); every frame of a leaving run is an entering run of the node
of smaller rank. -/
def NodeRankAbsR (rd : ℕ × Bool → List Bool) (row : List (ℕ × Bool)) (mss : List (List AccTerm)) : Prop :=
  ∀ k q, row[k]? = some q → ∀ i < (segs q.1).length,
    ((ent q).getD i false = true → (rd q).getD i false = false →
      (mss.getD k []).getD i .one = .frame (runIndex segs row k i)) ∧
    ((ent q).getD i false = true → (rd q).getD i false = true →
      AccTerm.frames ((mss.getD k []).getD i .one) = []) ∧
    ((ent q).getD i false = false → ∀ j ∈ AccTerm.frames ((mss.getD k []).getD i .one), ∃ k' q' i',
      row[k']? = some q' ∧ i' < (segs q'.1).length ∧ j = runIndex segs row k' i' ∧ (ent q').getD i' false = true ∧
        rr q' i' < rr q i)

/-- The run index at the first port is the segment index. -/
theorem runIndex_cons_zero (q : ℕ × Bool) (row : List (ℕ × Bool)) (i : ℕ) : runIndex segs (q :: row) 0 i = i := by
  simp [runIndex]

/-- The run index at a later port adds the segments of the first port. -/
theorem runIndex_cons_succ (q : ℕ × Bool) (row : List (ℕ × Bool)) (k i : ℕ) :
    runIndex segs (q :: row) (k + 1) i = (segs q.1).length + runIndex segs row k i := by
  simp [runIndex, List.take_succ_cons, List.map_cons, List.sum_cons]; omega

/-- The run rank at the run index of a port and segment is its rank. -/
theorem runRanks_getD : ∀ (row : List (ℕ × Bool)) (k : ℕ) (q : ℕ × Bool) (i : ℕ), row[k]? = some q →
    i < (segs q.1).length → (runRanks rr segs row).getD (runIndex segs row k i) 0 = rr q i
  | [], _, _, _, h, _ => by simp at h
  | q0 :: row, 0, q, i, h, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [runIndex_cons_zero]
      simp only [runRanks, List.map_cons, List.flatten_cons]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hi)]
      simp [hi]
  | q0 :: row, k + 1, q, i, h, hi => by
      simp only [List.getElem?_cons_succ] at h
      rw [runIndex_cons_succ]
      simp only [runRanks, List.map_cons, List.flatten_cons]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact runRanks_getD row k q i h hi

/-- The run index of a port and segment is below the run total. -/
theorem runIndex_lt : ∀ (row : List (ℕ × Bool)) (k : ℕ) (q : ℕ × Bool) (i : ℕ), row[k]? = some q →
    i < (segs q.1).length → runIndex segs row k i < runTotal segs row
  | [], _, _, _, h, _ => by simp at h
  | q0 :: row, 0, q, i, h, hi => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [runIndex_cons_zero]; simp [runTotal]; omega
  | q0 :: row, k + 1, q, i, h, hi => by
      simp only [List.getElem?_cons_succ] at h
      rw [runIndex_cons_succ]
      have := runIndex_lt row k q i h hi
      simp only [runTotal, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The row frames are numbered from the offset. -/
theorem rowFrames_numbered : ∀ (off : ℕ) (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    (∀ k q i, row[k]? = some q → i < (segs q.1).length → (ent q).getD i false = true →
      (mss.getD k []).getD i .one = .frame (off + runIndex segs row k i) ∨
        frameOf ((mss.getD k []).getD i .one) = none) →
    (rowFrames ent row mss).Nodup ∧ ∀ j ∈ rowFrames ent row mss, off ≤ j ∧ j < off + runTotal segs row
  | _, [], _, h, _ => by cases h; exact ⟨List.nodup_nil, fun _ h => absurd h (by simp [rowFrames])⟩
  | off, q :: row, ms :: mss, .cons hl t, hf => by
      obtain ⟨ih1, ih2⟩ := rowFrames_numbered (off + (segs q.1).length) row mss t fun k q' i hk hi he => by
        have := hf (k + 1) q' i (by simpa using hk) hi he
        rw [runIndex_cons_succ] at this
        simpa [Nat.add_assoc] using this
      have hpf : portFrames ent q ms = ((List.range ms.length).filter fun i =>
          (ent q).getD i false && (frameOf (ms.getD i .one)).isSome).map (off + ·) := by
        unfold portFrames
        rw [← List.filterMap_eq_map', List.filterMap_filter]
        refine List.filterMap_congr rfl fun i hi => ?_
        have hi' : i < ms.length := List.mem_range.mp hi
        by_cases he : (ent q).getD i false = true
        · rcases hf 0 q i rfl (by omega) he with h0 | h0
          · rw [runIndex_cons_zero] at h0
            simp only [List.getD_cons_zero] at h0
            simp only [he, ↓reduceIte, h0, frameOf, Option.map_some, Option.isSome_some, Bool.and_self]
          · simp only [List.getD_cons_zero] at h0
            simp only [he, ↓reduceIte, h0, Option.map_none, Option.isSome_none, Bool.and_false,
              Bool.false_eq_true]
        · simp only [Bool.not_eq_true] at he
          simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      rw [rowFrames_cons, hpf]
      have hpn : (((List.range ms.length).filter fun i =>
          (ent q).getD i false && (frameOf (ms.getD i .one)).isSome).map (off + ·)).Nodup :=
        ((List.nodup_range).filter _).map fun a b e => by omega
      have hpr : ∀ j ∈ ((List.range ms.length).filter fun i =>
          (ent q).getD i false && (frameOf (ms.getD i .one)).isSome).map (off + ·),
          off ≤ j ∧ j < off + (segs q.1).length := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        have := List.mem_range.mp (List.mem_filter.mp hi).1
        omega
      refine ⟨List.nodup_append.mpr ⟨hpn, ih1, fun a ha b hb e => ?_⟩, fun j hj => ?_⟩
      · subst e
        have := (hpr a ha).2; have := (ih2 a hb).1; omega
      · simp only [runTotal, List.map_cons, List.sum_cons] at ih2 ⊢
        rcases List.mem_append.mp hj with h | h
        · have := hpr j h; omega
        · have := ih2 j h; omega

/-- **A ranked node is ranked along the elimination** (Lemma 14.34), under the rank that reads its runs in order, with
its frames below its run count. -/
theorem nodeRank_rankInv {R : RecordDatum L} (rd : ℕ × Bool → List Bool) {row : List (ℕ × Bool)} {x : NodeW R}
    (lens : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row x.2.1)
    (h : NodeRankAbsR ent rr segs rd row x.2.1) :
    RankInv ent rd (fun j => (runRanks rr segs row).getD j 0) rr row x ∧
      ∀ ms ∈ x.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f < runTotal segs row := by
  have hget : ∀ (k : ℕ) (hk : k < row.length) (hk' : k < x.2.1.length) (i : ℕ) (hi : i < x.2.1[k].length),
      (x.2.1.getD k []).getD i .one = x.2.1[k][i] := by
    intro k hk hk' i hi
    simp [List.getD_eq_getElem?_getD, hk', hi]
  have hlen : ∀ (k : ℕ) (hk : k < row.length) (hk' : k < x.2.1.length), x.2.1[k].length = (segs row[k].1).length :=
    fun k hk hk' => (List.forall₂_iff_get.mp lens).2 k hk hk'
  refine ⟨⟨List.forall₂_iff_get.mpr ⟨lens.length_eq, fun k hk hk' i hi => ?_⟩, ?_⟩, ?_⟩
  · simp only [List.get_eq_getElem] at hi ⊢
    have hrow : row[k]? = some row[k] := List.getElem?_eq_getElem hk
    have hi' : i < (segs row[k].1).length := by rw [← hlen k hk hk']; exact hi
    obtain ⟨h1, h3, h2⟩ := h k row[k] hrow i hi'
    rw [hget k hk hk' i hi] at h1 h2 h3
    refine ⟨fun he => ?_, fun he f hf => ?_⟩
    · by_cases hr : (rd row[k]).getD i false = true
      · exact Or.inr ⟨h3 he hr, hr⟩
      · exact Or.inl ⟨.one, runIndex segs row k i, by rw [h1 he (by simpa using hr)]; rfl, rfl,
          runRanks_getD rr segs row k row[k] i hrow hi'⟩
    · obtain ⟨k', q', i', hk'', hi'', rfl, -, hlt⟩ := h2 he f hf
      show (runRanks rr segs row).getD (runIndex segs row k' i') 0 < rr row[k] i
      rw [runRanks_getD rr segs row k' q' i' hk'' hi'']
      exact hlt
  · refine (rowFrames_numbered ent segs 0 row x.2.1 lens fun k q i hk hi he => ?_).1
    obtain ⟨h1, h3, -⟩ := h k q hk i hi
    by_cases hr : (rd q).getD i false = true
    · exact Or.inr (frameOf_eq_none_of_frames (h3 he hr))
    · exact Or.inl (by rw [h1 he (by simpa using hr), Nat.zero_add])
  · intro ms hms m hm f hf
    obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hms
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hk : k < row.length := by rw [lens.length_eq]; exact hk'
    have hrow : row[k]? = some row[k] := List.getElem?_eq_getElem hk
    have hi' : i < (segs row[k].1).length := by rw [← hlen k hk hk']; exact hi
    obtain ⟨h1, h3, h2⟩ := h k row[k] hrow i hi'
    rw [hget k hk hk' i hi] at h1 h2 h3
    by_cases he : (ent row[k]).getD i false = true
    · by_cases hr : (rd row[k]).getD i false = true
      · rw [h3 he hr] at hf
        exact absurd hf List.not_mem_nil
      · rw [h1 he (by simpa using hr)] at hf
        simp only [AccTerm.frames, List.mem_singleton] at hf
        subst hf
        exact runIndex_lt segs row k row[k] i hrow hi'
    · obtain ⟨k', q', i', hk'', hi'', rfl, -, -⟩ := h2 (by simpa using he) f hf
      exact runIndex_lt segs row k' q' i' hk'' hi''

end NodeRank

section Assemble

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (ent rd : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ) (segs : ℕ → List (ℕ × Bool))

/-- The number of runs of a node. -/
def runCount (p : MacroState) (v : MacroVertex) : ℕ := ((nodePorts p v).map List.length).sum

/-- **The nodes of a state, each ranked with its frames below its run count, are ranked with distinct frames.** -/
theorem nInv_nodesFrom (p : MacroState) (rankL : MacroVertex → ℕ → ℕ) :
    ∀ (base : ℕ) (vs : List MacroVertex),
      (∀ v ∈ vs, Lens segs (v.2, nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) ∧
        RankInv ent rd (rankL v) rr v.2 (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v) ∧
        ∀ ms ∈ nodePorts p v, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f < runCount nodePorts p v) →
      NInv ent rd (rankFrom (runCount nodePorts p) rankL base vs) rr segs
          (nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs) ∧
        ∀ s ∈ nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base vs,
          ∀ ms ∈ s.2.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, base ≤ f
  | _, [], _ => ⟨⟨fun _ h => absurd h List.not_mem_nil, List.nodup_nil⟩, fun _ h => absurd h List.not_mem_nil⟩
  | base, v :: vs, h => by
      set c := runCount nodePorts p v with hc
      obtain ⟨⟨ihn, ihnd⟩, ihb⟩ := nInv_nodesFrom p rankL (base + c) vs fun w hw => h w (List.mem_cons_of_mem _ hw)
      obtain ⟨lv, rv, bv⟩ := h v List.mem_cons_self
      have hrk : ∀ j < c, rankFrom (runCount nodePorts p) rankL base (v :: vs) (j + base) = rankL v j := by
        intro j hj
        simp only [rankFrom, ← hc, show base ≤ j + base ∧ j + base < base + c from ⟨by omega, by omega⟩, and_self,
          ↓reduceIte, Nat.add_sub_cancel]
      obtain ⟨rv', hfr⟩ := rankInv_shiftFrame ent rd rr (rankL v) (rankFrom (runCount nodePorts p) rankL base (v :: vs))
        base c hrk rv bv
      have hnode : nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p base (v :: vs) =
          (v.2, substW (AccTerm.shiftFrame base)
            (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)) ::
            nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p (base + c) vs := rfl
      have tailEq : ∀ s ∈ nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p (base + c) vs,
          ∀ ms ∈ s.2.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m,
            rankFrom (runCount nodePorts p) rankL (base + c) vs f =
              rankFrom (runCount nodePorts p) rankL base (v :: vs) f := by
        intro s hs ms hms m hm f hf
        have := ihb s hs ms hms m hm f hf
        have hn : ¬ (base ≤ f ∧ f < base + c) := by omega
        simp only [rankFrom, ← hc, hn, ↓reduceIte]
      -- the frames of the node lie in [base, base + c)
      have nodeRange : ∀ j ∈ rowFrames ent v.2 (substW (AccTerm.shiftFrame base)
          (nodeW X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p v)).2.1,
          base ≤ j ∧ j < base + c := by
        intro j hj
        rw [hfr] at hj
        obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hj
        obtain ⟨ms, hms, m, hm, hjm⟩ := mem_rowFrames_frames ent hj'
        have := bv ms hms m hm j' hjm
        omega
      have tailRange : ∀ g ∈ allFrames ent (nodesFrom X NT T progOf addrOf raOf capOf nodePorts nodeTurns nodeCarried p
          (base + c) vs), base + c ≤ g := by
        intro g hg
        simp only [allFrames, List.mem_flatMap] at hg
        obtain ⟨s, hs, hgs⟩ := hg
        obtain ⟨ms, hms, m, hm, hgm⟩ := mem_rowFrames_frames ent hgs
        exact ihb s hs ms hms m hm g hgm
      rw [hnode]
      refine ⟨⟨fun s hs => ?_, ?_⟩, fun s hs ms hms m hm f hf => ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨forall₂_map_runs segs _ lv, rv'⟩
        · exact ⟨(ihn s hs).1, rankInv_congr ent rd rr (tailEq s hs) (ihn s hs).2⟩
      · simp only [allFrames, List.flatMap_cons]
        refine List.nodup_append.mpr ⟨rv'.2, ihnd, fun a ha b hb e => ?_⟩
        subst e
        have := (nodeRange a ha).2
        have := tailRange a hb
        omega
      · rcases List.mem_cons.mp hs with rfl | hs
        · obtain ⟨ms0, hms0, rfl⟩ := List.mem_map.mp hms
          obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
          rw [frames_shiftFrame] at hf
          obtain ⟨f0, -, rfl⟩ := List.mem_map.mp hf
          omega
        · have := ihb s hs ms hms m hm f hf
          omega

end Assemble

/-- The total of the segment lengths of matching lists is the sum of the member lengths. -/
theorem sum_lens (segs : ℕ → List (ℕ × Bool)) : ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) row mss →
    (row.map fun q => (segs q.1).length).sum = (mss.map List.length).sum
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.map_cons, List.sum_cons, h, sum_lens segs t]

section Oracle

variable {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (laws : R.Laws)
  (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carries : Fin R.signature.coupons → Bool) (isStrip : ℕ → Bool) (D : DecoReading R)
  (Rd : (ℕ → R.Perms) → CExpr R.signature → List (Fin d) → Prop)
  (Cr : CExpr R.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → R.Perms → Prop)
  (rr : MacroState → ℕ × Bool → ℕ → ℕ) (rdOf : MacroState → ℕ × Bool → List Bool)

end Oracle

end SymPlGH.Record.Direct
