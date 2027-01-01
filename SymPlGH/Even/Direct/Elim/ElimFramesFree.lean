module

public import SymPlGH.Even.Direct.Replay.ReplayOracleRankLift
public import SymPlGH.Even.Direct.PositionsShort

/-!
# The frames of the elimination are its entering frames

Lemmas 14.34 and 14.37 (a strand is carried from its start). The substitutions
of a cap whose pairs are ranked with distinct entering frames take every entering frame away and bring in only frames
of the pairs (`frames_capSubst_out`). A state whose terms (members, oracle values, carried positions) carry only the
entering frames of its runs (`FramesIn`) keeps this through a rotation, a tensor product and, when ranked, a cap of its
first two ports (`framesIn_capNodeW`): the entering frames of the two capped ports are exactly those of the pairs of
the cap. So along the elimination of ranked nodes every node carries only entering frames of its runs
(`framesIn_eliminateW`), and the nodes left with empty rows are free of frames.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The frames after the substitutions of a cap -/

section Subst

/-- **The substitutions of a cap take its entering frames away and bring in only frames of its pairs**, when its pairs
are ranked with distinct entering frames. -/
theorem frames_capSubst_out (rank : ℕ → ℕ) :
    ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → PairsRanked rank ps → (enteringFrames ps).Nodup →
      ∀ c, ∀ f ∈ AccTerm.frames (capSubst ps c), some f ∉ enteringFrames ps ∧
        (f ∈ AccTerm.frames c ∨ ∃ q ∈ ps, f ∈ AccTerm.frames q.1 ∨ f ∈ AccTerm.frames q.2)
  | _, [], _, _, _, c, f, hf => by
      rw [capSubst_nil] at hf
      exact ⟨by simp [enteringFrames], Or.inl hf⟩
  | 0, _ :: _, h, _, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, c, f, hf => by
      obtain ⟨P, j, hfa, hr⟩ := hR (a, b) List.mem_cons_self
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      have hfrA : AccTerm.frames a = AccTerm.frames P ++ [j] := (frameOf_spec a P j hfa).2
      rw [capSubst_cons, Function.comp_apply] at hf
      obtain ⟨hR', he⟩ := pairs_rest rank hR hnd
      have hnd1 : (enteringFrames rest).Nodup := by
        have := hnd; simp only [enteringFrames, List.map_cons, List.nodup_cons] at this; exact this.2
      have hnd' : (enteringFrames (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2))).Nodup := by
        rw [he]; exact hnd1
      obtain ⟨hn', hor⟩ := frames_capSubst_out rank n _ (by simp at hl ⊢; omega) hR' hnd' _ f hf
      -- a frame of a term after the substitution of `j` is not `j`, from the term or the substituted term
      have key : ∀ t, f ∈ AccTerm.frames (pairSubst a b t) →
          f ≠ j ∧ (f ∈ AccTerm.frames t ∨ f ∈ AccTerm.frames a ∨ f ∈ AccTerm.frames b) := by
        intro t ht
        rw [hs] at ht
        rcases AccTerm.frames_subst j _ t f ht with ⟨h1, h2⟩ | ⟨-, h2⟩
        · exact ⟨h2, Or.inl h1⟩
        · have hlt := hr f (by simpa [AccTerm.frames] using h2)
          refine ⟨fun e => by subst e; omega, Or.inr ?_⟩
          simp only [AccTerm.frames, List.mem_append] at h2
          rcases h2 with h2 | h2
          · exact Or.inl (by rw [hfrA]; exact List.mem_append_left _ h2)
          · exact Or.inr h2
      have hne : f ≠ j := by
        rcases hor with hc | ⟨q', hq', hq'f⟩
        · exact (key c hc).1
        · obtain ⟨r0, -, rfl⟩ := List.mem_map.mp hq'
          rcases hq'f with h | h
          · exact (key r0.1 h).1
          · exact (key r0.2 h).1
      refine ⟨?_, ?_⟩
      · simp only [enteringFrames, List.map_cons, hfa, Option.map_some, List.mem_cons, Option.some.injEq, not_or]
        exact ⟨hne, by rw [← enteringFrames, ← he]; exact hn'⟩
      · rcases hor with hc | ⟨q', hq', hq'f⟩
        · rcases (key c hc).2 with h | h | h
          · exact Or.inl h
          · exact Or.inr ⟨(a, b), List.mem_cons_self, Or.inl h⟩
          · exact Or.inr ⟨(a, b), List.mem_cons_self, Or.inr h⟩
        · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hq'
          have hmid : ∀ t, f ∈ AccTerm.frames (pairSubst a b t) → (t = r0.1 ∨ t = r0.2) →
              f ∈ AccTerm.frames c ∨ ∃ q ∈ (a, b) :: rest, f ∈ AccTerm.frames q.1 ∨ f ∈ AccTerm.frames q.2 := by
            intro t ht htr
            rcases (key t ht).2 with h | h | h
            · rcases htr with rfl | rfl
              · exact Or.inr ⟨r0, List.mem_cons_of_mem _ hr0, Or.inl h⟩
              · exact Or.inr ⟨r0, List.mem_cons_of_mem _ hr0, Or.inr h⟩
            · exact Or.inr ⟨(a, b), List.mem_cons_self, Or.inl h⟩
            · exact Or.inr ⟨(a, b), List.mem_cons_self, Or.inr h⟩
          rcases hq'f with h | h
          · exact hmid r0.1 h (Or.inl rfl)
          · exact hmid r0.2 h (Or.inr rfl)

/-- The frames of an entry of a list at an index with the unit as default are frames of an element of the list. -/
theorem frames_getD_one {l : List AccTerm} {i : ℕ} {f : ℕ} (h : f ∈ AccTerm.frames (l.getD i .one)) :
    ∃ m ∈ l, f ∈ AccTerm.frames m := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hl : l[i]? with
  | none => rw [hl] at h; simp [AccTerm.frames] at h
  | some m => rw [hl] at h; exact ⟨m, List.mem_of_getElem? hl, h⟩

end Subst

/-! ## The terms of a state carry entering frames -/

section Node

variable {L : ExactFieldPresentation} {R : RecordDatum L}
variable (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The terms of a state carry only frames of a list**: its members, the members of its oracle values and the
members of its carried positions. -/
def FramesIn (S : List ℕ) (x : NodeW R) : Prop :=
  (∀ ms ∈ x.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f ∈ S) ∧
    (∀ t ∈ x.2.2.1, ∀ m ∈ selMembers t.2, ∀ f ∈ AccTerm.frames m, f ∈ S) ∧
    ∀ e ∈ x.2.2.2, ∀ f ∈ AccTerm.frames e.1, f ∈ S

/-- **A state carries only the entering frames of its runs.** -/
def FramesRow (s : List (ℕ × Bool) × NodeW R) : Prop := FramesIn (rowFrames ent s.1 s.2.2.1) s.2

variable {ent}

/-- Frames within a set are within any larger set. -/
theorem framesIn_mono {S S' : List ℕ} (hS : ∀ f ∈ S, f ∈ S') {x : NodeW R} (h : FramesIn S x) : FramesIn S' x :=
  ⟨fun ms hms m hm f hf => hS f (h.1 ms hms m hm f hf), fun t ht m hm f hf => hS f (h.2.1 t ht m hm f hf),
    fun e he f hf => hS f (h.2.2 e he f hf)⟩

/-- The frames of a shifted term are frames of the term. -/
theorem frames_shift_mem {v : ℕ} {m : AccTerm} {f : ℕ} (h : f ∈ AccTerm.frames (AccTerm.shift v m)) :
    f ∈ AccTerm.frames m := by
  rwa [frames_shift] at h

/-- **A rotation keeps the frames of a state among the entering frames of its runs.** -/
theorem framesRow_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (hl : row.length + 1 = x.2.1.length) (h : FramesRow ent (p :: row, x)) :
    FramesRow ent (row ++ [p], rotNodeW segs e0 addr p row x) := by
  obtain ⟨ms, rest, hxm⟩ : ∃ ms rest, x.2.1 = ms :: rest := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hl; simp at hl
    | cons ms rest => exact ⟨ms, rest, rfl⟩
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] := by
    show x.2.1.tail ++ [(x.2.1.headD []).map _] = _
    rw [hxm]; rfl
  have hS : ∀ f ∈ rowFrames ent (p :: row) x.2.1,
      f ∈ rowFrames ent (row ++ [p]) (rotNodeW segs e0 addr p row x).2.1 := by
    intro f hf
    rw [hxm, rowFrames_cons] at hf
    rw [hmem, rowFrames_append ent (by rw [hxm] at hl; simp at hl; omega)]
    have e : rowFrames ent [p] [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] = portFrames ent p ms := by
      simp [rowFrames, portFrames_mul]
    rw [e]
    rcases List.mem_append.mp hf with h1 | h1
    · exact List.mem_append_right _ h1
    · exact List.mem_append_left _ h1
  have hr : ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f ∈ rowFrames ent (p :: row) x.2.1 := fun m hm =>
    h.1 ms (by rw [hxm]; exact List.mem_cons_self) m hm
  have hW : ∀ m ∈ ms.map (AccTerm.mul (.inv (rootTerm x.1 0))), ∀ f ∈ AccTerm.frames m,
      f ∈ rowFrames ent (p :: row) x.2.1 := by
    intro m hm f hf
    obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
    simp only [AccTerm.frames, frames_rootTerm, List.nil_append] at hf
    exact hr m0 hm0 f hf
  refine framesIn_mono hS ⟨fun ms' hms' m hm f hf => ?_, fun t ht m hm f hf => ?_, fun e he f hf => h.2.2 e he f hf⟩
  · rw [hmem] at hms'
    rcases List.mem_append.mp hms' with h1 | h1
    · exact h.1 ms' (by rw [hxm]; exact List.mem_cons_of_mem _ h1) m hm f hf
    · rw [List.mem_singleton] at h1
      subst h1
      exact hW m hm f hf
  · simp only [rotNodeW, List.cons_append, List.mem_cons, List.mem_append] at ht
    rcases ht with rfl | (ht | ht) | rfl | ht
    · simp only [selMembers, List.mem_append, hxm, List.headD_cons] at hm
      rcases hm with hm | hm
      · exact hW m (List.mem_reverse.mp (mem_selMembers_runSel segs _ _ hm)) f hf
      · exact hW m (mem_selMembers_runSel segs _ _ hm) f hf
    · exact absurd ht List.not_mem_nil
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      rw [selMembers_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact h.2.1 t0 ht0 m0 hm0 f (frames_shift_mem hf)
    · simp only [selMembers, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hr m (List.mem_reverse.mp (mem_selMembers_runSel segs _ _ (by rw [hxm] at hm; exact hm))) f hf
      · exact hr m (mem_selMembers_runSel segs _ _ (by rw [hxm] at hm; exact hm)) f hf
    · exact absurd ht List.not_mem_nil

/-- **Rotations keep the frames of a state among the entering frames of its runs.** -/
theorem framesRow_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), s.1.length = s.2.2.1.length →
    FramesRow ent s → FramesRow ent (rotKW segs e0 addr k s)
  | 0, _, _, h => h
  | _ + 1, ([], _), _, h => h
  | k + 1, (p :: row, c), hl, h => framesRow_rotKW k _
      (by simp only [rotNodeW, List.length_append, List.length_singleton, List.length_tail]; simp at hl; omega)
      (framesRow_rotNodeW segs e0 addr p row c (by simpa using hl) h)

/-- **A tensor product keeps the frames of two states among the entering frames of their runs.** -/
theorem framesRow_tensorW {x y : List (ℕ × Bool) × NodeW R} (hx : x.1.length = x.2.2.1.length)
    (fx : FramesRow ent x) (fy : FramesRow ent y) : FramesRow ent (x.1 ++ y.1, tensorW x.2 y.2) := by
  unfold FramesRow
  rw [rowFrames_tensor ent hx]
  refine ⟨fun ms hms m hm f hf => ?_, fun t ht m hm f hf => ?_, fun e he f hf => ?_⟩
  · rcases List.mem_append.mp hms with h1 | h1
    · exact List.mem_append_left _ (fx.1 ms h1 m hm f hf)
    · obtain ⟨ms0, hms0, rfl⟩ := List.mem_map.mp h1
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact List.mem_append_right _ (fy.1 ms0 hms0 m0 hm0 f (frames_shift_mem hf))
  · rcases List.mem_append.mp ht with h1 | h1
    · exact List.mem_append_left _ (fx.2.1 t h1 m hm f hf)
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h1
      rw [selMembers_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact List.mem_append_right _ (fy.2.1 t0 ht0 m0 hm0 f (frames_shift_mem hf))
  · rcases List.mem_append.mp he with h1 | h1
    · exact List.mem_append_left _ (fx.2.2 e h1 f hf)
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_right _ (fy.2.2 e' he' f (frames_shift_mem hf))


/-- The terms of the pairs of a cap are members of the two capped ports. -/
theorem mem_capPairs_terms (p' : ℕ × Bool) (x : NodeW R) {q : AccTerm × AccTerm} (hq : q ∈ capPairs ent p' x)
    {m : AccTerm} (hm : m = q.1 ∨ m = q.2) : m ∈ x.2.1.headD [] ∨ m ∈ (x.2.1.drop 1).headD [] := by
  unfold capPairs at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have h2 := (List.of_mem_zip hr).2
  have h21 := (List.of_mem_zip h2).1
  have h22 := List.mem_reverse.mp (List.of_mem_zip h2).2
  by_cases hb : r.1 = true
  · simp only [hb, ↓reduceIte] at hm
    rcases hm with rfl | rfl
    · exact Or.inl h21
    · exact Or.inr h22
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hm
    rcases hm with rfl | rfl
    · exact Or.inr h22
    · exact Or.inl h21

/-- **The entering frames of the two capped ports are entering frames of the pairs of the cap**, the two ends of
every segment having opposite flags. -/
theorem mem_enteringFrames_capPairs (p' : ℕ × Bool) (x : NodeW R) (n : ℕ)
    (hl0 : (x.2.1.headD []).length = n) (hl1 : ((x.2.1.drop 1).headD []).length = n)
    (hle : (ent (p'.1, !p'.2)).length = n)
    (mE : ∀ i < n, (ent p').getD (n - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false) {j : ℕ}
    (hj : j ∈ portFrames ent (p'.1, !p'.2) (x.2.1.headD []) ∨ j ∈ portFrames ent p' ((x.2.1.drop 1).headD [])) :
    some j ∈ enteringFrames (framePairs (capPairs ent p' x)) := by
  set ms0 := x.2.1.headD [] with hms0
  set ms1 := (x.2.1.drop 1).headD [] with hms1
  have hlen : (capPairs ent p' x).length = n := by
    simp only [capPairs, List.length_map, List.length_zip, List.length_reverse, ← hms0, ← hms1, hl0, hl1, hle,
      min_self]
  have hpair : ∀ i (hi : i < n), (capPairs ent p' x)[i]'(by omega) =
      if (ent (p'.1, !p'.2)).getD i false then (ms0[i]'(by omega), ms1[n - 1 - i]'(by omega))
      else (ms1[n - 1 - i]'(by omega), ms0[i]'(by omega)) := by
    intro i hi
    have hr : ms1.reverse[i]'(by simp; omega) = ms1[n - 1 - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    simp only [capPairs, ← hms0, ← hms1, List.getElem_map, List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (ent (p'.1, !p'.2)).length by omega), Option.getD_some, hr]
  rw [enteringFrames_framePairs, List.mem_map]
  refine ⟨j, ?_, rfl⟩
  rcases hj with hj | hj
  · obtain ⟨i, hi, hv⟩ := List.mem_filterMap.mp hj
    have hin : i < n := by rw [← hl0]; exact List.mem_range.mp hi
    by_cases he : (ent (p'.1, !p'.2)).getD i false = true
    · simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < ms0.length by
        omega), Option.getD_some] at hv
      refine List.mem_filterMap.mpr ⟨(capPairs ent p' x)[i]'(by omega), List.getElem_mem _, ?_⟩
      rw [hpair i hin]
      simp only [he, ↓reduceIte]
      exact hv
    · have he' : (ent (p'.1, !p'.2)).getD i false = false := by simpa using he
      simp only [he', Bool.false_eq_true, ↓reduceIte] at hv
      exact absurd hv (by simp)
  · obtain ⟨i', hi', hv⟩ := List.mem_filterMap.mp hj
    have hin' : i' < n := by rw [← hl1]; exact List.mem_range.mp hi'
    by_cases he : (ent p').getD i' false = true
    · simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i' < ms1.length by
        omega), Option.getD_some] at hv
      have hi : n - 1 - i' < n := by omega
      have hf : (ent (p'.1, !p'.2)).getD (n - 1 - i') false = false := by
        have := mE (n - 1 - i') hi
        rw [show n - 1 - (n - 1 - i') = i' by omega, he] at this
        simpa using this
      refine List.mem_filterMap.mpr ⟨(capPairs ent p' x)[n - 1 - i']'(by omega), List.getElem_mem _, ?_⟩
      have e : ∀ (a b : ℕ) (ha : a < ms1.length) (hb : b < ms1.length), a = b → ms1[a] = ms1[b] := by
        intros; subst_vars; rfl
      rw [hpair _ hi]
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      rw [e _ i' _ (by omega) (by omega)]
      exact hv
    · have he' : (ent p').getD i' false = false := by simpa using he
      simp only [he', Bool.false_eq_true, ↓reduceIte] at hv
      exact absurd hv (by simp)

/-- **A cap of a ranked state keeps the frames of its terms among the entering frames of its runs**, when the two ends
of every segment have opposite flags and equal ranks. -/
theorem framesIn_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (hrk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x) (n : ℕ)
    (hl0 : (x.2.1.headD []).length = n) (hl1 : ((x.2.1.drop 1).headD []).length = n)
    (hle : (ent (p'.1, !p'.2)).length = n)
    (mE : ∀ i < n, (ent p').getD (n - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < n, rr p' (n - 1 - i) = rr (p'.1, !p'.2) i)
    (h : FramesIn (rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1) x) :
    FramesIn (rowFrames ent row (capNodeW segs e0 addr ent p' row x).2.1) (capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨hR, hnd, -, -⟩ := capPairs_ranked ent rd rankOf rr p' row x hrk n hl0 hl1 hle mE mR
  set ps := framePairs (capPairs ent p' x) with hps
  have hfeq : capSubst (capPairs ent p' x) = capSubst ps := capSubst_framePairs _ (capPairs ent p' x) le_rfl hnd
  obtain ⟨hf, hnd0⟩ := hrk
  obtain ⟨ms0, ms1, rest, hxm, hrest⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      List.Forall₂ (PortRank ent rd rankOf rr) row rest := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hf; cases hf
    | cons ms0 t =>
        cases t with
        | nil => rw [h'] at hf; cases hf with | cons _ b => cases b
        | cons ms1 rest =>
            rw [h'] at hf
            cases hf with | cons _ b => cases b with | cons _ b' => exact ⟨ms0, ms1, rest, rfl, b'⟩
  have hnd0' := hnd0
  rw [hxm, rowFrames_cons, rowFrames_cons] at hnd0'
  have hent : ∀ j, j ∈ portFrames ent (p'.1, !p'.2) ms0 ∨ j ∈ portFrames ent p' ms1 → some j ∈ enteringFrames ps :=
    fun j hj => mem_enteringFrames_capPairs p' x n hl0 hl1 hle mE (by rw [hxm]; exact hj)
  have hd : ∀ j ∈ rowFrames ent row rest, some j ∉ enteringFrames ps := by
    intro j hj hs
    obtain ⟨-, -, hmem, -⟩ := capPairs_ranked ent rd rankOf rr p' row x ⟨hf, hnd0⟩ n hl0 hl1 hle mE mR
    rcases hmem j hs with h1 | h1
    · rw [hxm] at h1
      exact (List.nodup_append.mp hnd0').2.2 j h1 j (List.mem_append_right _ hj) rfl
    · rw [hxm] at h1
      exact (List.nodup_append.mp (List.nodup_append.mp hnd0').2.1).2.2 j h1 j hj rfl
  obtain ⟨-, f2⟩ := forall₂_capSubst ent rd rankOf rr _ hR hnd hrest hd
  have hm : (capNodeW segs e0 addr ent p' row x).2.1 = rest.map (List.map (capSubst ps)) := by
    show (x.2.1.drop 2).map (List.map _) = _
    rw [hxm, hfeq]
    rfl
  have hS' : rowFrames ent row (capNodeW segs e0 addr ent p' row x).2.1 = rowFrames ent row rest := by rw [hm, f2]
  rw [hS']
  -- every term of the state carries entering frames of its runs
  have hS : ∀ m ∈ ms0 ++ ms1, ∀ f ∈ AccTerm.frames m, f ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
    intro m hm f hf'
    rcases List.mem_append.mp hm with hm | hm
    · exact h.1 ms0 (by rw [hxm]; exact List.mem_cons_self) m hm f hf'
    · exact h.1 ms1 (by rw [hxm]; exact List.mem_cons_of_mem _ List.mem_cons_self) m hm f hf'
  have key : ∀ t, (∀ f ∈ AccTerm.frames t, f ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1) →
      ∀ f ∈ AccTerm.frames (capSubst (capPairs ent p' x) t), f ∈ rowFrames ent row rest := by
    intro t ht f hf'
    rw [hfeq] at hf'
    obtain ⟨hne, hor⟩ := frames_capSubst_out rankOf _ ps le_rfl hR hnd t f hf'
    have hin : f ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
      rcases hor with h1 | ⟨q, hq, hqf⟩
      · exact ht f h1
      · have hq' := (mem_framePairs hq).1
        rcases hqf with h2 | h2
        · rcases mem_capPairs_terms p' x hq' (Or.inl rfl) with h3 | h3 <;> rw [hxm] at h3 <;>
            exact hS _ (by simp only [List.headD_cons, List.drop_one, List.tail_cons] at h3; simp [h3]) f h2
        · rcases mem_capPairs_terms p' x hq' (Or.inr rfl) with h3 | h3 <;> rw [hxm] at h3 <;>
            exact hS _ (by simp only [List.headD_cons, List.drop_one, List.tail_cons] at h3; simp [h3]) f h2
    rw [hxm, rowFrames_cons, rowFrames_cons] at hin
    rcases List.mem_append.mp hin with h1 | h1
    · exact absurd (hent f (Or.inl h1)) hne
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact absurd (hent f (Or.inr h2)) hne
      · exact h2
  refine ⟨fun ms hms m hm f hf' => ?_, fun t ht m hm f hf' => ?_, fun e he f hf' => ?_⟩
  · -- the members of the remaining ports
    change ms ∈ (x.2.1.drop 2).map (List.map (capSubst (capPairs ent p' x))) at hms
    obtain ⟨ms', hms', rfl⟩ := List.mem_map.mp hms
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hm
    exact key m' (h.1 ms' (List.mem_of_mem_drop hms') m' hm') f hf'
  · -- the oracle values
    change t ∈ (x.2.2.1.map fun t => (t.1, t.2.map (capSubst (capPairs ent p' x)))) ++
      [(wordCount x.1, (DecoSel.cat (runSel segs (p'.1, !p'.2) (x.2.1.headD []))
        (runSel segs p' ((x.2.1.drop 1).headD []))).map (capSubst (capPairs ent p' x)))] at ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp ht
      rw [selMembers_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact key m0 (h.2.1 t0 ht0 m0 hm0) f hf'
    · rw [List.mem_singleton] at ht
      subst ht
      rw [selMembers_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      refine key m0 (fun f hf => hS m0 ?_ f hf) f hf'
      simp only [selMembers, List.mem_append] at hm0
      rw [hxm] at hm0
      simp only [List.headD_cons, List.drop_one, List.tail_cons] at hm0
      rcases hm0 with hm0 | hm0
      · exact List.mem_append_left _ (mem_selMembers_runSel segs _ _ hm0)
      · exact List.mem_append_right _ (mem_selMembers_runSel segs _ _ hm0)
  · -- the carried positions and the read entries
    change e ∈ (x.2.2.2 ++ readEntries segs ent p' x).map fun e => (capSubst (capPairs ent p' x) e.1, e.2) at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    refine key e'.1 (fun f hf => ?_) f hf'
    rcases List.mem_append.mp he' with he' | he'
    · exact h.2.2 e' he' f hf
    · obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp he'
      obtain ⟨t, ht, a, b, cE, cL, -, rfl, hab⟩ := readEntry_spec segs ent hi
      simp only [AccTerm.frames, List.mem_append] at hf
      have hab' : (∀ g ∈ AccTerm.frames a, g ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1) ∧
          ∀ g ∈ AccTerm.frames b, g ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
        have gd : ∀ (l : List AccTerm) (k : ℕ), l = ms0 ∨ l = ms1.reverse →
            ∀ g ∈ AccTerm.frames (l.getD k .one), g ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
          intro l k hl g hg
          obtain ⟨m, hm, hgm⟩ := frames_getD_one hg
          rcases hl with rfl | rfl
          · exact hS m (List.mem_append_left _ hm) g hgm
          · exact hS m (List.mem_append_right _ (List.mem_reverse.mp hm)) g hgm
        rw [hxm] at hab
        simp only [List.headD_cons, List.drop_one, List.tail_cons] at hab
        rcases hab with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
        · exact ⟨gd _ _ (Or.inl rfl), gd _ _ (Or.inr rfl)⟩
        · exact ⟨gd _ _ (Or.inr rfl), gd _ _ (Or.inl rfl)⟩
      rcases hf with (hf | hf) | hf
      · exact h.2.2 t ht f hf
      · exact hab'.1 f hf
      · exact hab'.2 f hf


/-- **A tensor product keeps the frames of two states in a list.** -/
theorem framesIn_tensorW {S : List ℕ} {x y : NodeW R} (fx : FramesIn S x) (fy : FramesIn S y) :
    FramesIn S (tensorW x y) := by
  refine ⟨fun ms hms m hm f hf => ?_, fun t ht m hm f hf => ?_, fun e he f hf => ?_⟩
  · rcases List.mem_append.mp hms with h1 | h1
    · exact fx.1 ms h1 m hm f hf
    · obtain ⟨ms0, hms0, rfl⟩ := List.mem_map.mp h1
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact fy.1 ms0 hms0 m0 hm0 f (frames_shift_mem hf)
  · rcases List.mem_append.mp ht with h1 | h1
    · exact fx.2.1 t h1 m hm f hf
    · obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp h1
      rw [selMembers_map] at hm
      obtain ⟨m0, hm0, rfl⟩ := List.mem_map.mp hm
      exact fy.2.1 t0 ht0 m0 hm0 f (frames_shift_mem hf)
  · rcases List.mem_append.mp he with h1 | h1
    · exact fx.2.2 e h1 f hf
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      exact fy.2.2 e' he' f (frames_shift_mem hf)

/-- **The closure of states free of frames is free of frames.** -/
theorem framesIn_closeNodesW : ∀ nodes : List (List (ℕ × Bool) × NodeW R), (∀ n ∈ nodes, FramesIn [] n.2) →
    FramesIn [] (closeNodesW e0 nodes)
  | [], _ => ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      fun _ h => absurd h List.not_mem_nil⟩
  | x :: rest, h => framesIn_tensorW (h x List.mem_cons_self)
      (framesIn_closeNodesW rest fun n hn => h n (List.mem_cons_of_mem _ hn))

/-- A map of the members of a selection depends only on its values at the members. -/
theorem decoSel_map_congr {G G' : Type} {f g : G → G'} :
    ∀ σ : DecoSel R G, (∀ m ∈ selMembers σ, f m = g m) → σ.map f = σ.map g
  | .lit _, _ => rfl
  | .ref _ m _, h => by simp only [DecoSel.map, h m (by simp [selMembers])]
  | .cat x y, h => by
      simp only [DecoSel.map]
      rw [decoSel_map_congr x fun m hm => h m (by simp [selMembers, hm]),
        decoSel_map_congr y fun m hm => h m (by simp [selMembers, hm])]
  | .dupRef _ _ m _, h => by simp only [DecoSel.map, h m (by simp [selMembers])]

/-- A successful lookup comes from an entry of the table. -/
theorem lookup_some_mem_pair {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (k, v) :: l, a, b, h => by
      simp only [List.lookup] at h
      cases hak : a == k
      · rw [hak] at h; exact List.mem_cons_of_mem _ (lookup_some_mem_pair l h)
      · rw [hak] at h
        simp only [Option.some.injEq] at h
        subst h
        rw [beq_iff_eq] at hak
        subst hak
        exact List.mem_cons_self

/-- **The oracle of a state free of frames does not depend on the values of the frames.** -/
theorem nodeO_congr_frames {G : Type} [Group G] {x : NodeW R} (h : FramesIn [] x) (leaf fr fr' : ℕ → G) (k : ℕ) :
    nodeO leaf fr x k = nodeO leaf fr' x k := by
  unfold nodeO
  cases hk : x.2.2.1.lookup k with
  | none => rfl
  | some σ =>
      simp only [Option.getD_some]
      refine decoSel_map_congr σ fun m hm => AccTerm.eval_congr_frames leaf m fun j hj => ?_
      exact absurd (h.2.1 (k, σ) (lookup_some_mem_pair _ hk) m hm j hj) List.not_mem_nil

variable (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include mE mR entLen

/-- **The cap of a ranked state at its first two ports keeps the frames of its terms among its entering frames.** -/
theorem framesRow_capNode {e : ℕ} {b : Bool} {t : List (ℕ × Bool) × NodeW R}
    (hrow : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2)
    (rk : RankInv ent rd rankOf rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2) t.2)
    (hl : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
      (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2) t.2.2.1) (ft : FramesRow ent t) :
    FramesRow ent (t.1.drop 2, capNodeW segs e0 addr ent (e, !b) (t.1.drop 2) t.2) := by
  obtain ⟨ms0, ms1, rest, hxm, l0, l1⟩ : ∃ ms0 ms1 rest, t.2.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (segs e).length ∧ ms1.length = (segs e).length := by
    cases h' : t.2.2.1 with
    | nil => rw [h'] at hl; cases hl
    | cons a u =>
        cases u with
        | nil => rw [h'] at hl; cases hl with | cons _ c => cases c
        | cons a' rest =>
            rw [h'] at hl
            cases hl with | cons c1 c => cases c with | cons c2 _ => exact ⟨a, a', rest, rfl, c1, c2⟩
  have hl0 : (t.2.2.1.headD []).length = (segs e).length := by rw [hxm]; exact l0
  have hl1 : ((t.2.2.1.drop 1).headD []).length = (segs e).length := by rw [hxm]; exact l1
  have hle : (ent ((e, !b).1, !(e, !b).2)).length = (segs e).length := entLen _
  have ft' : FramesIn (rowFrames ent (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2) t.2.2.1) t.2 := by
    have := ft; unfold FramesRow at this; rwa [hrow] at this
  exact framesIn_capNodeW rd rankOf rr segs e0 addr (e, !b) (t.1.drop 2) t.2 rk (segs e).length hl0 hl1 hle
    (by simpa using mE e (!b)) (by simpa using mR e (!b)) ft'

/-- **The fusion of ranked states with disjoint entering frames keeps the frames among the entering frames.** -/
theorem framesRow_fuseNodesW (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1)
    (hey : (e, !b) ∈ y.1) (lx : Lens segs x) (ly : Lens segs y) (rx : RankInv ent rd rankOf rr x.1 x.2)
    (ry : RankInv ent rd rankOf rr y.1 y.2) (dj : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1)
    (fx : FramesRow ent x) (fy : FramesRow ent y) : FramesRow ent (fuseNodesW segs e0 addr ent e b x y) := by
  obtain ⟨hrow', rt1, lt, -⟩ := rankCap_fuse ent rd rankOf rr segs e0 addr e b hex hey lx ly rx ry dj
  have fx' := framesRow_rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x lx.length_eq fx
  have fy' := framesRow_rotKW segs e0 addr (y.1.idxOf (e,!b)) y ly.length_eq fy
  have lx' := lens_rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x lx
  have ly' := lens_rotKW segs e0 addr (y.1.idxOf (e,!b)) y ly
  have ft0 := framesRow_tensorW lx'.length_eq fx' fy'
  have ft := framesRow_rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1) _
    (lens_tensor segs lx' ly').length_eq ft0
  exact framesRow_capNode rd rankOf rr segs e0 addr mE mR entLen hrow' rt1 lt ft

/-- **The cap of a loop of a ranked state keeps the frames among the entering frames.** -/
theorem framesRow_capLoopW (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (lx : Lens segs x)
    (rx : RankInv ent rd rankOf rr x.1 x.2) (fx : FramesRow ent x) :
    FramesRow ent (capLoopW segs e0 addr ent e b x) := by
  obtain ⟨hrow', rt1, lt, -⟩ := rankCap_loop ent rd rankOf rr segs e0 addr e b hadj lx rx
  exact framesRow_capNode rd rankOf rr segs e0 addr mE mR entLen hrow' rt1 lt
    (framesRow_rotKW segs e0 addr _ x lx.length_eq fx)

/-- **A step of the elimination of ranked nodes keeps the frames among the entering frames.** -/
theorem framesRow_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R)) (h : NInv ent rd rankOf rr segs nodes)
    (hf : ∀ n ∈ nodes, FramesRow ent n) : ∀ n ∈ elimStepW segs e0 addr ent nodes, FramesRow ent n := by
  obtain ⟨hn, hnd⟩ := h
  unfold elimStepW
  rcases hf' : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact hf
    · obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hx := hn x (perm.symm.subset List.mem_cons_self)
      intro n hn'
      rcases List.mem_cons.mp hn' with rfl | hn'
      · exact framesRow_capLoopW rd rankOf rr segs e0 addr mE mR entLen p.1 p.2 hR' hx.1 hx.2
          (hf x (perm.symm.subset List.mem_cons_self))
      · exact hf n (perm.symm.subset (List.mem_cons_of_mem _ hn'))
  · simp only
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf'
    have hx := hn x (perm.symm.subset List.mem_cons_self)
    have hy := hn y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnd' : (allFrames ent (x :: y :: rest)).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1) perm).nodup_iff.mp hnd
    simp only [allFrames, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    intro n hn'
    rcases List.mem_cons.mp hn' with rfl | hn'
    · exact framesRow_fuseNodesW rd rankOf rr segs e0 addr mE mR entLen p.1 p.2 hp hq hx.1 hy.1 hx.2 hy.2 dxy
        (hf x (perm.symm.subset List.mem_cons_self))
        (hf y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hf n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn')))

/-- **The elimination of ranked nodes keeps the frames of every node among the entering frames of its runs.** -/
theorem framesRow_eliminateW : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)),
    NInv ent rd rankOf rr segs nodes → (∀ n ∈ nodes, FramesRow ent n) →
    ∀ n ∈ eliminateW segs e0 addr ent k nodes, FramesRow ent n
  | 0, _, _, hf => hf
  | k + 1, nodes, h, hf => framesRow_eliminateW k _
      (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen nodes h).2
      (framesRow_elimStepW rd rankOf rr segs e0 addr mE mR entLen nodes h hf)

/-- **The closure of the eliminated nodes is free of frames** once every row is empty. -/
theorem framesIn_final (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)) (h : NInv ent rd rankOf rr segs nodes)
    (hf : ∀ n ∈ nodes, FramesRow ent n) (hrows : ∀ n ∈ eliminateW segs e0 addr ent k nodes, n.1 = []) :
    FramesIn [] (closeNodesW e0 (eliminateW segs e0 addr ent k nodes)) := by
  refine framesIn_closeNodesW e0 _ fun n hn => ?_
  have h1 := framesRow_eliminateW rd rankOf rr segs e0 addr mE mR entLen k nodes h hf n hn
  unfold FramesRow at h1
  rw [hrows n hn] at h1
  exact h1

end Node

end SymPlGH.Record.Direct
