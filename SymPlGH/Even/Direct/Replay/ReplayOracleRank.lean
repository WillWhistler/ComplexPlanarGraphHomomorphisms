module

public import SymPlGH.Even.Direct.Replay.ReplayOracleAgree

/-!
# The ranks of the frames along the elimination

Lemma 14.34 (a strand is carried from its start). Every run of a port is
ranked by the passage distance of its strands from their starts (`rr`). A state is ranked (`RankInv`) when every
entering run is `P · frame j` with `P` free of frames and `j` of the rank of the run, every frame of a leaving run is
ranked below the run, and the entering frames are distinct. Rotations keep it (`rankInv_rotNodeW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Rank

variable (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)

/-- A run of the port `q` at the index `i` is ranked: an entering run is `P · frame j`, `P` free of frames and `j` of
the rank of the run, or a read run free of frames (its strand starts at its read, `rd`); every frame of a leaving run
is ranked below the run. -/
def RunRank (q : ℕ × Bool) (i : ℕ) (m : AccTerm) : Prop :=
  ((ent q).getD i false = true → (∃ P j, frameOf m = some (P, j) ∧ AccTerm.frames P = [] ∧ rankOf j = rr q i) ∨
      (AccTerm.frames m = [] ∧ (rd q).getD i false = true)) ∧
    ((ent q).getD i false = false → ∀ f ∈ AccTerm.frames m, rankOf f < rr q i)

/-- Every run of a port is ranked. -/
def PortRank (q : ℕ × Bool) (ms : List AccTerm) : Prop :=
  ∀ i (h : i < ms.length), RunRank ent rd rankOf rr q i ms[i]

/-- The entering frames of a port. -/
def portFrames (q : ℕ × Bool) (ms : List AccTerm) : List ℕ :=
  (List.range ms.length).filterMap fun i =>
    if (ent q).getD i false then (frameOf (ms.getD i .one)).map Prod.snd else none

/-- The entering frames of a row. -/
def rowFrames (row : List (ℕ × Bool)) (mss : List (List AccTerm)) : List ℕ :=
  (List.zipWith (portFrames ent) row mss).flatten

/-- **A ranked state**: every run ranked, the entering frames distinct. -/
def RankInv (row : List (ℕ × Bool)) (x : NodeW R) : Prop :=
  List.Forall₂ (PortRank ent rd rankOf rr) row x.2.1 ∧ (rowFrames ent row x.2.1).Nodup

/-- The frame of a left product is the product with the frame of the term. -/
theorem frameOf_mul (Q a : AccTerm) : frameOf (.mul Q a) = (frameOf a).map fun r => (.mul Q r.1, r.2) := rfl

/-- A left product by a frame-free term keeps the run rank. -/
theorem runRank_mul (q : ℕ × Bool) (i : ℕ) (Q m : AccTerm) (hQ : AccTerm.frames Q = [])
    (h : RunRank ent rd rankOf rr q i m) : RunRank ent rd rankOf rr q i (.mul Q m) := by
  refine ⟨fun he => ?_, fun he f hf => ?_⟩
  · rcases h.1 he with ⟨P, j, hfm, hP, hj⟩ | ⟨hm, hr⟩
    · exact Or.inl ⟨.mul Q P, j, by rw [frameOf_mul, hfm]; rfl, by simp [AccTerm.frames, hQ, hP], hj⟩
    · exact Or.inr ⟨by simp [AccTerm.frames, hQ, hm], hr⟩
  · simp only [AccTerm.frames, hQ, List.nil_append] at hf
    exact h.2 he f hf

/-- Left products by a term keep the port frames. -/
theorem portFrames_mul (q : ℕ × Bool) (ms : List AccTerm) (Q : AccTerm) :
    portFrames ent q (ms.map (AccTerm.mul Q)) = portFrames ent q ms := by
  unfold portFrames
  rw [List.length_map]
  refine List.filterMap_congr rfl fun i hi => ?_
  have hi' : i < ms.length := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    Option.getD_some, frameOf_mul, Option.map_map, Function.comp_def]

/-- The row frames of a row headed by `q` start with its port frames. -/
theorem rowFrames_cons (q : ℕ × Bool) (row : List (ℕ × Bool)) (ms : List AccTerm) (mss : List (List AccTerm)) :
    rowFrames ent (q :: row) (ms :: mss) = portFrames ent q ms ++ rowFrames ent row mss := rfl

/-- The row frames of a concatenation are the concatenated row frames. -/
theorem rowFrames_append {row row' : List (ℕ × Bool)} {mss mss' : List (List AccTerm)} (h : row.length = mss.length) :
    rowFrames ent (row ++ row') (mss ++ mss') = rowFrames ent row mss ++ rowFrames ent row' mss' := by
  simp only [rowFrames, List.zipWith_append h, List.flatten_append]

/-- Shifting a term keeps its frames. -/
theorem frames_shift (v : ℕ) : ∀ a : AccTerm, AccTerm.frames (AccTerm.shift v a) = AccTerm.frames a
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul a b => by simp [AccTerm.shift, AccTerm.frames, frames_shift v a, frames_shift v b]
  | .inv a => by simp [AccTerm.shift, AccTerm.frames, frames_shift v a]

/-- The frame of a shifted term is the shifted frame. -/
theorem frameOf_shift (v : ℕ) : ∀ a : AccTerm,
    frameOf (AccTerm.shift v a) = (frameOf a).map fun r => (AccTerm.shift v r.1, r.2)
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul P a => by
      simp only [AccTerm.shift, frameOf, frameOf_shift v a, Option.map_map]
      rfl
  | .inv _ => rfl

/-- Shifting keeps the run rank. -/
theorem runRank_shift (q : ℕ × Bool) (i v : ℕ) (m : AccTerm) (h : RunRank ent rd rankOf rr q i m) :
    RunRank ent rd rankOf rr q i (AccTerm.shift v m) := by
  refine ⟨fun he => ?_, fun he f hf => ?_⟩
  · rcases h.1 he with ⟨P, j, hfm, hP, hj⟩ | ⟨hm, hr⟩
    · exact Or.inl ⟨AccTerm.shift v P, j, by rw [frameOf_shift, hfm]; rfl, by rw [frames_shift, hP], hj⟩
    · exact Or.inr ⟨by rw [frames_shift, hm], hr⟩
  · rw [frames_shift] at hf
    exact h.2 he f hf

/-- Shifting keeps the port frames. -/
theorem portFrames_shift (q : ℕ × Bool) (ms : List AccTerm) (v : ℕ) :
    portFrames ent q (ms.map (AccTerm.shift v)) = portFrames ent q ms := by
  unfold portFrames
  rw [List.length_map]
  refine List.filterMap_congr rfl fun i hi => ?_
  have hi' : i < ms.length := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
    Option.getD_some, frameOf_shift, Option.map_map, Function.comp_def]

/-- Shifting keeps the row frames. -/
theorem rowFrames_shift (v : ℕ) : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
    rowFrames ent row (mss.map (List.map (AccTerm.shift v))) = rowFrames ent row mss
  | [], _ => rfl
  | _ :: _, [] => rfl
  | q :: row, ms :: mss => by
      rw [List.map_cons, rowFrames_cons, rowFrames_cons, portFrames_shift, rowFrames_shift v row mss]

/-- Shifting keeps the port ranks. -/
theorem forall₂_portRank_shift (v : ℕ) : ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)},
    List.Forall₂ (PortRank ent rd rankOf rr) row mss →
      List.Forall₂ (PortRank ent rd rankOf rr) row (mss.map (List.map (AccTerm.shift v)))
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (fun i hi => by
      simp only [List.getElem_map]
      exact runRank_shift ent rd rankOf rr _ i _ _ (h i (by simpa using hi))) (forall₂_portRank_shift v t)

/-- **The tensor product of two ranked states with disjoint entering frames is ranked.** -/
theorem rankInv_tensorW {rowx rowy : List (ℕ × Bool)} {x y : NodeW R} (hx : RankInv ent rd rankOf rr rowx x)
    (hy : RankInv ent rd rankOf rr rowy y) (hd : List.Disjoint (rowFrames ent rowx x.2.1) (rowFrames ent rowy y.2.1)) :
    RankInv ent rd rankOf rr (rowx ++ rowy) (tensorW x y) := by
  obtain ⟨fx, ndx⟩ := hx
  obtain ⟨fy, ndy⟩ := hy
  have fy' := forall₂_portRank_shift ent rd rankOf rr (CExpr.varKinds x.1).length fy
  refine ⟨forall₂_append' fx fy', ?_⟩
  show (rowFrames ent (rowx ++ rowy) (x.2.1 ++ y.2.1.map (List.map (AccTerm.shift _)))).Nodup
  rw [rowFrames_append ent fx.length_eq, rowFrames_shift]
  exact List.nodup_append.mpr ⟨ndx, ndy, fun a ha b hb e => hd ha (e ▸ hb)⟩

/-- A filter map with distinct values is injective on a list with no repeats. -/
theorem filterMap_inj {α β : Type} (g : α → Option β) : ∀ {l : List α}, (l.filterMap g).Nodup →
    ∀ {a b : α} {v : β}, a ∈ l → b ∈ l → g a = some v → g b = some v → l.Nodup → a = b
  | [], _, _, _, _, ha, _, _, _, _ => absurd ha List.not_mem_nil
  | c :: t, hn, a, b, v, ha, hb, hga, hgb, hl => by
      have hc : c ∉ t := (List.nodup_cons.mp hl).1
      rcases hgc : g c with _ | w
      · rw [List.filterMap_cons_none hgc] at hn
        rcases List.mem_cons.mp ha with rfl | ha
        · rw [hgc] at hga; cases hga
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [hgc] at hgb; cases hgb
        exact filterMap_inj g hn ha hb hga hgb (List.nodup_cons.mp hl).2
      · rw [List.filterMap_cons_some hgc] at hn
        have hw := (List.nodup_cons.mp hn).1
        rcases List.mem_cons.mp ha with ea | ha' <;> rcases List.mem_cons.mp hb with eb | hb'
        · rw [ea, eb]
        · subst ea; rw [hgc] at hga; cases hga
          exact absurd (List.mem_filterMap.mpr ⟨b, hb', hgb⟩) hw
        · subst eb; rw [hgc] at hgb; cases hgb
          exact absurd (List.mem_filterMap.mpr ⟨a, ha', hga⟩) hw
        · exact filterMap_inj g (List.nodup_cons.mp hn).2 ha' hb' hga hgb (List.nodup_cons.mp hl).2

/-- The frame of an entering member is a port frame. -/
theorem mem_portFrames {q : ℕ × Bool} {ms : List AccTerm} {i : ℕ} (hi : i < ms.length)
    (he : (ent q).getD i false = true) {j : ℕ} (hj : (frameOf ms[i]).map Prod.snd = some j) :
    j ∈ portFrames ent q ms := by
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hj

/-- Entering members with the same frame are the same member. -/
theorem portFrames_inj {q : ℕ × Bool} {ms : List AccTerm} (nd : (portFrames ent q ms).Nodup) {i i' : ℕ}
    (hi : i < ms.length) (hi' : i' < ms.length) (he : (ent q).getD i false = true)
    (he' : (ent q).getD i' false = true) {j : ℕ} (hj : (frameOf ms[i]).map Prod.snd = some j)
    (hj' : (frameOf ms[i']).map Prod.snd = some j) : i = i' := by
  refine filterMap_inj _ nd (v := j) (List.mem_range.mpr hi) (List.mem_range.mpr hi') ?_ ?_ List.nodup_range
  · simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hj
  · simp only [he', ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hj'

/-- **The pairs of a cap of a ranked state with a frame are ranked, with distinct entering frames, and every other pair
enters at a read run**, when the two ends of every segment have opposite flags and equal ranks. -/
theorem capPairs_ranked (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x) (n : ℕ)
    (hl0 : (x.2.1.headD []).length = n) (hl1 : ((x.2.1.drop 1).headD []).length = n)
    (hle : (ent (p'.1, !p'.2)).length = n)
    (mE : ∀ i < n, (ent p').getD (n - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < n, rr p' (n - 1 - i) = rr (p'.1, !p'.2) i) :
    PairsRanked rankOf (framePairs (capPairs ent p' x)) ∧ (enteringFrames (framePairs (capPairs ent p' x))).Nodup ∧
      (∀ j, some j ∈ enteringFrames (framePairs (capPairs ent p' x)) →
        j ∈ portFrames ent (p'.1, !p'.2) (x.2.1.headD []) ∨ j ∈ portFrames ent p' ((x.2.1.drop 1).headD [])) ∧
      ∀ i < (x.2.1.headD []).length,
        frameOf (if (ent (p'.1, !p'.2)).getD i false then (x.2.1.headD []).getD i .one
          else ((x.2.1.drop 1).headD []).reverse.getD i .one) = none →
        (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
          else (rd p').getD (((x.2.1.drop 1).headD []).length - 1 - i) false) = true := by
  obtain ⟨hf, hnd⟩ := h
  obtain ⟨ms0, ms1, rest, hxm, h0, h1⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      PortRank ent rd rankOf rr (p'.1, !p'.2) ms0 ∧ PortRank ent rd rankOf rr p' ms1 := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hf; cases hf
    | cons ms0 t =>
        cases t with
        | nil => rw [h'] at hf; cases hf with | cons _ b => cases b
        | cons ms1 rest =>
            rw [h'] at hf
            cases hf with | cons a b => cases b with | cons a' _ => exact ⟨ms0, ms1, rest, rfl, a, a'⟩
  rw [hxm] at hl0 hl1 hnd
  simp only [List.headD_cons, List.drop_one, List.tail_cons] at hl0 hl1
  rw [rowFrames_cons, rowFrames_cons] at hnd
  have nd0 : (portFrames ent (p'.1, !p'.2) ms0).Nodup := (List.nodup_append.mp hnd).1
  have nd1 : (portFrames ent p' ms1).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have dj : ∀ j, j ∈ portFrames ent (p'.1, !p'.2) ms0 → j ∈ portFrames ent p' ms1 → False := fun j a b =>
    (List.nodup_append.mp hnd).2.2 j a j (List.mem_append_left _ b) rfl
  have hlen : (capPairs ent p' x).length = n := by
    simp only [capPairs, List.length_map, List.length_zip, hxm, List.headD_cons, List.drop_one, List.tail_cons,
      List.length_reverse, hl0, hl1, hle, min_self]
  have hpair : ∀ i (hi : i < (capPairs ent p' x).length), (capPairs ent p' x)[i] =
      if (ent (p'.1, !p'.2)).getD i false then (ms0[i]'(by omega), ms1[n - 1 - i]'(by omega))
      else (ms1[n - 1 - i]'(by omega), ms0[i]'(by omega)) := by
    intro i hi
    have hr : ms1.reverse[i]'(by simp; omega) = ms1[n - 1 - i]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    simp only [capPairs, hxm, List.headD_cons, List.drop_one, List.tail_cons, List.getElem_map, List.getElem_zip,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (ent (p'.1, !p'.2)).length by omega),
      Option.getD_some, hr]
  -- the entering run of a pair with a frame
  have hent : ∀ i (hi : i < n) (j : ℕ), (frameOf ((capPairs ent p' x)[i]'(by omega)).1).map Prod.snd = some j →
      ((ent (p'.1, !p'.2)).getD i false = true → (frameOf (ms0[i]'(by omega))).map Prod.snd = some j) ∧
      ((ent (p'.1, !p'.2)).getD i false = false → (ent p').getD (n - 1 - i) false = true ∧
        (frameOf (ms1[n - 1 - i]'(by omega))).map Prod.snd = some j) := by
    intro i hi j hj
    rw [hpair i (by omega)] at hj
    by_cases hf0 : (ent (p'.1, !p'.2)).getD i false = true
    · simp only [hf0, ↓reduceIte] at hj
      exact ⟨fun _ => hj, fun h => by simp_all⟩
    · have hf1 : (ent p').getD (n - 1 - i) false = true := by rw [mE i hi]; simpa using hf0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hj
      exact ⟨fun h => by simp_all, fun _ => ⟨hf1, hj⟩⟩
  -- an entering run with a frame has the frame form
  have frameForm : ∀ {q : ℕ × Bool} {i : ℕ} {m P : AccTerm} {j : ℕ}, (ent q).getD i false = true →
      RunRank ent rd rankOf rr q i m → frameOf m = some (P, j) → AccTerm.frames P = [] ∧ rankOf j = rr q i := by
    intro q i m P j he hr hfm
    rcases hr.1 he with ⟨P', j', hfm', hP', hj'⟩ | ⟨hm, -⟩
    · rw [hfm] at hfm'
      simp only [Option.some.injEq, Prod.mk.injEq] at hfm'
      obtain ⟨rfl, rfl⟩ := hfm'
      exact ⟨hP', hj'⟩
    · exact absurd hm (by rw [(frameOf_spec _ P j hfm).2]; simp)
  refine ⟨fun q hq => ?_, ?_, fun j hj => ?_, fun i hi hnone => ?_⟩
  · obtain ⟨hq', P, j, hfq⟩ := mem_framePairs hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq'
    have hin : i < n := by omega
    refine ⟨P, j, hfq, fun m hm => ?_⟩
    rw [hpair i hi] at hfq hm
    by_cases hf0 : (ent (p'.1, !p'.2)).getD i false = true
    · simp only [hf0, ↓reduceIte] at hfq hm
      obtain ⟨hP, hj⟩ := frameForm hf0 (h0 i (by omega)) hfq
      rw [hP, List.nil_append] at hm
      have hf1 : (ent p').getD (n - 1 - i) false = false := by rw [mE i hin, hf0]; rfl
      have := (h1 (n - 1 - i) (by omega)).2 hf1 m hm
      rw [mR i hin] at this
      omega
    · have hf1 : (ent p').getD (n - 1 - i) false = true := by rw [mE i hin]; simpa using hf0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hfq hm
      obtain ⟨hP, hj⟩ := frameForm hf1 (h1 (n - 1 - i) (by omega)) hfq
      rw [hP, List.nil_append] at hm
      have := (h0 i (by omega)).2 (by simpa using hf0) m hm
      rw [hj, mR i hin]
      omega
  · rw [enteringFrames_framePairs]
    refine (nodup_filterMap_of_getElem _ _ fun i i' hi hi' v hii' hv hv' => ?_).map (Option.some_injective _)
    have hin : i < n := by omega
    have hin' : i' < n := by omega
    obtain ⟨hj0, hj1⟩ := hent i hin v hv
    obtain ⟨hj0', hj1'⟩ := hent i' hin' v hv'
    by_cases a : (ent (p'.1, !p'.2)).getD i false = true <;>
      by_cases b : (ent (p'.1, !p'.2)).getD i' false = true
    · have := portFrames_inj ent nd0 (by omega) (by omega) a b (hj0 a) (hj0' b)
      omega
    · exact dj v (mem_portFrames ent (by omega) a (hj0 a))
        (mem_portFrames ent (by omega) (hj1' (by simpa using b)).1 (hj1' (by simpa using b)).2)
    · exact dj v (mem_portFrames ent (by omega) b (hj0' b))
        (mem_portFrames ent (by omega) (hj1 (by simpa using a)).1 (hj1 (by simpa using a)).2)
    · have := portFrames_inj ent nd1 (by omega) (by omega) (hj1 (by simpa using a)).1 (hj1' (by simpa using b)).1
        (hj1 (by simpa using a)).2 (hj1' (by simpa using b)).2
      omega
  · rw [hxm]
    simp only [List.headD_cons, List.drop_one, List.tail_cons]
    rw [enteringFrames_framePairs, List.mem_map] at hj
    obtain ⟨j', hj', hjj⟩ := hj
    simp only [Option.some.injEq] at hjj
    subst hjj
    obtain ⟨q, hq, hqj⟩ := List.mem_filterMap.mp hj'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨hj0, hj1⟩ := hent i (by omega) j' hqj
    by_cases a : (ent (p'.1, !p'.2)).getD i false = true
    · exact Or.inl (mem_portFrames ent (by omega) a (hj0 a))
    · exact Or.inr (mem_portFrames ent (by omega) (hj1 (by simpa using a)).1 (hj1 (by simpa using a)).2)
  · rw [hxm] at hi hnone ⊢
    simp only [List.headD_cons, List.drop_one, List.tail_cons] at hi hnone ⊢
    have hin : i < n := by omega
    have hg0 : ms0.getD i .one = ms0[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have hg1 : ms1.reverse.getD i .one = ms1[n - 1 - i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
        Option.getD_some, List.getElem_reverse]
      congr 1
      omega
    by_cases hf0 : (ent (p'.1, !p'.2)).getD i false = true
    · simp only [hf0, ↓reduceIte, hg0] at hnone ⊢
      rcases (h0 i (by omega)).1 hf0 with ⟨P, j, hfm, -, -⟩ | ⟨-, hr⟩
      · rw [hfm] at hnone
        cases hnone
      · exact hr
    · have hf1 : (ent p').getD (n - 1 - i) false = true := by rw [mE i hin]; simpa using hf0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte, hg1, hl1] at hnone ⊢
      rcases (h1 (n - 1 - i) (by omega)).1 hf1 with ⟨P, j, hfm, -, -⟩ | ⟨-, hr⟩
      · rw [hfm] at hnone
        cases hnone
      · exact hr

/-- The runs of the other ports under the substitutions of a cap: entering runs kept, leaving runs still ranked
below their runs. -/
theorem forall₂_capSubst (ps : List (AccTerm × AccTerm)) (hR : PairsRanked rankOf ps)
    (hnd : (enteringFrames ps).Nodup) :
    ∀ {row : List (ℕ × Bool)} {mss : List (List AccTerm)}, List.Forall₂ (PortRank ent rd rankOf rr) row mss →
      (∀ j ∈ rowFrames ent row mss, some j ∉ enteringFrames ps) →
      List.Forall₂ (PortRank ent rd rankOf rr) row (mss.map (List.map (capSubst ps))) ∧
        rowFrames ent row (mss.map (List.map (capSubst ps))) = rowFrames ent row mss
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | q :: row, ms :: mss, .cons hq t, hd => by
      have hd1 : ∀ j ∈ portFrames ent q ms, some j ∉ enteringFrames ps := fun j hj =>
        hd j (by rw [rowFrames_cons]; exact List.mem_append_left _ hj)
      have hd2 : ∀ j ∈ rowFrames ent row mss, some j ∉ enteringFrames ps := fun j hj =>
        hd j (by rw [rowFrames_cons]; exact List.mem_append_right _ hj)
      obtain ⟨ih1, ih2⟩ := forall₂_capSubst ps hR hnd t hd2
      -- an entering run is kept
      have keep : ∀ i (hi : i < ms.length), (ent q).getD i false = true → capSubst ps ms[i] = ms[i] := by
        intro i hi he
        rcases (hq i hi).1 he with ⟨P, j, hfm, hP, -⟩ | ⟨hm, -⟩
        · refine capSubst_of_disjoint rankOf _ ps le_rfl hR hnd _ fun k hk => ?_
          rw [(frameOf_spec _ P j hfm).2, hP, List.nil_append, List.mem_singleton] at hk
          subst hk
          exact hd1 k (mem_portFrames ent hi he (by rw [hfm]; rfl))
        · exact capSubst_of_disjoint rankOf _ ps le_rfl hR hnd _ fun k hk => absurd hk (by rw [hm]; simp)
      have hpf : portFrames ent q (ms.map (capSubst ps)) = portFrames ent q ms := by
        unfold portFrames
        rw [List.length_map]
        refine List.filterMap_congr rfl fun i hi => ?_
        have hi' : i < ms.length := List.mem_range.mp hi
        by_cases he : (ent q).getD i false = true
        · simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
            Option.map_some, Option.getD_some, keep i hi' he]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
      refine ⟨.cons (fun i hi => ?_) ih1, ?_⟩
      · rw [List.length_map] at hi
        simp only [List.getElem_map]
        refine ⟨fun he => by rw [keep i hi he]; exact (hq i hi).1 he, fun he f hf => ?_⟩
        obtain ⟨g, hg, hfg⟩ := capSubst_frames rankOf _ ps le_rfl hR hnd _ f hf
        have := (hq i hi).2 he g hg
        omega
      · rw [List.map_cons, rowFrames_cons, rowFrames_cons, hpf, ih2]

variable (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- The entering frames of a rotated state are those of the state. -/
theorem rowFrames_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R) (hl : row.length + 1 = x.2.1.length) :
    ∀ j ∈ rowFrames ent (row ++ [p]) (rotNodeW segs e0 addr p row x).2.1, j ∈ rowFrames ent (p :: row) x.2.1 := by
  intro j hj
  obtain ⟨ms, rest, hxm⟩ : ∃ ms rest, x.2.1 = ms :: rest := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hl; simp at hl
    | cons ms rest => exact ⟨ms, rest, rfl⟩
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] := by
    show x.2.1.tail ++ [(x.2.1.headD []).map _] = _
    rw [hxm]; rfl
  rw [hxm] at hl ⊢
  rw [hmem, rowFrames_append ent (by simp at hl; omega)] at hj
  rw [rowFrames_cons]
  have e : rowFrames ent [p] [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] = portFrames ent p ms := by
    simp [rowFrames, portFrames_mul]
  rw [e] at hj
  rcases List.mem_append.mp hj with h | h
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

/-- **A cap keeps a state ranked**, when the two ends of every segment have opposite flags and equal ranks. -/
theorem rankInv_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x) (n : ℕ)
    (hl0 : (x.2.1.headD []).length = n) (hl1 : ((x.2.1.drop 1).headD []).length = n)
    (hle : (ent (p'.1, !p'.2)).length = n)
    (mE : ∀ i < n, (ent p').getD (n - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < n, rr p' (n - 1 - i) = rr (p'.1, !p'.2) i) :
    RankInv ent rd rankOf rr row (capNodeW segs e0 addr ent p' row x) ∧
      ∀ j ∈ rowFrames ent row (capNodeW segs e0 addr ent p' row x).2.1,
        j ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
  obtain ⟨hR, hnd, hmem, -⟩ := capPairs_ranked ent rd rankOf rr p' row x h n hl0 hl1 hle mE mR
  obtain ⟨hf, hnd0⟩ := h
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
  rw [hxm] at hnd0 hmem
  simp only [List.headD_cons, List.drop_one, List.tail_cons] at hmem
  rw [rowFrames_cons, rowFrames_cons] at hnd0
  have hd : ∀ j ∈ rowFrames ent row rest, some j ∉ enteringFrames (framePairs (capPairs ent p' x)) :=
    fun j hj hs => by
      rcases hmem j hs with h1 | h1
      · exact (List.nodup_append.mp hnd0).2.2 j h1 j (List.mem_append_right _ hj) rfl
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd0).2.1).2.2 j h1 j hj rfl
  obtain ⟨f1, f2⟩ := forall₂_capSubst ent rd rankOf rr _ hR hnd hrest hd
  have hm : (capNodeW segs e0 addr ent p' row x).2.1 =
      rest.map (List.map (capSubst (framePairs (capPairs ent p' x)))) := by
    show (x.2.1.drop 2).map (List.map _) = _
    rw [hxm, capSubst_framePairs _ (capPairs ent p' x) le_rfl hnd]
    rfl
  rw [RankInv, hm, f2, hxm, rowFrames_cons, rowFrames_cons]
  exact ⟨⟨f1, (List.nodup_append.mp (List.nodup_append.mp hnd0).2.1).2.1⟩,
    fun j hj => List.mem_append_right _ (List.mem_append_right _ hj)⟩

/-- **A rotation keeps a state ranked.** -/
theorem rankInv_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : RankInv ent rd rankOf rr (p :: row) x) :
    RankInv ent rd rankOf rr (row ++ [p]) (rotNodeW segs e0 addr p row x) := by
  obtain ⟨hf, hnd⟩ := h
  obtain ⟨ms, rest, hxm, hms, hrest⟩ : ∃ ms rest, x.2.1 = ms :: rest ∧ PortRank ent rd rankOf rr p ms ∧
      List.Forall₂ (PortRank ent rd rankOf rr) row rest := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hf; cases hf
    | cons ms rest => rw [h'] at hf; cases hf with | cons a b => exact ⟨ms, rest, rfl, a, b⟩
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] := by
    show x.2.1.tail ++ [(x.2.1.headD []).map _] = _
    rw [hxm]; rfl
  have hQ : AccTerm.frames (AccTerm.inv (rootTerm x.1 0)) = [] := frames_rootTerm x.1 0
  rw [RankInv, hmem]
  refine ⟨forall₂_append' hrest (.cons (fun i hi => ?_) .nil), ?_⟩
  · simp only [List.getElem_map]
    exact runRank_mul ent rd rankOf rr p i _ _ hQ (hms i (by simpa using hi))
  · rw [rowFrames_append ent hrest.length_eq]
    rw [hxm, rowFrames_cons] at hnd
    have e : rowFrames ent [p] [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] = portFrames ent p ms := by
      simp [rowFrames, portFrames_mul]
    rw [e]
    exact (List.perm_append_comm.nodup_iff).mp hnd

end Rank

end SymPlGH.Record.Direct
