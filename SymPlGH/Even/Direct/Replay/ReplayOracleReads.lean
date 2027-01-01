module

public import SymPlGH.Even.Direct.Replay.ReplayOracleRankLift

/-!
# The read runs along the elimination

See Section 14. A read run (an entering run whose strand starts at
its read) is one letter, its member is free of frames at its end, and an entry is carried at its letter
(`ReadsListed`). Rotations, tensor products and caps keep the read runs of a state listed (`readsListed_rotKW`,
`readsListed_tensor`, `readsListed_capNodeW`), so along the elimination of states with their read runs listed, the
pairs of runs that agree or start a strand at its read at every cap also carry their read entries
(`agreeAll_of_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The substitutions of a cap keep a term free of frames at its end. -/
theorem frameOf_capSubst_none : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n →
    ∀ c : AccTerm, frameOf c = none → frameOf (capSubst ps c) = none
  | _, [], _, c, h => by rw [capSubst_nil]; exact h
  | 0, _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, c, h => by
      rw [capSubst_cons, Function.comp_apply]
      refine frameOf_capSubst_none n _ (by simp at hl ⊢; omega) _ ?_
      unfold pairSubst
      rcases frameOf a with _ | ⟨P, j⟩
      · exact h
      · exact frameOf_subst_none j _ c h

section Reads

variable (P : DecoProgram) (segs : ℕ → List (ℕ × Bool)) (ent rd : ℕ × Bool → List Bool)

/-- **The read runs of a port are listed** with the carried entries `cs`: every entering read run of the port is one
letter, its member is free of frames at its end, and an entry is carried at its letter. -/
def RunsListed (cs : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)) (q : ℕ × Bool) (ms : List AccTerm) : Prop :=
  ∀ i < ms.length, (ent q).getD i false = true → (rd q).getD i false = true →
    P.len ((portSegsW segs q).getD i (0, false)).1 = 1 ∧ frameOf (ms.getD i .one) = none ∧
      ∃ t ∈ cs, t.2.1 = runLetterW segs q i

/-- **The read runs of a state are listed** (Lemma 14.34): those of every port of its row. -/
def ReadsListed (s : List (ℕ × Bool) × NodeW R) : Prop :=
  List.Forall₂ (RunsListed P segs ent rd s.2.2.2.2) s.1 s.2.2.1

/-- The read runs of a port stay listed with more entries, under a map of the members that keeps them free of frames
at their end. -/
theorem runsListed_mono {cs cs' : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)} (hc : ∀ t ∈ cs, ∃ t' ∈ cs', t'.2.1 = t.2.1)
    {f : AccTerm → AccTerm} (hf : ∀ a, frameOf a = none → frameOf (f a) = none) {q : ℕ × Bool} {ms : List AccTerm}
    (h : RunsListed P segs ent rd cs q ms) : RunsListed P segs ent rd cs' q (ms.map f) := by
  intro i hi he hr
  rw [List.length_map] at hi
  obtain ⟨h1, h2, t, ht, htc⟩ := h i hi he hr
  obtain ⟨t', ht', e⟩ := hc t ht
  have e1 : (ms.map f).getD i .one = f (ms.getD i .one) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
  rw [e1]
  exact ⟨h1, hf _ h2, t', ht', e.trans htc⟩

/-- Listed runs transfer to a carried list containing the same keys. -/
theorem runsListed_carried {cs cs' : List (AccTerm × (ℕ × ℕ × Bool) × ℕ)}
    (hc : ∀ t ∈ cs, ∃ t' ∈ cs', t'.2.1 = t.2.1) {q : ℕ × Bool} {ms : List AccTerm}
    (h : RunsListed P segs ent rd cs q ms) : RunsListed P segs ent rd cs' q ms := by
  have := runsListed_mono P segs ent rd hc (f := id) (fun _ h => h) h
  rwa [List.map_id] at this

variable (e0 : ℕ) (addr : ℕ → ℕ)

/-- **A rotation keeps the read runs listed.** -/
theorem readsListed_rotNodeW (p : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : ReadsListed P segs ent rd (p :: row, x)) :
    ReadsListed P segs ent rd (row ++ [p], rotNodeW segs e0 addr p row x) := by
  obtain ⟨ms, rest, hxm, hms, hrest⟩ : ∃ ms rest, x.2.1 = ms :: rest ∧
      RunsListed P segs ent rd x.2.2.2 p ms ∧ List.Forall₂ (RunsListed P segs ent rd x.2.2.2) row rest := by
    unfold ReadsListed at h
    cases h' : x.2.1 with
    | nil => rw [h'] at h; cases h
    | cons ms rest => rw [h'] at h; cases h with | cons a b => exact ⟨ms, rest, rfl, a, b⟩
  have hmem : (rotNodeW segs e0 addr p row x).2.1 = rest ++ [ms.map (AccTerm.mul (.inv (rootTerm x.1 0)))] := by
    show x.2.1.tail ++ [(x.2.1.headD []).map _] = _
    rw [hxm]; rfl
  show List.Forall₂ (RunsListed P segs ent rd x.2.2.2) (row ++ [p]) (rotNodeW segs e0 addr p row x).2.1
  rw [hmem]
  exact forall₂_append' hrest (.cons (runsListed_mono P segs ent rd (fun t ht => ⟨t, ht, rfl⟩)
    (fun a ha => by rw [frameOf_mul, ha]; rfl) hms) .nil)

/-- **Rotations keep the read runs listed.** -/
theorem readsListed_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), ReadsListed P segs ent rd s →
    ReadsListed P segs ent rd (rotKW segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => readsListed_rotKW k _ (readsListed_rotNodeW P segs ent rd e0 addr p row c h)

/-- **A tensor product keeps the read runs listed.** -/
theorem readsListed_tensor {x y : List (ℕ × Bool) × NodeW R} (hx : ReadsListed P segs ent rd x)
    (hy : ReadsListed P segs ent rd y) : ReadsListed P segs ent rd (x.1 ++ y.1, tensorW x.2 y.2) := by
  set v := (CExpr.varKinds x.2.1).length with hv
  have hc1 : ∀ t ∈ x.2.2.2.2, ∃ t' ∈ x.2.2.2.2 ++ shiftCarried v y.2.2.2.2, t'.2.1 = t.2.1 :=
    fun t ht => ⟨t, List.mem_append_left _ ht, rfl⟩
  have hc2 : ∀ t ∈ y.2.2.2.2, ∃ t' ∈ x.2.2.2.2 ++ shiftCarried v y.2.2.2.2, t'.2.1 = t.2.1 :=
    fun t ht => ⟨(AccTerm.shift v t.1, t.2.1, t.2.2 + v), List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩),
      rfl⟩
  have hf : ∀ a, frameOf a = none → frameOf (AccTerm.shift v a) = none := fun a ha => by
    rw [frameOf_shift, ha]; rfl
  show List.Forall₂ (RunsListed P segs ent rd (x.2.2.2.2 ++ shiftCarried v y.2.2.2.2)) (x.1 ++ y.1)
    (x.2.2.1 ++ y.2.2.1.map (List.map (AccTerm.shift v)))
  exact forall₂_append' (hx.imp fun _ _ h => runsListed_carried P segs ent rd hc1 h)
    (List.forall₂_map_right_iff.mpr (hy.imp fun _ _ h => runsListed_mono P segs ent rd hc2 hf h))

/-- **A cap keeps the read runs of the other ports listed.** -/
theorem readsListed_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : ReadsListed P segs ent rd ((p'.1, !p'.2) :: p' :: row, x)) :
    ReadsListed P segs ent rd (row, capNodeW segs e0 addr ent p' row x) := by
  obtain ⟨ms0, ms1, rest, hxm, hrest⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      List.Forall₂ (RunsListed P segs ent rd x.2.2.2) row rest := by
    unfold ReadsListed at h
    cases h' : x.2.1 with
    | nil => rw [h'] at h; cases h
    | cons a u =>
        cases u with
        | nil => rw [h'] at h; cases h with | cons _ b => cases b
        | cons a' rest =>
            rw [h'] at h
            cases h with | cons _ b => cases b with | cons _ b' => exact ⟨a, a', rest, rfl, b'⟩
  have hm : (capNodeW segs e0 addr ent p' row x).2.1 = rest.map (List.map (capF ent p' x)) := by
    show (x.2.1.drop 2).map (List.map (capF ent p' x)) = _
    rw [hxm]
    rfl
  have hc : ∀ t ∈ x.2.2.2, ∃ t' ∈ (x.2.2.2 ++ readEntries segs ent p' x).map (fun e => (capF ent p' x e.1, e.2)),
      t'.2.1 = t.2.1 := fun t ht => ⟨_, List.mem_map.mpr ⟨t, List.mem_append_left _ ht, rfl⟩, rfl⟩
  show List.Forall₂ (RunsListed P segs ent rd
      ((x.2.2.2 ++ readEntries segs ent p' x).map fun e => (capF ent p' x e.1, e.2))) row
    (capNodeW segs e0 addr ent p' row x).2.1
  rw [hm]
  exact List.forall₂_map_right_iff.mpr (hrest.imp fun _ _ h =>
    runsListed_mono P segs ent rd hc (frameOf_capSubst_none _ _ le_rfl) h)

/-- **Numbering the frames keeps the read runs listed.** -/
theorem readsListed_shiftFrame (b : ℕ) {s : List (ℕ × Bool) × NodeW R} (h : ReadsListed P segs ent rd s) :
    ReadsListed P segs ent rd (s.1, substW (AccTerm.shiftFrame b) s.2) := by
  have hc : ∀ t ∈ s.2.2.2.2, ∃ t' ∈ s.2.2.2.2.map (fun e => (AccTerm.shiftFrame b e.1, e.2)), t'.2.1 = t.2.1 :=
    fun t ht => ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩
  have hf : ∀ a, frameOf a = none → frameOf (AccTerm.shiftFrame b a) = none := fun a ha => by
    rw [frameOf_shiftFrame, ha]; rfl
  show List.Forall₂ (RunsListed P segs ent rd (s.2.2.2.2.map fun e => (AccTerm.shiftFrame b e.1, e.2))) s.1
    (s.2.2.1.map (List.map (AccTerm.shiftFrame b)))
  exact List.forall₂_map_right_iff.mpr (h.imp fun _ _ h' => runsListed_mono P segs ent rd hc hf h')

/-- **At a cap of a state with its read runs listed, the paired runs that agree in a group or start a strand at its
read carry their read entries** (Lemma 14.34): an entering run free of frames is a
read run, so it is one letter and its letter carries an entry, which the read entry of the pair repeats at the leaving
letter. -/
theorem capReadsG_of_capAgreeRG (G : Type) [Group G] {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R}
    (mE : ∀ i < (segs p'.1).length,
      (ent p').getD ((segs p'.1).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (hl : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row) x.2.1)
    (hL : ReadsListed P segs ent rd ((p'.1, !p'.2) :: p' :: row, x)) (h : CapAgreeRG ent rd G p' x) :
    CapReadsG G P segs ent p' x := by
  obtain ⟨ms0, ms1, rest, hxm, l0, l1⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (segs p'.1).length ∧ ms1.length = (segs p'.1).length := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hl; cases hl
    | cons a u =>
        cases u with
        | nil => rw [h'] at hl; cases hl with | cons _ b => cases b
        | cons a' rest =>
            rw [h'] at hl
            cases hl with | cons c1 b => cases b with | cons c2 _ => exact ⟨a, a', rest, rfl, c1, c2⟩
  have L01 : RunsListed P segs ent rd x.2.2.2 (p'.1, !p'.2) ms0 ∧ RunsListed P segs ent rd x.2.2.2 p' ms1 := by
    unfold ReadsListed at hL
    rw [hxm] at hL
    cases hL with | cons c1 b => cases b with | cons c2 _ => exact ⟨c1, c2⟩
  have h0 : x.2.1.headD [] = ms0 := by rw [hxm]; rfl
  have h1 : (x.2.1.drop 1).headD [] = ms1 := by rw [hxm]; rfl
  intro i hi
  have hi0 : i < ms0.length := by rw [← h0]; exact hi
  have hiS : i < (segs p'.1).length := by rw [← l0]; exact hi0
  have hread : (if (ent (p'.1, !p'.2)).getD i false then (rd (p'.1, !p'.2)).getD i false
      else (rd p').getD (((x.2.1.drop 1).headD []).length - 1 - i) false) = true →
      P.len ((portSegsW segs (p'.1, !p'.2)).getD i (0, false)).1 = 1 ∧ (readEntry segs ent p' x i).isSome := by
    intro hr
    rw [h1] at hr
    cases hent : (ent (p'.1, !p'.2)).getD i false
    · rw [hent] at hr
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      have hj : ms1.length - 1 - i < ms1.length := by omega
      have he1 : (ent p').getD (ms1.length - 1 - i) false = true := by
        rw [l1, mE i hiS, hent]; rfl
      obtain ⟨hlen, hfr, t, ht, htc⟩ := L01.2 _ hj he1 hr
      have hrev : ms1.reverse.getD i .one = ms1.getD (ms1.length - 1 - i) .one := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega), List.getElem_reverse,
          List.getD_eq_getElem _ _ (by omega)]
      refine ⟨?_, ?_⟩
      · rw [portSegsW_pair segs p' hiS]
        rw [l1] at hlen
        exact hlen
      · simp only [readEntry, hent, Bool.false_eq_true, ↓reduceIte, h0, h1, hrev, hfr, Option.isNone_none,
          Option.isSome_map, List.find?_isSome]
        exact ⟨t, ht, beq_iff_eq.mpr htc⟩
    · rw [hent] at hr
      simp only [↓reduceIte] at hr
      obtain ⟨hlen, hfr, t, ht, htc⟩ := L01.1 i hi0 hent hr
      refine ⟨hlen, ?_⟩
      simp only [readEntry, hent, ↓reduceIte, h0, hfr, Option.isNone_none, Option.isSome_map, List.find?_isSome]
      exact ⟨t, ht, beq_iff_eq.mpr htc⟩
  obtain ⟨hag, hfree⟩ := h.2 i hi
  refine ⟨fun hs => (hread (hfree (frameOf_of_readEntry segs ent hs))).1, ?_⟩
  rcases hag with hag | hr
  · exact Or.inl hag
  · exact Or.inr (hread hr).2

/-- **At a cap of a state with its read runs listed, the paired runs that agree or start a strand at its read carry
their read entries** (`capReadsG_of_capAgreeRG` in the slot permutations). -/
theorem capAgreeE_of_capAgreeR {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R}
    (mE : ∀ i < (segs p'.1).length,
      (ent p').getD ((segs p'.1).length - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (hl : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row) x.2.1)
    (hL : ReadsListed P segs ent rd ((p'.1, !p'.2) :: p' :: row, x)) (h : CapAgreeR ent rd p' x) :
    CapAgreeE P segs ent rd p' x :=
  ⟨h, capReadsG_of_capAgreeRG P segs ent rd R.Perms mE hl hL h⟩

variable (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)

include mE in
/-- **At the cap of a fusion of states with their read runs listed**, the paired runs that agree or start a strand at
its read carry their read entries, and the fused state has its read runs listed. -/
theorem reads_fuse (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (lx : Lens segs x) (ly : Lens segs y) (rx : ReadsListed P segs ent rd x) (ry : ReadsListed P segs ent rd y)
    (hag : CapAgreeR ent rd (e, !b) (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)).2) :
    CapAgreeE P segs ent rd (e, !b) (rotKW segs e0 addr
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)).2 ∧
      Lens segs (fuseNodesW segs e0 addr ent e b x y) ∧
      ReadsListed P segs ent rd (fuseNodesW segs e0 addr ent e b x y) := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
  have lt : Lens segs t := lens_rotKW segs e0 addr _ _
    (lens_tensor segs (lens_rotKW segs e0 addr _ x lx) (lens_rotKW segs e0 addr _ y ly))
  have rt : ReadsListed P segs ent rd t := readsListed_rotKW P segs ent rd e0 addr _ _
    (readsListed_tensor P segs ent rd (readsListed_rotKW P segs ent rd e0 addr _ x rx)
      (readsListed_rotKW P segs ent rd e0 addr _ y ry))
  have hrow : t.1 = (e, b) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row hex hey]
    rfl
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not]; exact hrow
  have lt' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
      (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2) t.2.2.1 := by
    have := lt
    unfold Lens at this
    rwa [hrow'] at this
  have rt' : ReadsListed P segs ent rd (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2, t.2) := by
    have := rt
    unfold ReadsListed at this ⊢
    rwa [hrow'] at this
  exact ⟨capAgreeE_of_capAgreeR P segs ent rd (fun i hi => mE e (!b) i hi) lt' rt' hag,
    lens_capNodeW ent segs e0 addr (e, !b) (t.1.drop 2) t.2 lt',
    readsListed_capNodeW P segs ent rd e0 addr (e, !b) (t.1.drop 2) t.2 rt'⟩

include mE in
/-- **At the cap of a loop of a state with its read runs listed**, the paired runs that agree or start a strand at its
read carry their read entries, and the capped state has its read runs listed. -/
theorem reads_capLoop (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (lx : Lens segs x) (rx : ReadsListed P segs ent rd x)
    (hag : CapAgreeR ent rd (e, !b) (rotKW segs e0 addr (x.1.idxOf (e, b)) x).2) :
    CapAgreeE P segs ent rd (e, !b) (rotKW segs e0 addr (x.1.idxOf (e, b)) x).2 ∧
      Lens segs (capLoopW segs e0 addr ent e b x) ∧ ReadsListed P segs ent rd (capLoopW segs e0 addr ent e b x) := by
  set t := rotKW segs e0 addr (x.1.idxOf (e, b)) x with ht
  have lt : Lens segs t := lens_rotKW segs e0 addr _ _ lx
  have rt : ReadsListed P segs ent rd t := readsListed_rotKW P segs ent rd e0 addr _ _ rx
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKW_fst, hadj, Bool.not_not]
    rfl
  have lt' : List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
      (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2) t.2.2.1 := by
    have := lt
    unfold Lens at this
    rwa [hrow'] at this
  have rt' : ReadsListed P segs ent rd (((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2, t.2) := by
    have := rt
    unfold ReadsListed at this ⊢
    rwa [hrow'] at this
  exact ⟨capAgreeE_of_capAgreeR P segs ent rd (fun i hi => mE e (!b) i hi) lt' rt' hag,
    lens_capNodeW ent segs e0 addr (e, !b) (t.1.drop 2) t.2 lt',
    readsListed_capNodeW P segs ent rd e0 addr (e, !b) (t.1.drop 2) t.2 rt'⟩

include mE in
/-- **One step of the elimination of states with their read runs listed** carries the read entries at its cap, and
keeps the read runs listed. -/
theorem reads_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R))
    (h : ∀ n ∈ nodes, Lens segs n ∧ ReadsListed P segs ent rd n) (hag : AgreeStepR segs e0 addr ent rd nodes) :
    AgreeStep P segs e0 addr ent rd nodes ∧
      ∀ n ∈ elimStepW segs e0 addr ent nodes, Lens segs n ∧ ReadsListed P segs ent rd n := by
  unfold AgreeStepR at hag
  unfold AgreeStep elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · simp only [hf] at hag ⊢
    rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact ⟨trivial, h⟩
    · simp only [hc] at hag ⊢
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hx := h x (perm.symm.subset List.mem_cons_self)
      obtain ⟨ag, lz, rz⟩ := reads_capLoop P segs ent rd e0 addr mE p.1 p.2 hR' hx.1 hx.2 hag
      refine ⟨ag, fun n hn => ?_⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact ⟨lz, rz⟩
      · exact h n (perm.symm.subset (List.mem_cons_of_mem _ hn))
  · simp only [hf] at hag ⊢
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hx := h x (perm.symm.subset List.mem_cons_self)
    have hy := h y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨ag, lz, rz⟩ := reads_fuse P segs ent rd e0 addr mE p.1 p.2 hp hq hx.1 hy.1 hx.2 hy.2 hag
    refine ⟨ag, fun n hn => ?_⟩
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨lz, rz⟩
    · exact h n (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)))

variable (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)

/-- **A state ready for its cap** (Lemma 14.34): ranked, with the run counts of the segments and its read
runs listed, at a row beginning with the two capped ports. -/
def CapReady (p' : ℕ × Bool) (x : NodeW R) : Prop :=
  ∃ row : List (ℕ × Bool), RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x ∧
    List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row) x.2.1 ∧
    ReadsListed P segs ent rd ((p'.1, !p'.2) :: p' :: row, x)

variable (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include mE mR entLen in
/-- **At a state ready for its cap the paired runs agree in every group, or carry their read entries.** -/
theorem capReady_agree (G : Type) [Group G] {p' : ℕ × Bool} {x : NodeW R}
    (h : CapReady P segs ent rd rankOf rr p' x) :
    CapAgreeRG ent rd G p' x ∧ CapReadsG G P segs ent p' x := by
  obtain ⟨e, b⟩ := p'
  obtain ⟨row, rk, hl, hL⟩ := h
  have ag := (capAgreeRG_of_rankInv ent rd rankOf rr segs 0 (fun _ => 0) mE mR entLen G rk hl).1
  exact ⟨ag, capReadsG_of_capAgreeRG P segs ent rd G (mE e b) hl hL ag⟩

/-- **The state at the cap of a fusion of ranked states with their read runs listed and disjoint entering frames is
ready for its cap.** -/
theorem capReady_fuse (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1)
    (hey : (e, !b) ∈ y.1) (lx : Lens segs x) (ly : Lens segs y) (rx : RankInv ent rd rankOf rr x.1 x.2)
    (ry : RankInv ent rd rankOf rr y.1 y.2) (qx : ReadsListed P segs ent rd x) (qy : ReadsListed P segs ent rd y)
    (dj : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1) :
    CapReady P segs ent rd rankOf rr (e, !b)
      (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
        ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
          tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)).2 := by
  obtain ⟨hrow', rt1, lt, -⟩ := rankCap_fuse ent rd rankOf rr segs e0 addr e b hex hey lx ly rx ry dj
  have qt : ReadsListed P segs ent rd (fuseCapW segs e0 addr e b x y) := readsListed_rotKW P segs ent rd e0 addr _ _
    (readsListed_tensor P segs ent rd (readsListed_rotKW P segs ent rd e0 addr _ x qx)
      (readsListed_rotKW P segs ent rd e0 addr _ y qy))
  unfold ReadsListed at qt
  rw [hrow'] at qt
  exact ⟨_, rt1, lt, qt⟩

/-- **The state at the cap of a loop of a ranked state with its read runs listed is ready for its cap.** -/
theorem capReady_loop (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (lx : Lens segs x) (rx : RankInv ent rd rankOf rr x.1 x.2) (qx : ReadsListed P segs ent rd x) :
    CapReady P segs ent rd rankOf rr (e, !b) (rotKW segs e0 addr (x.1.idxOf (e, b)) x).2 := by
  obtain ⟨hrow', rt1, lt, -⟩ := rankCap_loop ent rd rankOf rr segs e0 addr e b hadj lx rx
  have qt : ReadsListed P segs ent rd (loopCapW segs e0 addr e b x) := readsListed_rotKW P segs ent rd e0 addr _ _ qx
  unfold ReadsListed at qt
  rw [hrow'] at qt
  exact ⟨_, rt1, lt, qt⟩

end Reads

end SymPlGH.Record.Direct
