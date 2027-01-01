module

public import SymPlGH.Even.Direct.Replay.ReplayOracleRank

/-!
# The paired runs agree at every cap of the elimination

See Section 14. Rotations keep the states ranked (`rank_rotKW`); at the cap of a
fusion or of a loop of ranked states with distinct entering frames the paired runs agree (`agree_fuse`,
`agree_capLoop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section RankLift

variable (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **Rotations keep a state ranked**, with the same entering frames. -/
theorem rank_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), s.1.length = s.2.2.1.length →
    RankInv ent rd rankOf rr s.1 s.2 →
    RankInv ent rd rankOf rr (rotKW segs e0 addr k s).1 (rotKW segs e0 addr k s).2 ∧
      (rotKW segs e0 addr k s).1.length = (rotKW segs e0 addr k s).2.2.1.length ∧
      ∀ j ∈ rowFrames ent (rotKW segs e0 addr k s).1 (rotKW segs e0 addr k s).2.2.1, j ∈ rowFrames ent s.1 s.2.2.1
  | 0, _, hl, h => ⟨h, hl, fun _ hj => hj⟩
  | _ + 1, ([], c), hl, h => ⟨h, hl, fun _ hj => hj⟩
  | k + 1, (p :: row, c), hl, h => by
      have hl' : (row ++ [p]).length = (rotNodeW segs e0 addr p row c).2.1.length := by
        show (row ++ [p]).length = (c.2.1.tail ++ [_]).length
        simp only [List.length_append, List.length_tail, List.length_singleton] at hl ⊢
        simp only [List.length_cons] at hl
        omega
      obtain ⟨r1, r2, r3⟩ := rank_rotKW k (row ++ [p], rotNodeW segs e0 addr p row c) hl'
        (rankInv_rotNodeW ent rd rankOf rr segs e0 addr p row c h)
      exact ⟨r1, r2, fun j hj => rowFrames_rotNodeW ent segs e0 addr p row c (by simpa using hl) j (r3 j hj)⟩

/-- The run counts of the ports of a state. -/
def Lens (s : List (ℕ × Bool) × NodeW R) : Prop :=
  List.Forall₂ (fun q ms => ms.length = (segs q.1).length) s.1 s.2.2.1

/-- Iterated rotation keeps the member lengths matching the segments. -/
theorem lens_rotKW : ∀ (k : ℕ) (s : List (ℕ × Bool) × NodeW R), Lens segs s → Lens segs (rotKW segs e0 addr k s)
  | 0, _, h => h
  | _ + 1, ([], _), h => h
  | k + 1, (p :: row, c), h => by
      refine lens_rotKW k _ ?_
      obtain ⟨ms, rest, hxm⟩ : ∃ ms rest, c.2.1 = ms :: rest := by
        cases h' : c.2.1 with
        | nil => unfold Lens at h; rw [h'] at h; cases h
        | cons ms rest => exact ⟨ms, rest, rfl⟩
      unfold Lens at h ⊢
      show List.Forall₂ _ (row ++ [p]) (c.2.1.tail ++ [(c.2.1.headD []).map _])
      rw [hxm] at h ⊢
      cases h with
      | cons a b => exact forall₂_append' b (.cons (by simpa using a) .nil)

/-- The tensor keeps the member lengths matching the segments. -/
theorem lens_tensor {x y : List (ℕ × Bool) × NodeW R} (hx : Lens segs x) (hy : Lens segs y) :
    Lens segs (x.1 ++ y.1, tensorW x.2 y.2) :=
  forall₂_append' hx (forall₂_map_runs segs _ hy)

/-- Capping keeps the member lengths matching the segments. -/
theorem lens_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row) x.2.1) :
    Lens segs (row, capNodeW segs e0 addr ent p' row x) := by
  unfold Lens
  show List.Forall₂ _ row ((x.2.1.drop 2).map (List.map _))
  cases h' : x.2.1 with
  | nil => rw [h'] at h; cases h
  | cons a t =>
      cases t with
      | nil => rw [h'] at h; cases h with | cons _ b => cases b
      | cons a' rest =>
          rw [h'] at h
          cases h with | cons _ b => cases b with | cons _ b' => exact forall₂_map_runs segs _ b'

/-- The row frames of a tensor are the row frames of its two nodes. -/
theorem rowFrames_tensor {x y : List (ℕ × Bool) × NodeW R} (hx : x.1.length = x.2.2.1.length) :
    rowFrames ent (x.1 ++ y.1) (tensorW x.2 y.2).2.1 = rowFrames ent x.1 x.2.2.1 ++ rowFrames ent y.1 y.2.2.1 := by
  show rowFrames ent (x.1 ++ y.1) (x.2.2.1 ++ y.2.2.1.map (List.map (AccTerm.shift _))) = _
  rw [rowFrames_append ent hx, rowFrames_shift]

variable (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

/-- **The state at the cap of a fusion**: the two states rotated to the ribbon, the second after the first, rotated
to the two capped ports. -/
abbrev fuseCapW (e : ℕ) (b : Bool) (x y : List (ℕ × Bool) × NodeW R) : List (ℕ × Bool) × NodeW R :=
  rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
    ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
      tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)

/-- **The state at the cap of a loop**: the state rotated to the two capped ports. -/
abbrev loopCapW (e : ℕ) (b : Bool) (x : List (ℕ × Bool) × NodeW R) : List (ℕ × Bool) × NodeW R :=
  rotKW segs e0 addr (x.1.idxOf (e, b)) x

/-- **The state at the cap of a fusion begins with the two capped ports**, with the run counts of the segments
when the two states have them. -/
theorem lensCap_fuse (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (lx : Lens segs x) (ly : Lens segs y) :
    (fuseCapW segs e0 addr e b x y).1 =
        ((e, !b).1, !(e, !b).2) :: (e, !b) :: (fuseCapW segs e0 addr e b x y).1.drop 2 ∧
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
        (((e, !b).1, !(e, !b).2) :: (e, !b) :: (fuseCapW segs e0 addr e b x y).1.drop 2)
        (fuseCapW segs e0 addr e b x y).2.2.1 := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
  have lt : Lens segs t := lens_rotKW segs e0 addr _ _
    (lens_tensor segs (lens_rotKW segs e0 addr _ x lx) (lens_rotKW segs e0 addr _ y ly))
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [Bool.not_not, ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row hex hey]
    rfl
  unfold Lens at lt
  rw [hrow'] at lt
  exact ⟨hrow', lt⟩

/-- **The state at the cap of a loop begins with the two capped ports**, with the run counts of the segments when the
state has them. -/
theorem lensCap_loop (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest) (lx : Lens segs x) :
    (loopCapW segs e0 addr e b x).1 =
        ((e, !b).1, !(e, !b).2) :: (e, !b) :: (loopCapW segs e0 addr e b x).1.drop 2 ∧
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
        (((e, !b).1, !(e, !b).2) :: (e, !b) :: (loopCapW segs e0 addr e b x).1.drop 2)
        (loopCapW segs e0 addr e b x).2.2.1 := by
  set t := rotKW segs e0 addr (x.1.idxOf (e, b)) x with ht
  have lt : Lens segs t := lens_rotKW segs e0 addr _ _ lx
  have hrow' : t.1 = ((e, !b).1, !(e, !b).2) :: (e, !b) :: t.1.drop 2 := by
    rw [ht, rotKW_fst, hadj, Bool.not_not]
    rfl
  unfold Lens at lt
  rw [hrow'] at lt
  exact ⟨hrow', lt⟩

/-- **The state at the cap of a fusion of ranked states with disjoint entering frames is ranked**
(Lemmas 14.23 and 14.34), at the row of the two capped ports followed by the rest, with the run counts of the segments,
its entering frames among those of the two states. -/
theorem rankCap_fuse (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (lx : Lens segs x) (ly : Lens segs y) (rx : RankInv ent rd rankOf rr x.1 x.2)
    (ry : RankInv ent rd rankOf rr y.1 y.2)
    (dj : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1) :
    (fuseCapW segs e0 addr e b x y).1 =
        ((e, !b).1, !(e, !b).2) :: (e, !b) :: (fuseCapW segs e0 addr e b x y).1.drop 2 ∧
      RankInv ent rd rankOf rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: (fuseCapW segs e0 addr e b x y).1.drop 2)
        (fuseCapW segs e0 addr e b x y).2 ∧
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
        (((e, !b).1, !(e, !b).2) :: (e, !b) :: (fuseCapW segs e0 addr e b x y).1.drop 2)
        (fuseCapW segs e0 addr e b x y).2.2.1 ∧
      ∀ j ∈ rowFrames ent (fuseCapW segs e0 addr e b x y).1 (fuseCapW segs e0 addr e b x y).2.2.1,
        j ∈ rowFrames ent x.1 x.2.2.1 ∨ j ∈ rowFrames ent y.1 y.2.2.1 := by
  set x' := rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x with hx'
  set y' := rotKW segs e0 addr (y.1.idxOf (e,!b)) y with hy'
  set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
  obtain ⟨rx1, rx2, rx3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ x lx.length_eq rx
  obtain ⟨ry1, -, ry3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ y ly.length_eq ry
  have lt0 : (x'.1 ++ y'.1).length = (tensorW x'.2 y'.2).2.1.length :=
    (lens_tensor segs (lens_rotKW segs e0 addr _ x lx) (lens_rotKW segs e0 addr _ y ly)).length_eq
  have rt0 : RankInv ent rd rankOf rr (x'.1 ++ y'.1) (tensorW x'.2 y'.2) :=
    rankInv_tensorW ent rd rankOf rr rx1 ry1 fun a ha hb => dj a (rx3 a ha) (ry3 a hb)
  obtain ⟨rt1, -, rt3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr (x'.1.length - 1)
    (x'.1 ++ y'.1, tensorW x'.2 y'.2) lt0 rt0
  obtain ⟨hrow', lt⟩ := lensCap_fuse segs e0 addr e b hex hey lx ly
  have hfr : ∀ j ∈ rowFrames ent t.1 t.2.2.1, j ∈ rowFrames ent x.1 x.2.2.1 ∨ j ∈ rowFrames ent y.1 y.2.2.1 := by
    intro j hj
    have h2 := rt3 j hj
    rw [rowFrames_tensor ent rx2] at h2
    rcases List.mem_append.mp h2 with h | h
    · exact Or.inl (rx3 j h)
    · exact Or.inr (ry3 j h)
  rw [hrow'] at rt1
  exact ⟨hrow', rt1, lt, hfr⟩

/-- **The state at the cap of a loop of a ranked state is ranked**, at the row of the two capped ports followed by the
rest, with the run counts of the segments, its entering frames among those of the state. -/
theorem rankCap_loop (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (lx : Lens segs x) (rx : RankInv ent rd rankOf rr x.1 x.2) :
    (loopCapW segs e0 addr e b x).1 =
        ((e, !b).1, !(e, !b).2) :: (e, !b) :: (loopCapW segs e0 addr e b x).1.drop 2 ∧
      RankInv ent rd rankOf rr (((e, !b).1, !(e, !b).2) :: (e, !b) :: (loopCapW segs e0 addr e b x).1.drop 2)
        (loopCapW segs e0 addr e b x).2 ∧
      List.Forall₂ (fun q ms => ms.length = (segs q.1).length)
        (((e, !b).1, !(e, !b).2) :: (e, !b) :: (loopCapW segs e0 addr e b x).1.drop 2)
        (loopCapW segs e0 addr e b x).2.2.1 ∧
      ∀ j ∈ rowFrames ent (loopCapW segs e0 addr e b x).1 (loopCapW segs e0 addr e b x).2.2.1,
        j ∈ rowFrames ent x.1 x.2.2.1 := by
  set t := rotKW segs e0 addr (x.1.idxOf (e, b)) x with ht
  obtain ⟨rt1, -, rt3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ x lx.length_eq rx
  obtain ⟨hrow', lt⟩ := lensCap_loop segs e0 addr e b hadj lx
  rw [hrow'] at rt1
  exact ⟨hrow', rt1, lt, rt3⟩

include mE mR entLen in
/-- **At a ranked state with the run counts of the segments, at a row beginning with the two capped ports, the paired
runs agree in every group or start a strand at their read** (Lemma 14.34), and the capped state is ranked,
its entering frames among those of the state. -/
theorem capAgreeRG_of_rankInv (G : Type) [Group G] {p' : ℕ × Bool} {row : List (ℕ × Bool)} {x : NodeW R}
    (rk : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x)
    (hl : List.Forall₂ (fun q ms => ms.length = (segs q.1).length) ((p'.1, !p'.2) :: p' :: row) x.2.1) :
    CapAgreeRG ent rd G p' x ∧ RankInv ent rd rankOf rr row (capNodeW segs e0 addr ent p' row x) ∧
      ∀ j ∈ rowFrames ent row (capNodeW segs e0 addr ent p' row x).2.1,
        j ∈ rowFrames ent ((p'.1, !p'.2) :: p' :: row) x.2.1 := by
  obtain ⟨e, b⟩ := p'
  obtain ⟨ms0, ms1, rest, hxm, l0, l1⟩ : ∃ ms0 ms1 rest, x.2.1 = ms0 :: ms1 :: rest ∧
      ms0.length = (segs e).length ∧ ms1.length = (segs e).length := by
    cases h' : x.2.1 with
    | nil => rw [h'] at hl; cases hl
    | cons a u =>
        cases u with
        | nil => rw [h'] at hl; cases hl with | cons _ c => cases c
        | cons a' rest =>
            rw [h'] at hl
            cases hl with | cons c1 c => cases c with | cons c2 _ => exact ⟨a, a', rest, rfl, c1, c2⟩
  have hl0 : (x.2.1.headD []).length = (segs e).length := by rw [hxm]; exact l0
  have hl1 : ((x.2.1.drop 1).headD []).length = (segs e).length := by rw [hxm]; exact l1
  have hle : (ent (e, !b)).length = (segs e).length := entLen _
  obtain ⟨hR, hnd, -, hrd⟩ := capPairs_ranked ent rd rankOf rr (e, b) row x rk (segs e).length hl0 hl1 hle
    (mE e b) (mR e b)
  obtain ⟨rc, rcf⟩ := rankInv_capNodeW ent rd rankOf rr segs e0 addr (e, b) row x rk (segs e).length hl0 hl1 hle
    (mE e b) (mR e b)
  exact ⟨capAgreeRG_of_ranked G ent rd (e, b) x rankOf (by rw [hle, hl0]) (by rw [hl0, hl1]) hR hnd hrd, rc, rcf⟩

include mE mR entLen in
/-- **At the cap of a fusion of ranked states with disjoint entering frames the paired runs agree**, and the fused
state is ranked, its entering frames among those of the two states. -/
theorem agree_fuse (e : ℕ) (b : Bool) {x y : List (ℕ × Bool) × NodeW R} (hex : (e, b) ∈ x.1) (hey : (e, !b) ∈ y.1)
    (lx : Lens segs x) (ly : Lens segs y) (rx : RankInv ent rd rankOf rr x.1 x.2)
    (ry : RankInv ent rd rankOf rr y.1 y.2)
    (dj : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1) (G : Type := R.Perms) [Group G] :
    CapAgreeRG ent rd G (e, !b) (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)).2 ∧
      Lens segs (fuseNodesW segs e0 addr ent e b x y) ∧
      RankInv ent rd rankOf rr (fuseNodesW segs e0 addr ent e b x y).1 (fuseNodesW segs e0 addr ent e b x y).2 ∧
      ∀ j ∈ rowFrames ent (fuseNodesW segs e0 addr ent e b x y).1 (fuseNodesW segs e0 addr ent e b x y).2.2.1,
        j ∈ rowFrames ent x.1 x.2.2.1 ∨ j ∈ rowFrames ent y.1 y.2.2.1 := by
  obtain ⟨hrow', rt1, lt, hfr⟩ := rankCap_fuse ent rd rankOf rr segs e0 addr e b hex hey lx ly rx ry dj
  set t := (rotKW segs e0 addr ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1.length - 1)
      ((rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).1 ++ (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).1,
        tensorW (rotKW segs e0 addr (x.1.idxOf (e,b) + 1) x).2 (rotKW segs e0 addr (y.1.idxOf (e,!b)) y).2)) with ht
  obtain ⟨ag, rc, rcf⟩ := capAgreeRG_of_rankInv ent rd rankOf rr segs e0 addr mE mR entLen G rt1 lt
  refine ⟨ag, lens_capNodeW ent segs e0 addr (e, !b) (t.1.drop 2) t.2 lt, rc, fun j hj => ?_⟩
  have h1 := rcf j hj
  rw [← hrow'] at h1
  exact hfr j h1

include mE mR entLen in
/-- **At the cap of a loop of a ranked state the paired runs agree**, and the capped state is ranked. -/
theorem agree_capLoop (e : ℕ) (b : Bool) {x : List (ℕ × Bool) × NodeW R} {rest : List (ℕ × Bool)}
    (hadj : x.1.rotate (x.1.idxOf (e, b)) = (e, b) :: (e, !b) :: rest)
    (lx : Lens segs x) (rx : RankInv ent rd rankOf rr x.1 x.2) (G : Type := R.Perms) [Group G] :
    CapAgreeRG ent rd G (e, !b) (rotKW segs e0 addr (x.1.idxOf (e, b)) x).2 ∧
      Lens segs (capLoopW segs e0 addr ent e b x) ∧
      RankInv ent rd rankOf rr (capLoopW segs e0 addr ent e b x).1 (capLoopW segs e0 addr ent e b x).2 ∧
      ∀ j ∈ rowFrames ent (capLoopW segs e0 addr ent e b x).1 (capLoopW segs e0 addr ent e b x).2.2.1,
        j ∈ rowFrames ent x.1 x.2.2.1 := by
  obtain ⟨hrow', rt1, lt, hfr⟩ := rankCap_loop ent rd rankOf rr segs e0 addr e b hadj lx rx
  set t := (rotKW segs e0 addr (x.1.idxOf (e, b)) x) with ht
  obtain ⟨ag, rc, rcf⟩ := capAgreeRG_of_rankInv ent rd rankOf rr segs e0 addr mE mR entLen G rt1 lt
  refine ⟨ag, lens_capNodeW ent segs e0 addr (e, !b) (t.1.drop 2) t.2 lt, rc, fun j hj => ?_⟩
  have h1 := rcf j hj
  rw [← hrow'] at h1
  exact hfr j h1


/-- Shifting the frames of a term shifts its frames. -/
theorem frames_shiftFrame (b : ℕ) : ∀ a : AccTerm,
    AccTerm.frames (AccTerm.shiftFrame b a) = (AccTerm.frames a).map (· + b)
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul a c => by simp [AccTerm.shiftFrame, AccTerm.frames, frames_shiftFrame b a, frames_shiftFrame b c]
  | .inv a => by simp [AccTerm.shiftFrame, AccTerm.frames, frames_shiftFrame b a]

/-- The frame of a frame-shifted term is the shifted frame. -/
theorem frameOf_shiftFrame (b : ℕ) : ∀ a : AccTerm,
    frameOf (AccTerm.shiftFrame b a) = (frameOf a).map fun r => (AccTerm.shiftFrame b r.1, r.2 + b)
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul P a => by
      simp only [AccTerm.shiftFrame, frameOf, frameOf_shiftFrame b a, Option.map_map]
      rfl
  | .inv _ => rfl

/-- Shifting the frames of the members shifts the port frames. -/
theorem portFrames_shiftFrame (q : ℕ × Bool) (ms : List AccTerm) (b : ℕ) :
    portFrames ent q (ms.map (AccTerm.shiftFrame b)) = (portFrames ent q ms).map (· + b) := by
  unfold portFrames
  rw [List.length_map, List.map_filterMap]
  refine List.filterMap_congr rfl fun i hi => ?_
  have hi' : i < ms.length := List.mem_range.mp hi
  by_cases he : (ent q).getD i false = true
  · simp only [he, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some, frameOf_shiftFrame, Option.map_map, Function.comp_def]
  · simp only [List.getD_eq_getElem?_getD] at he
    simp [he]

/-- **Numbering the frames of a ranked node after `b` keeps it ranked**, under a global rank that reads the node's
rank after `b`. -/
theorem rankInv_shiftFrame (rankL rankG : ℕ → ℕ) (b cnt : ℕ) (hrk : ∀ j < cnt, rankG (j + b) = rankL j)
    {row : List (ℕ × Bool)} {x : NodeW R} (h : RankInv ent rd rankL rr row x)
    (hb : ∀ ms ∈ x.2.1, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f < cnt) :
    RankInv ent rd rankG rr row (substW (AccTerm.shiftFrame b) x) ∧
      rowFrames ent row (substW (AccTerm.shiftFrame b) x).2.1 = (rowFrames ent row x.2.1).map (· + b) := by
  obtain ⟨hf, hnd⟩ := h
  have hrow : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      rowFrames ent row (mss.map (List.map (AccTerm.shiftFrame b))) = (rowFrames ent row mss).map (· + b) := by
    intro row mss
    induction row generalizing mss with
    | nil => rfl
    | cons q row ih =>
        cases mss with
        | nil => rfl
        | cons ms mss =>
            rw [List.map_cons, rowFrames_cons, rowFrames_cons, portFrames_shiftFrame, ih, List.map_append]
  have hall : ∀ (row : List (ℕ × Bool)) (mss : List (List AccTerm)),
      (∀ ms ∈ mss, ∀ m ∈ ms, ∀ f ∈ AccTerm.frames m, f < cnt) →
      List.Forall₂ (PortRank ent rd rankL rr) row mss →
      List.Forall₂ (PortRank ent rd rankG rr) row (mss.map (List.map (AccTerm.shiftFrame b))) := by
    intro row mss hbd h2
    induction h2 with
    | nil => exact .nil
    | cons hq _ ih =>
        refine .cons (fun i hi => ?_) (ih fun ms hms => hbd ms (List.mem_cons_of_mem _ hms))
        rw [List.length_map] at hi
        simp only [List.getElem_map]
        have hm := hbd _ List.mem_cons_self _ (List.getElem_mem hi)
        refine ⟨fun he => ?_, fun he f hf' => ?_⟩
        · rcases (hq i hi).1 he with ⟨P, j, hfm, hP, hj⟩ | ⟨hfree, hr⟩
          · have hjc : j < cnt := hm j (by rw [(frameOf_spec _ P j hfm).2]; simp)
            exact Or.inl ⟨AccTerm.shiftFrame b P, j + b, by rw [frameOf_shiftFrame, hfm]; rfl,
              by rw [frames_shiftFrame, hP]; rfl, by rw [hrk j hjc, hj]⟩
          · exact Or.inr ⟨by rw [frames_shiftFrame, hfree]; rfl, hr⟩
        · rw [frames_shiftFrame] at hf'
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
          rw [hrk g (hm g hg)]
          exact (hq i hi).2 he g hg
  refine ⟨⟨hall row x.2.1 hb hf, ?_⟩, hrow row x.2.1⟩
  show (rowFrames ent row (x.2.1.map (List.map (AccTerm.shiftFrame b)))).Nodup
  rw [hrow]
  exact hnd.map fun a c e => by simpa using e

/-- The entering frames of all nodes. -/
def allFrames (nodes : List (List (ℕ × Bool) × NodeW R)) : List ℕ := nodes.flatMap fun s => rowFrames ent s.1 s.2.2.1

/-- **The nodes of the elimination are ranked**, with distinct entering frames over all nodes. -/
def NInv (nodes : List (List (ℕ × Bool) × NodeW R)) : Prop :=
  (∀ s ∈ nodes, Lens segs s ∧ RankInv ent rd rankOf rr s.1 s.2) ∧ (allFrames ent nodes).Nodup

include mE mR entLen in
/-- **One step of the elimination of ranked nodes agrees at its cap and keeps the nodes ranked.** -/
theorem nInv_elimStepW (nodes : List (List (ℕ × Bool) × NodeW R)) (h : NInv ent rd rankOf rr segs nodes)
    (G : Type := R.Perms) [Group G] :
    AgreeStepR segs e0 addr ent rd nodes G ∧ NInv ent rd rankOf rr segs (elimStepW segs e0 addr ent nodes) := by
  obtain ⟨hn, hnd⟩ := h
  unfold AgreeStepR elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact ⟨trivial, hn, hnd⟩
    · obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hx := hn x (perm.symm.subset List.mem_cons_self)
      obtain ⟨ag, lz, rz, fz⟩ := agree_capLoop ent rd rankOf rr segs e0 addr mE mR entLen p.1 p.2 hR' hx.1 hx.2 G
      have hnd' : (allFrames ent (x :: rest)).Nodup := by
        have := (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1)
          perm).nodup_iff.mp hnd
        exact this
      simp only [allFrames, List.flatMap_cons] at hnd'
      refine ⟨ag, fun s hs => ?_, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨lz, rz⟩
        · exact hn s (perm.symm.subset (List.mem_cons_of_mem _ hs))
      · simp only [allFrames, List.flatMap_cons]
        refine List.nodup_append.mpr ⟨rz.2, (List.nodup_append.mp hnd').2.1, fun a ha c hc e => ?_⟩
        subst e
        exact (List.nodup_append.mp hnd').2.2 a (fz a ha) a hc rfl
  · obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hx := hn x (perm.symm.subset List.mem_cons_self)
    have hy := hn y (perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    have hnd' : (allFrames ent (x :: y :: rest)).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1) perm).nodup_iff.mp hnd
    simp only [allFrames, List.flatMap_cons] at hnd'
    have dxy : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    obtain ⟨ag, lz, rz, fz⟩ := agree_fuse ent rd rankOf rr segs e0 addr mE mR entLen p.1 p.2 hp hq hx.1 hy.1 hx.2 hy.2
      dxy G
    refine ⟨ag, fun s hs => ?_, ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨lz, rz⟩
      · exact hn s (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    · simp only [allFrames, List.flatMap_cons]
      have hy' := (List.nodup_append.mp hnd').2.1
      refine List.nodup_append.mpr ⟨rz.2, (List.nodup_append.mp hy').2.1, fun a ha c hc e => ?_⟩
      subst e
      rcases fz a ha with h | h
      · exact (List.nodup_append.mp hnd').2.2 a h a (List.mem_append_right _ hc) rfl
      · exact (List.nodup_append.mp hy').2.2 a h a hc rfl

include mE mR entLen in
/-- **The paired runs agree at every cap of the elimination of ranked nodes**, in every group. -/
theorem agreeAll_of_rank : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)), NInv ent rd rankOf rr segs nodes →
    ∀ (G : optParam Type R.Perms) [Group G], AgreeAllR segs e0 addr ent rd k nodes G := by
  intro k
  induction k with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
      intro nodes h G _
      obtain ⟨a, h'⟩ := nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen nodes h G
      exact ⟨a, ih _ h' G⟩

end RankLift

end SymPlGH.Record.Direct
