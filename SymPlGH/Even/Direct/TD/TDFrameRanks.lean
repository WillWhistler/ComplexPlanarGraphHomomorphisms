module

public import SymPlGH.Even.Direct.TD.TDFrameTwists
public import SymPlGH.Even.Direct.Replay.ReplayOracleRankLift

/-!
# The equations of the frames along an elimination of ranked nodes

See Lemma 14.34.

At a cap of a ranked state the equation of every entering frame gives it the member of the leaving run joined to it,
the left factor of the entering run removed; its frames rank below the frame (`capFrameEqs_ranked_of`). Along an
elimination of ranked nodes with distinct entering frames, the frames with an equation are distinct entering frames of
the nodes, each capped at one step and gone after it (`elimFrameEqs_ranked`). So the twists of the frames solve every
equation (`frameTwist_solves`), and at values of the frames solving the equations of a cap the two runs of every pair
with a frame agree (`capFrameEqs_agree`). With each equation read at leaves of its own, those of the step it comes
from (`elimFrameEqsV`), the twists of the frames so read solve every equation as well (`elimFrameTwistV_solves`); at
the leaves at twist one they are the twists of the frames (`frameTwist_eq_L`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The equations of a cap -/

/-- The cap frame equations of no pairs are empty. -/
theorem capFrameEqs_nil : capFrameEqs [] = [] := by rw [capFrameEqs]

/-- The cap frame equations of pairs headed by `(a, b)`, in closed form. -/
theorem capFrameEqs_cons (a b : AccTerm) (rest : List (AccTerm × AccTerm)) :
    capFrameEqs ((a, b) :: rest) =
      ((frameOf a).map fun r => (r.2, AccTerm.mul (.inv r.1) b)).toList ++
        capFrameEqs (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) := by
  rw [capFrameEqs]

/-- **The equations of a cap are those of its pairs with a frame**, when their entering frames are distinct. -/
theorem capFrameEqs_framePairs : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n →
    (enteringFrames (framePairs ps)).Nodup → capFrameEqs ps = capFrameEqs (framePairs ps)
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hnd => by
      rcases ha : frameOf a with _ | ⟨P, j⟩
      · have hs : pairSubst a b = id := by simp [pairSubst, ha]
        have hf : framePairs ((a, b) :: rest) = framePairs rest := by simp [framePairs, ha]
        rw [hf] at hnd ⊢
        rw [capFrameEqs_cons, hs, ha]
        have hr : (rest.map fun r => (id r.1, id r.2)) = rest := by simp
        rw [hr, Option.map_none, Option.toList_none, List.nil_append]
        exact capFrameEqs_framePairs n rest (by simp at hl; omega) hnd
      · have hf : framePairs ((a, b) :: rest) = (a, b) :: framePairs rest := by simp [framePairs, ha]
        rw [hf] at hnd ⊢
        have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, ha]
        have hnd' : ((frameOf a).map Prod.snd) ∉ enteringFrames (framePairs rest) ∧
            (enteringFrames (framePairs rest)).Nodup := by
          simpa [enteringFrames] using hnd
        have hne : ∀ r ∈ framePairs rest, ∀ Q k, frameOf r.1 = some (Q, k) → k ≠ j := by
          intro r hr Q k hk e
          apply hnd'.1
          rw [ha, enteringFrames, List.mem_map]
          exact ⟨r, hr, by simp [hk, e]⟩
        have hmap : framePairs (rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2)) =
            (framePairs rest).map fun r => (pairSubst a b r.1, pairSubst a b r.2) := by
          unfold framePairs
          rw [List.filter_map]
          congr 1
          refine List.filter_congr fun r hr => ?_
          simp only [Function.comp_apply, hs]
          rcases hr1 : frameOf r.1 with _ | ⟨Q, k⟩
          · rw [frameOf_subst_none j _ r.1 hr1]
          · have hk : k ≠ j := hne r (List.mem_filter.mpr ⟨hr, by simp [hr1]⟩) Q k hr1
            rw [frameOf_subst j _ r.1 Q k hr1 hk]
            rfl
        have he : enteringFrames ((framePairs rest).map fun r => (pairSubst a b r.1, pairSubst a b r.2)) =
            enteringFrames (framePairs rest) := by
          unfold enteringFrames
          rw [List.map_map]
          refine List.map_congr_left fun r hr => ?_
          obtain ⟨-, Q, k, hk⟩ := mem_framePairs hr
          simp only [Function.comp_apply, hs, frameOf_subst j _ r.1 Q k hk (hne r hr Q k hk), hk, Option.map_some]
        rw [capFrameEqs_cons, capFrameEqs_cons]
        congr 1
        rw [capFrameEqs_framePairs n _ (by simp at hl ⊢; omega) (by rw [hmap, he]; exact hnd'.2), hmap]

section Rank

variable (rank : ℕ → ℕ)

/-- The entering frames of the rest of a list with distinct entering frames are distinct. -/
theorem enteringFrames_rest_nodup {a b : AccTerm} {rest : List (AccTerm × AccTerm)}
    (hnd : (enteringFrames ((a, b) :: rest)).Nodup) : (enteringFrames rest).Nodup := by
  simp only [enteringFrames, List.map_cons, List.nodup_cons] at hnd
  exact hnd.2

/-- **The equations of ranked pairs are ranked** (Lemma 14.34): the frames of the member a frame takes rank below the
frame, and the frames with an equation are the entering frames of the pairs. -/
theorem capFrameEqs_ranked_of : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)), ps.length ≤ n → PairsRanked rank ps →
    (enteringFrames ps).Nodup →
      (∀ e ∈ capFrameEqs ps, ∀ f ∈ AccTerm.frames e.2, rank f < rank e.1) ∧
        (capFrameEqs ps).map (fun e => some e.1) = enteringFrames ps
  | _, [], _, _, _ => by simp [capFrameEqs_nil, enteringFrames]
  | 0, _ :: _, h, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd => by
      obtain ⟨P, j, hfa, hr⟩ := hR (a, b) List.mem_cons_self
      obtain ⟨hR', he⟩ := pairs_rest rank hR hnd
      obtain ⟨ih1, ih2⟩ := capFrameEqs_ranked_of n _ (by simp at hl ⊢; omega) hR'
        (by rw [he]; exact enteringFrames_rest_nodup hnd)
      rw [capFrameEqs_cons, hfa]
      simp only [Option.map_some, Option.toList_some, List.singleton_append]
      refine ⟨fun e he' f hf => ?_, ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact hr f (by simpa [AccTerm.frames] using hf)
        · exact ih1 e he' f hf
      · rw [List.map_cons, ih2, he]
        simp [enteringFrames, hfa]

/-- **At values of the frames solving the equations of ranked pairs with distinct entering frames, the two runs of
every pair agree.** -/
theorem capFrameEqs_agree {G : Type} [Group G] (leaf fr : ℕ → G) : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)),
    ps.length ≤ n → PairsRanked rank ps → (enteringFrames ps).Nodup →
      (∀ e ∈ capFrameEqs ps, fr e.1 = e.2.eval leaf fr) → ∀ q ∈ ps, q.1.eval leaf fr = q.2.eval leaf fr
  | _, [], _, _, _, _, q, hq => absurd hq List.not_mem_nil
  | 0, _ :: _, h, _, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, hsol, q, hq => by
      obtain ⟨P, j, hfa, -⟩ := hR (a, b) List.mem_cons_self
      obtain ⟨hR', he⟩ := pairs_rest rank hR hnd
      rw [capFrameEqs_cons, hfa] at hsol
      simp only [Option.map_some, Option.toList_some, List.singleton_append, List.mem_cons, forall_eq_or_imp] at hsol
      obtain ⟨hj, hsol'⟩ := hsol
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      have hinv : ∀ c, (pairSubst a b c).eval leaf fr = c.eval leaf fr := by
        intro c
        rw [hs, AccTerm.eval_subst, ← hj, Function.update_eq_self]
      rcases List.mem_cons.mp hq with rfl | hq
      · show a.eval leaf fr = b.eval leaf fr
        rw [(frameOf_spec a P j hfa).1 leaf fr, hj]
        simp only [AccTerm.eval, mul_inv_cancel_left]
      · have hq' : (pairSubst a b q.1, pairSubst a b q.2) ∈
            rest.map fun r => (pairSubst a b r.1, pairSubst a b r.2) := List.mem_map.mpr ⟨q, hq, rfl⟩
        have := capFrameEqs_agree leaf fr n _ (by simp at hl ⊢; omega) hR'
          (by rw [he]; exact enteringFrames_rest_nodup hnd) hsol' _ hq'
        rwa [hinv, hinv] at this

/-- **At values of the frames solving the equations of ranked pairs with distinct entering frames, the substitutions
of the pairs are invisible.** -/
theorem capSubst_solved {G : Type} [Group G] (leaf fr : ℕ → G) : ∀ (n : ℕ) (ps : List (AccTerm × AccTerm)),
    ps.length ≤ n → PairsRanked rank ps → (enteringFrames ps).Nodup →
      (∀ e ∈ capFrameEqs ps, fr e.1 = e.2.eval leaf fr) → ∀ c, (capSubst ps c).eval leaf fr = c.eval leaf fr
  | _, [], _, _, _, _, c => by rw [capSubst_nil]; rfl
  | 0, _ :: _, h, _, _, _, _ => absurd h (by simp)
  | n + 1, (a, b) :: rest, hl, hR, hnd, hsol, c => by
      obtain ⟨P, j, hfa, -⟩ := hR (a, b) List.mem_cons_self
      obtain ⟨hR', he⟩ := pairs_rest rank hR hnd
      rw [capFrameEqs_cons, hfa] at hsol
      simp only [Option.map_some, Option.toList_some, List.singleton_append, List.mem_cons, forall_eq_or_imp] at hsol
      obtain ⟨hj, hsol'⟩ := hsol
      have hs : pairSubst a b = AccTerm.subst j (.mul (.inv P) b) := by simp [pairSubst, hfa]
      rw [capSubst_cons, Function.comp_apply,
        capSubst_solved leaf fr n _ (by simp at hl ⊢; omega) hR' (by rw [he]; exact enteringFrames_rest_nodup hnd)
          hsol', hs, AccTerm.eval_subst, ← hj, Function.update_eq_self]

end Rank

/-! ## The equations along the elimination -/

section Elimination

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)

/-- **The entering frames of a capped state are those of its other ports.** -/
theorem rowFrames_capNodeW (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : NodeW R)
    (h : RankInv ent rd rankOf rr ((p'.1, !p'.2) :: p' :: row) x) (n : ℕ)
    (hl0 : (x.2.1.headD []).length = n) (hl1 : ((x.2.1.drop 1).headD []).length = n)
    (hle : (ent (p'.1, !p'.2)).length = n)
    (mE : ∀ i < n, (ent p').getD (n - 1 - i) false = !(ent (p'.1, !p'.2)).getD i false)
    (mR : ∀ i < n, rr p' (n - 1 - i) = rr (p'.1, !p'.2) i) :
    rowFrames ent row (capNodeW segs e0 addr ent p' row x).2.1 = rowFrames ent row (x.2.1.drop 2) := by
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
  obtain ⟨-, f2⟩ := forall₂_capSubst ent rd rankOf rr _ hR hnd hrest hd
  have hm : (capNodeW segs e0 addr ent p' row x).2.1 =
      rest.map (List.map (capSubst (framePairs (capPairs ent p' x)))) := by
    show (x.2.1.drop 2).map (List.map _) = _
    rw [hxm, capSubst_framePairs _ (capPairs ent p' x) le_rfl hnd]
    rfl
  rw [hm, f2, hxm]
  rfl

variable (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)

include mE mR entLen in
/-- **The equations of the cap of a ranked state whose first two ports are the two ends of a ribbon** (Lemma 14.34):
its pairs with a frame are ranked with distinct entering frames; its equations are ranked, at distinct frames of the
state that are no frames of the capped state. -/
theorem capFrameEqs_capState (p' : ℕ × Bool) {t : List (ℕ × Bool) × NodeW R}
    (hrow : t.1 = (p'.1, !p'.2) :: p' :: t.1.drop 2) (lt : Lens segs t) (rt : RankInv ent rd rankOf rr t.1 t.2) :
    PairsRanked rankOf (framePairs (capPairs ent p' t.2)) ∧ (enteringFrames (framePairs (capPairs ent p' t.2))).Nodup ∧
      (∀ q ∈ capFrameEqs (capPairs ent p' t.2), ∀ f ∈ AccTerm.frames q.2, rankOf f < rankOf q.1) ∧
      ((capFrameEqs (capPairs ent p' t.2)).map Prod.fst).Nodup ∧
      ∀ q ∈ capFrameEqs (capPairs ent p' t.2), q.1 ∈ rowFrames ent t.1 t.2.2.1 ∧
        q.1 ∉ rowFrames ent (t.1.drop 2) (capNodeW segs e0 addr ent p' (t.1.drop 2) t.2).2.1 := by
  set rest := t.1.drop 2 with hrest
  have lt' := lt
  unfold Lens at lt'
  rw [hrow] at lt'
  have rt' := rt
  rw [hrow] at rt'
  obtain ⟨ms0, ms1, mss, hxm, l0, l1⟩ : ∃ ms0 ms1 mss, t.2.2.1 = ms0 :: ms1 :: mss ∧
      ms0.length = (segs p'.1).length ∧ ms1.length = (segs p'.1).length := by
    cases h' : t.2.2.1 with
    | nil => rw [h'] at lt'; cases lt'
    | cons a u =>
        cases u with
        | nil => rw [h'] at lt'; cases lt' with | cons _ c => cases c
        | cons a' mss =>
            rw [h'] at lt'
            cases lt' with | cons c1 c => cases c with | cons c2 _ => exact ⟨a, a', mss, rfl, c1, c2⟩
  have hl0 : (t.2.2.1.headD []).length = (segs p'.1).length := by rw [hxm]; exact l0
  have hl1 : ((t.2.2.1.drop 1).headD []).length = (segs p'.1).length := by rw [hxm]; exact l1
  have hle : (ent (p'.1, !p'.2)).length = (segs p'.1).length := entLen _
  obtain ⟨hR, hnd, hmem, -⟩ := capPairs_ranked ent rd rankOf rr p' rest t.2 rt' (segs p'.1).length hl0 hl1 hle
    (mE p'.1 p'.2) (mR p'.1 p'.2)
  have hcf := rowFrames_capNodeW ent rd rankOf rr segs e0 addr p' rest t.2 rt' (segs p'.1).length hl0 hl1 hle
    (mE p'.1 p'.2) (mR p'.1 p'.2)
  obtain ⟨hrk, hkeys⟩ := capFrameEqs_ranked_of rankOf _ _ le_rfl hR hnd
  have hnd0 := rt'.2
  rw [hxm, rowFrames_cons, rowFrames_cons] at hnd0
  rw [hxm] at hmem
  simp only [List.headD_cons, List.drop_one, List.tail_cons] at hmem
  rw [capFrameEqs_framePairs _ _ le_rfl hnd]
  refine ⟨hR, hnd, hrk, ?_, fun q hq => ?_⟩
  · have h1 : ((capFrameEqs (framePairs (capPairs ent p' t.2))).map Prod.fst).map some =
        enteringFrames (framePairs (capPairs ent p' t.2)) := by
      rw [List.map_map]
      exact hkeys
    exact List.Nodup.of_map some (by rw [h1]; exact hnd)
  · have hsome : some q.1 ∈ enteringFrames (framePairs (capPairs ent p' t.2)) := by
      rw [← hkeys]
      exact List.mem_map_of_mem hq
    rw [hcf, hrow, hxm, rowFrames_cons, rowFrames_cons]
    simp only [List.drop_succ_cons, List.drop_zero]
    rcases hmem q.1 hsome with h0 | h1
    · exact ⟨List.mem_append_left _ h0, fun h => (List.nodup_append.mp hnd0).2.2 q.1 h0 q.1
        (List.mem_append_right _ h) rfl⟩
    · exact ⟨List.mem_append_right _ (List.mem_append_left _ h1), fun h =>
        (List.nodup_append.mp (List.nodup_append.mp hnd0).2.1).2.2 q.1 h1 q.1 h rfl⟩

/-- A row frame of a node is one of all frames. -/
theorem mem_allFrames {nodes : List (List (ℕ × Bool) × NodeW R)} {s : List (ℕ × Bool) × NodeW R} (hs : s ∈ nodes)
    {j : ℕ} (hj : j ∈ rowFrames ent s.1 s.2.2.1) : j ∈ allFrames ent nodes :=
  List.mem_flatMap.mpr ⟨s, hs, hj⟩

include mE mR entLen in
/-- **The equations of one step of the elimination of ranked nodes** (Lemma 14.34): ranked, at distinct entering frames
of the nodes that are gone after the step, whose frames are frames of the nodes. -/
theorem stepFrameEqs_ranked (nodes : List (List (ℕ × Bool) × NodeW R)) (h : NInv ent rd rankOf rr segs nodes) :
    (∀ q ∈ stepFrameEqs segs e0 addr ent nodes, ∀ f ∈ AccTerm.frames q.2, rankOf f < rankOf q.1) ∧
      ((stepFrameEqs segs e0 addr ent nodes).map Prod.fst).Nodup ∧
      (∀ q ∈ stepFrameEqs segs e0 addr ent nodes, q.1 ∈ allFrames ent nodes ∧
        q.1 ∉ allFrames ent (elimStepW segs e0 addr ent nodes)) ∧
      ∀ j ∈ allFrames ent (elimStepW segs e0 addr ent nodes), j ∈ allFrames ent nodes := by
  obtain ⟨hn, hnd⟩ := h
  unfold stepFrameEqs elimStepW
  rcases hf : fuseSplit nodes with _ | ⟨p, x, y, rest⟩
  · rcases hc : capSplit nodes with _ | ⟨p, x, rest⟩
    · exact ⟨fun q hq => by simp at hq, by simp, fun q hq => by simp at hq, fun _ hj => hj⟩
    · dsimp only
      obtain ⟨perm, hp, hadj⟩ := capSplit_spec hc
      obtain ⟨R', hR'⟩ := rotate_of_adjacentIn hp hadj
      have hadj' : x.1.rotate (x.1.idxOf (p.1, p.2)) = (p.1, p.2) :: (p.1, !p.2) :: R' := hR'
      have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
      have hx := hn x hxm
      set t := rotKW segs e0 addr (x.1.idxOf (p.1, p.2)) x with ht
      obtain ⟨rt1, -, rt3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ x hx.1.length_eq hx.2
      have lt : Lens segs t := lens_rotKW segs e0 addr _ _ hx.1
      have hrow : t.1 = ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2 := by
        rw [ht, rotKW_fst, hadj', Bool.not_not]
        rfl
      obtain ⟨-, -, hrk, hkn, hkm⟩ := capFrameEqs_capState ent rd rankOf rr segs e0 addr mE mR entLen (p.1, !p.2)
        hrow lt rt1
      have rt1' : RankInv ent rd rankOf rr (((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2) t.2 := by
        rw [← hrow]
        exact rt1
      have lt' := lt
      unfold Lens at lt'
      rw [hrow] at lt'
      obtain ⟨ms0, ms1, mss, hxms, l0, l1⟩ : ∃ ms0 ms1 mss, t.2.2.1 = ms0 :: ms1 :: mss ∧
          ms0.length = (segs p.1).length ∧ ms1.length = (segs p.1).length := by
        cases h' : t.2.2.1 with
        | nil => rw [h'] at lt'; cases lt'
        | cons a u =>
            cases u with
            | nil => rw [h'] at lt'; cases lt' with | cons _ c => cases c
            | cons a' mss =>
                rw [h'] at lt'
                cases lt' with | cons c1 c => cases c with | cons c2 _ => exact ⟨a, a', mss, rfl, c1, c2⟩
      obtain ⟨-, rcf⟩ := rankInv_capNodeW ent rd rankOf rr segs e0 addr (p.1, !p.2) (t.1.drop 2) t.2 rt1'
        (segs p.1).length (by rw [hxms]; exact l0) (by rw [hxms]; exact l1) (entLen _) (mE p.1 (!p.2))
        (mR p.1 (!p.2))
      have hnd' : (allFrames ent (x :: rest)).Nodup :=
        (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1) perm).nodup_iff.mp
          hnd
      simp only [allFrames, List.flatMap_cons] at hnd'
      have hcap : ∀ j ∈ rowFrames ent (t.1.drop 2) (capNodeW segs e0 addr ent (p.1, !p.2) (t.1.drop 2) t.2).2.1,
          j ∈ rowFrames ent x.1 x.2.2.1 := fun j hj => rt3 j (by rw [hrow]; exact rcf j hj)
      refine ⟨hrk, hkn, fun q hq => ⟨mem_allFrames ent hxm (rt3 _ (hkm q hq).1), ?_⟩, fun j hj => ?_⟩
      · intro hq'
        simp only [allFrames, List.flatMap_cons, List.mem_append] at hq'
        rcases hq' with h1 | h1
        · exact (hkm q hq).2 h1
        · exact (List.nodup_append.mp hnd').2.2 q.1 (rt3 _ (hkm q hq).1) q.1 h1 rfl
      · simp only [allFrames, List.flatMap_cons, List.mem_append] at hj
        rcases hj with h1 | h1
        · exact mem_allFrames ent hxm (hcap j h1)
        · obtain ⟨s, hs, hjs⟩ := List.mem_flatMap.mp h1
          exact mem_allFrames ent (perm.symm.subset (List.mem_cons_of_mem _ hs)) hjs
  · dsimp only
    obtain ⟨perm, hp, hq⟩ := fuseSplit_spec hf
    have hxm : x ∈ nodes := perm.symm.subset List.mem_cons_self
    have hym : y ∈ nodes := perm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self)
    have hx := hn x hxm
    have hy := hn y hym
    have hnd' : (allFrames ent (x :: y :: rest)).Nodup :=
      (List.Perm.flatMap_right (fun s : List (ℕ × Bool) × NodeW R => rowFrames ent s.1 s.2.2.1) perm).nodup_iff.mp
        hnd
    simp only [allFrames, List.flatMap_cons] at hnd'
    have dj : ∀ j ∈ rowFrames ent x.1 x.2.2.1, j ∉ rowFrames ent y.1 y.2.2.1 := fun j hj hj' =>
      (List.nodup_append.mp hnd').2.2 j hj j (List.mem_append_left _ hj') rfl
    set x' := rotKW segs e0 addr (x.1.idxOf (p.1, p.2) + 1) x with hx'
    set y' := rotKW segs e0 addr (y.1.idxOf (p.1, !p.2)) y with hy'
    set t := rotKW segs e0 addr (x'.1.length - 1) (x'.1 ++ y'.1, tensorW x'.2 y'.2) with ht
    obtain ⟨rx1, rx2, rx3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ x hx.1.length_eq hx.2
    obtain ⟨ry1, -, ry3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr _ y hy.1.length_eq hy.2
    have lt0 : Lens segs (x'.1 ++ y'.1, tensorW x'.2 y'.2) :=
      lens_tensor segs (lens_rotKW segs e0 addr _ x hx.1) (lens_rotKW segs e0 addr _ y hy.1)
    have rt0 : RankInv ent rd rankOf rr (x'.1 ++ y'.1) (tensorW x'.2 y'.2) :=
      rankInv_tensorW ent rd rankOf rr rx1 ry1 fun a ha hb => dj a (rx3 a ha) (ry3 a hb)
    obtain ⟨rt1, -, rt3⟩ := rank_rotKW ent rd rankOf rr segs e0 addr (x'.1.length - 1) _ lt0.length_eq rt0
    have lt : Lens segs t := lens_rotKW segs e0 addr _ _ lt0
    have hrow : t.1 = ((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2 := by
      have h0 : t.1 = (p.1, p.2) :: (p.1, !p.2) :: t.1.drop 2 := by
        rw [ht, rotKW_fst, hx', hy', rotKW_fst, rotKW_fst, fuse_row (e := p.1) (b := p.2) hp hq]
        rfl
      rw [Bool.not_not]
      exact h0
    obtain ⟨-, -, hrk, hkn, hkm⟩ := capFrameEqs_capState ent rd rankOf rr segs e0 addr mE mR entLen (p.1, !p.2)
      hrow lt rt1
    have rt1' : RankInv ent rd rankOf rr (((p.1, !p.2).1, !(p.1, !p.2).2) :: (p.1, !p.2) :: t.1.drop 2) t.2 := by
      rw [← hrow]
      exact rt1
    have lt' := lt
    unfold Lens at lt'
    rw [hrow] at lt'
    obtain ⟨ms0, ms1, mss, hxms, l0, l1⟩ : ∃ ms0 ms1 mss, t.2.2.1 = ms0 :: ms1 :: mss ∧
        ms0.length = (segs p.1).length ∧ ms1.length = (segs p.1).length := by
      cases h' : t.2.2.1 with
      | nil => rw [h'] at lt'; cases lt'
      | cons a u =>
          cases u with
          | nil => rw [h'] at lt'; cases lt' with | cons _ c => cases c
          | cons a' mss =>
              rw [h'] at lt'
              cases lt' with | cons c1 c => cases c with | cons c2 _ => exact ⟨a, a', mss, rfl, c1, c2⟩
    obtain ⟨-, rcf⟩ := rankInv_capNodeW ent rd rankOf rr segs e0 addr (p.1, !p.2) (t.1.drop 2) t.2 rt1'
      (segs p.1).length (by rw [hxms]; exact l0) (by rw [hxms]; exact l1) (entLen _) (mE p.1 (!p.2))
      (mR p.1 (!p.2))
    -- every frame of the state capped is a frame of one of the two nodes
    have hback : ∀ j ∈ rowFrames ent t.1 t.2.2.1, j ∈ rowFrames ent x.1 x.2.2.1 ∨ j ∈ rowFrames ent y.1 y.2.2.1 := by
      intro j hj
      have h2 := rt3 j hj
      rw [rowFrames_tensor ent rx2] at h2
      rcases List.mem_append.mp h2 with h | h
      · exact Or.inl (rx3 j h)
      · exact Or.inr (ry3 j h)
    have hcap : ∀ j ∈ rowFrames ent (t.1.drop 2) (capNodeW segs e0 addr ent (p.1, !p.2) (t.1.drop 2) t.2).2.1,
        j ∈ rowFrames ent t.1 t.2.2.1 := fun j hj => by rw [hrow]; exact rcf j hj
    have hxy : ∀ j, j ∈ rowFrames ent x.1 x.2.2.1 ∨ j ∈ rowFrames ent y.1 y.2.2.1 → j ∈ allFrames ent nodes := by
      rintro j (h1 | h1)
      · exact mem_allFrames ent hxm h1
      · exact mem_allFrames ent hym h1
    have hy' := (List.nodup_append.mp hnd').2.1
    refine ⟨hrk, hkn, fun q hq => ⟨hxy _ (hback _ (hkm q hq).1), ?_⟩, fun j hj => ?_⟩
    · intro hq'
      simp only [allFrames, List.flatMap_cons, List.mem_append] at hq'
      rcases hq' with h1 | h1
      · exact (hkm q hq).2 h1
      · rcases hback _ (hkm q hq).1 with h2 | h2
        · exact (List.nodup_append.mp hnd').2.2 q.1 h2 q.1 (List.mem_append_right _ h1) rfl
        · exact (List.nodup_append.mp hy').2.2 q.1 h2 q.1 h1 rfl
    · simp only [allFrames, List.flatMap_cons, List.mem_append] at hj
      rcases hj with h1 | h1
      · exact hxy j (hback j (hcap j h1))
      · obtain ⟨s, hs, hjs⟩ := List.mem_flatMap.mp h1
        exact mem_allFrames ent (perm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))) hjs

include mE mR entLen in
/-- **The equations of the frames along an elimination of ranked nodes** (Lemma 14.34): every frame of the member a
frame takes ranks below the frame, and the frames with an equation are distinct entering frames of the nodes. -/
theorem elimFrameEqs_ranked : ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)), NInv ent rd rankOf rr segs nodes →
    (∀ q ∈ elimFrameEqs segs e0 addr ent k nodes, ∀ f ∈ AccTerm.frames q.2, rankOf f < rankOf q.1) ∧
      (∀ q ∈ elimFrameEqs segs e0 addr ent k nodes, q.1 ∈ allFrames ent nodes) ∧
      ((elimFrameEqs segs e0 addr ent k nodes).map Prod.fst).Nodup
  | 0, _, _ => by simp [elimFrameEqs]
  | k + 1, nodes, h => by
      obtain ⟨s1, s2, s3, s4⟩ := stepFrameEqs_ranked ent rd rankOf rr segs e0 addr mE mR entLen nodes h
      obtain ⟨i1, i2, i3⟩ :=
        elimFrameEqs_ranked k _ (nInv_elimStepW ent rd rankOf rr segs e0 addr mE mR entLen nodes h).2
      simp only [elimFrameEqs, List.mem_append, List.map_append]
      refine ⟨fun q hq => hq.elim (s1 q) (i1 q), fun q hq => hq.elim (fun h => (s3 q h).1) (fun h => s4 _ (i2 q h)),
        List.nodup_append.mpr ⟨s2, i3, fun a ha b hb e => ?_⟩⟩
      subst e
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q', hq', hqq⟩ := List.mem_map.mp hb
      exact (s3 q hq).2 (hqq ▸ i2 q' hq')

end Elimination

/-! ## The twists of the frames solve the equations -/

section Solve

/-- An equation at a frame with one equation is the one looked up. -/
theorem lookup_eqs_of_mem {α : Type} : ∀ {l : List (ℕ × α)}, (l.map Prod.fst).Nodup → ∀ {j : ℕ} {t : α},
    (j, t) ∈ l → l.lookup j = some t
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (k, s) :: l, hnd, j, t, h => by
      have hk : k ∉ l.map Prod.fst := (List.nodup_cons.mp hnd).1
      by_cases hj : j = k
      · subst hj
        rcases List.mem_cons.mp h with e | h'
        · simp only [Prod.mk.injEq] at e
          simp [List.lookup, e.2]
        · exact absurd (List.mem_map_of_mem (f := Prod.fst) h') hk
      · have hb : (j == k) = false := beq_false_of_ne hj
        simp only [List.lookup, hb]
        rcases List.mem_cons.mp h with e | h'
        · simp only [Prod.mk.injEq] at e
          exact absurd e.1 hj
        · exact lookup_eqs_of_mem (List.nodup_cons.mp hnd).2 h'

/-- An equation looked up is an equation. -/
theorem mem_eqs_of_lookup {α : Type} : ∀ {l : List (ℕ × α)} {j : ℕ} {t : α}, l.lookup j = some t → (j, t) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, s) :: l, j, t, h => by
      by_cases hj : j = k
      · subst hj
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self
      · have hb : (j == k) = false := beq_false_of_ne hj
        simp only [List.lookup, hb] at h
        exact List.mem_cons_of_mem _ (mem_eqs_of_lookup h)

variable {H : Type} [Group H] (eqs : List (ℕ × AccTerm)) (rk : ℕ → ℕ)

end Solve

/-! ## The twists of the frames with the leaves of every equation -/

section TwistsL

variable {H : Type} [Group H] (eqs : List (ℕ × (AccTerm × (ℕ → H))))

/-- The twists of the frames after `n` rounds of the equations, each equation read at its own leaves, every frame
without an equation at twist one. -/
def frameTwistIterL : ℕ → ℕ → H
  | 0 => fun _ => 1
  | n + 1 => fun j => ((eqs.lookup j).map fun t => t.1.eval t.2 (frameTwistIterL n)).getD 1

/-- **The twists of the frames, each equation read at its own leaves**: `N` rounds of the equations, `N` above the
ranks of the frames. -/
def frameTwistL (N : ℕ) : ℕ → H := frameTwistIterL eqs N

variable (rk : ℕ → ℕ) (hrk : ∀ j t, eqs.lookup j = some t → ∀ f ∈ t.1.frames, rk f < rk j)

include hrk in
/-- After more rounds than its rank, the twist of a frame does not change. -/
theorem frameTwistIterL_stable : ∀ (n : ℕ) (j : ℕ), rk j < n → ∀ m, n ≤ m →
    frameTwistIterL eqs n j = frameTwistIterL eqs m j
  | 0, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h, m, hm => by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [frameTwistIterL]
      cases ht : eqs.lookup j with
      | none => rfl
      | some t =>
          simp only [Option.map_some, Option.getD_some]
          exact AccTerm.eval_congr_frames _ t.1 fun f hf =>
            frameTwistIterL_stable n f (by have := hrk j t ht f hf; omega) m' (by omega)

include hrk in
/-- **The twist of a frame is the twist of the member it takes**, read at the leaves of its equation and the frames
at their twists, when every frame with an equation ranks below `N`. -/
theorem frameTwistL_eq (N : ℕ) (hN : ∀ j t, eqs.lookup j = some t → rk j < N) (j : ℕ) (t : AccTerm × (ℕ → H))
    (ht : eqs.lookup j = some t) :
    frameTwistL eqs N j = t.1.eval t.2 (frameTwistL eqs N) := by
  have hj := hN j t ht
  rw [frameTwistL, ← frameTwistIterL_stable eqs rk hrk (rk j + 1) j (by omega) N (by omega)]
  simp only [frameTwistIterL, ht, Option.map_some, Option.getD_some]
  exact AccTerm.eval_congr_frames _ t.1 fun f hf => by
    have hf' := hrk j t ht f hf
    exact frameTwistIterL_stable eqs rk hrk (rk f + 1) f (by omega) (rk j) (by omega) |>.symm.trans
      (frameTwistIterL_stable eqs rk hrk (rk f + 1) f (by omega) N (by omega))

omit hrk in
/-- **The twists of the frames solve every equation at its leaves**: when every frame of the member a frame takes
ranks below the frame, the frames with an equation are distinct and rank below `N`. -/
theorem frameTwistL_solves (hrk' : ∀ q ∈ eqs, ∀ f ∈ AccTerm.frames q.2.1, rk f < rk q.1)
    (hnd : (eqs.map Prod.fst).Nodup) (N : ℕ) (hN : ∀ q ∈ eqs, rk q.1 < N) :
    ∀ q ∈ eqs, frameTwistL eqs N q.1 = q.2.1.eval q.2.2 (frameTwistL eqs N) := by
  intro q hq
  have hl : eqs.lookup q.1 = some q.2 := lookup_eqs_of_mem hnd hq
  exact frameTwistL_eq eqs rk (fun j t ht f hf => hrk' (j, t) (mem_eqs_of_lookup ht) f hf) N
    (fun j t ht => hN (j, t) (mem_eqs_of_lookup ht)) q.1 q.2 hl

end TwistsL

/-! ## The equations of the elimination with the leaves of their cap states -/

section ElimL

variable {L : ExactFieldPresentation} {R : RecordDatum L} (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (ent : ℕ × Bool → List Bool) {H : Type}

/-- Equations with the leaves `v` attached to each. -/
def withLeaf (v : ℕ → H) (eqs : List (ℕ × AccTerm)) : List (ℕ × (AccTerm × (ℕ → H))) :=
  eqs.map fun q => (q.1, (q.2, v))

/-- **The equations of the frames along the first `k` steps of the elimination**, the equations of each step read at
the leaves `lf` gives that step, from the number of steps left and the nodes before it. -/
def elimFrameEqsV (lf : ℕ → List (List (ℕ × Bool) × NodeW R) → ℕ → H) :
    ℕ → List (List (ℕ × Bool) × NodeW R) → List (ℕ × (AccTerm × (ℕ → H)))
  | 0, _ => []
  | k + 1, nodes => withLeaf (lf k nodes) (stepFrameEqs segs e0 addr ent nodes) ++
      elimFrameEqsV lf k (elimStepW segs e0 addr ent nodes)

/-- Forgetting the leaf values gives back the equations. -/
theorem map_withLeaf (v : ℕ → H) (eqs : List (ℕ × AccTerm)) :
    (withLeaf v eqs).map (fun q => (q.1, q.2.1)) = eqs := by
  simp [withLeaf, List.map_map, Function.comp_def]

/-- **The equations with leaves are the equations of the elimination**, each with the leaves of its step. -/
theorem map_elimFrameEqsV (lf : ℕ → List (List (ℕ × Bool) × NodeW R) → ℕ → H) :
    ∀ (k : ℕ) (nodes : List (List (ℕ × Bool) × NodeW R)),
      (elimFrameEqsV segs e0 addr ent lf k nodes).map (fun q => (q.1, q.2.1)) = elimFrameEqs segs e0 addr ent k nodes
  | 0, _ => rfl
  | k + 1, nodes => by
      rw [elimFrameEqsV, elimFrameEqs, List.map_append, map_withLeaf, map_elimFrameEqsV lf k]

/-- A frame equation with values is a frame equation. -/
theorem mem_elimFrameEqs_of_V (lf : ℕ → List (List (ℕ × Bool) × NodeW R) → ℕ → H) {k : ℕ}
    {nodes : List (List (ℕ × Bool) × NodeW R)} {q : ℕ × (AccTerm × (ℕ → H))}
    (hq : q ∈ elimFrameEqsV segs e0 addr ent lf k nodes) : (q.1, q.2.1) ∈ elimFrameEqs segs e0 addr ent k nodes := by
  rw [← map_elimFrameEqsV segs e0 addr ent lf k nodes]
  exact List.mem_map_of_mem hq

end ElimL

/-- **A bound above the ranks of the entering frames of the nodes.** -/
def framesRankBound {L : ExactFieldPresentation} {R : RecordDatum L} (ent : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ)
    (nodes : List (List (ℕ × Bool) × NodeW R)) : ℕ :=
  ((allFrames ent nodes).map fun j => rankOf j + 1).sum

/-- A member of a list is below the sum of the successor values. -/
theorem lt_sum_of_mem {f : ℕ → ℕ} : ∀ {l : List ℕ} {j : ℕ}, j ∈ l → f j < (l.map fun i => f i + 1).sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, j, h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp only [List.map_cons, List.sum_cons]
        omega
      · have := lt_sum_of_mem (f := f) h
        simp only [List.map_cons, List.sum_cons]
        omega

/-- Every frame has rank below the frame rank bound. -/
theorem lt_framesRankBound {L : ExactFieldPresentation} {R : RecordDatum L} (ent : ℕ × Bool → List Bool)
    (rankOf : ℕ → ℕ) {nodes : List (List (ℕ × Bool) × NodeW R)} {j : ℕ} (hj : j ∈ allFrames ent nodes) :
    rankOf j < framesRankBound ent rankOf nodes :=
  lt_sum_of_mem hj

section Twist

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (ent rd : ℕ × Bool → List Bool) (rankOf : ℕ → ℕ) (rr : ℕ × Bool → ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ) (addr : ℕ → ℕ)
  (mE : ∀ e b, ∀ i < (segs e).length,
    (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false)
  (mR : ∀ e b, ∀ i < (segs e).length, rr (e, b) ((segs e).length - 1 - i) = rr (e, !b) i)
  (entLen : ∀ q, (ent q).length = (segs q.1).length)
  {H : Type} [Group H]

include mE mR entLen in
/-- **The twists of the frames of an elimination of ranked nodes solve its equations, each read at the leaves of its
step**, `N` above the ranks of the entering frames of the nodes. -/
theorem elimFrameTwistV_solves (lf : ℕ → List (List (ℕ × Bool) × NodeW R) → ℕ → H) (K : ℕ)
    (nodes : List (List (ℕ × Bool) × NodeW R)) (h : NInv ent rd rankOf rr segs nodes)
    (N : ℕ) (hN : ∀ j ∈ allFrames ent nodes, rankOf j < N) :
    ∀ q ∈ elimFrameEqsV segs e0 addr ent lf K nodes,
      frameTwistL (elimFrameEqsV segs e0 addr ent lf K nodes) N q.1 =
        q.2.1.eval q.2.2 (frameTwistL (elimFrameEqsV segs e0 addr ent lf K nodes) N) := by
  obtain ⟨h1, h2, h3⟩ := elimFrameEqs_ranked ent rd rankOf rr segs e0 addr mE mR entLen K nodes h
  have hm := fun q (hq : q ∈ elimFrameEqsV segs e0 addr ent lf K nodes) =>
    mem_elimFrameEqs_of_V segs e0 addr ent lf hq
  have hnd : ((elimFrameEqsV segs e0 addr ent lf K nodes).map Prod.fst).Nodup := by
    have e := congrArg (List.map Prod.fst) (map_elimFrameEqsV segs e0 addr ent lf K nodes)
    simp only [List.map_map, Function.comp_def] at e
    exact (show (elimFrameEqsV segs e0 addr ent lf K nodes).map Prod.fst = _ from e) ▸ h3
  exact frameTwistL_solves _ rankOf (fun q hq => h1 _ (hm q hq)) hnd N fun q hq => hN q.1 (h2 _ (hm q hq))

end Twist

end SymPlGH.Record.Direct
