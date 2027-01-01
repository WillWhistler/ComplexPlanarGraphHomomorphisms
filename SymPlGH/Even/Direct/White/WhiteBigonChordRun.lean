module

public import SymPlGH.Even.Direct.White.WhiteBigonChordState
public import SymPlGH.Even.Direct.Cut.CutFaces

/-!
# The segment of a white bigon read as one chord, along its black face

Theorem 14.10: the wire `W` visits the segment `P_x Y` from its `Y` end to its `P_x`
end. The segment of the merged face is the run of the black face of the deleted `Q` from the surviving `P` up to the
deleted `Q` (`chordDarts_eq`): the darts `face^[i+1] qD` below the period of `qD`. Along a run of a face whose host
paths are written, the corners of the segment are the renamed corners of the darts of the run and the corners of their
fringe leaves (`chordTerms_corners`), and the segment ends at the host ribbon read by the dart after the run.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The last host ribbon of a concatenation of segments. -/
theorem segFinish_append (start : ℕ) (l₁ l₂ : List SegTerm) :
    segFinish start (l₁ ++ l₂) = segFinish (segFinish start l₁) l₂ := by
  unfold segFinish
  cases h₂ : l₂.getLast? with
  | none =>
      have : l₂ = [] := List.getLast?_eq_none_iff.mp h₂
      subst this
      simp
  | some t =>
      rw [List.getLast?_append,h₂]
      simp

/-- The segment finish of a cons is the finish of the tail from the head output. -/
theorem segFinish_cons (start : ℕ) (t : SegTerm) (l : List SegTerm) :
    segFinish start (t :: l) = segFinish t.out l := by
  have := segFinish_append start [t] l
  simpa [segFinish] using this

/-- Every face orbit is a cycle of length at most the number of darts. -/
theorem LiveMap.Coloured.face_period_le {M : LiveMap} (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    ∃ p, 0 < p ∧ p ≤ M.count ∧ M.face^[p] i = i := by
  have maps : ∀ k ∈ Finset.range (M.count + 1), M.face^[k] i ∈ Finset.range M.count := fun k _ =>
    Finset.mem_range.mpr (h.face_iterate_lt i hi k)
  obtain ⟨a,ha,b,hb,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) maps
  rw [Finset.mem_range] at ha hb
  have cancel : ∀ (a b : ℕ), a < b → M.face^[a] i = M.face^[b] i → M.face^[b - a] i = i := by
    intro a b lt
    induction a generalizing b with
    | zero => intro e; simpa using e.symm
    | succ a ih =>
        intro e
        obtain ⟨c,rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1,by omega⟩
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
        have := h.faceInj _ _ (h.face_iterate_lt i hi a) (h.face_iterate_lt i hi c) e
        have := ih c (by omega) this
        rwa [show c + 1 - (a + 1) = c - a by omega]
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact ⟨b - a,by omega,by omega,cancel a b lt eq⟩
  · exact ⟨a - b,by omega,by omega,cancel b a lt eq.symm⟩

/-- The least period of a face orbit. -/
theorem LiveMap.Coloured.face_minPeriod {M : LiveMap} (h : M.Coloured) (i : ℕ) (hi : i < M.count) :
    ∃ p, 0 < p ∧ p ≤ M.count ∧ M.face^[p] i = i ∧ ∀ j, 0 < j → j < p → M.face^[j] i ≠ i := by
  classical
  have ex := h.face_period_le i hi
  let p := Nat.find ex
  obtain ⟨pp,pc,per⟩ := Nat.find_spec ex
  refine ⟨p,pp,pc,per,fun j hj jp e => ?_⟩
  have := Nat.find_min ex jp
  exact this ⟨hj,by omega,e⟩

/-- **The darts of the segment** (Theorem 14.10): the run of the black face of the deleted `Q` from the surviving `P` up
to the deleted `Q` is `face^[i+1] qD` for `i` below the period of `qD` less one. -/
theorem chordDarts_eq {M : LiveMap} {d : ℕ} (p : ℕ) (pp : 1 < p)
    (pc : p ≤ M.count) (per : M.face^[p] (M.bigonQ d) = M.bigonQ d)
    (minimal : ∀ j, 0 < j → j < p → M.face^[j] (M.bigonQ d) ≠ M.bigonQ d) :
    M.chordDarts d = (List.range (p - 1)).map fun i => M.face^[i] (M.face (M.bigonQ d)) := by
  unfold LiveMap.chordDarts LiveMap.chordRun
  have run := M.faceRun_eq (M.bigonQ d) (p - 2) M.count (M.face (M.face (M.bigonQ d))) (by omega)
    (by
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
      rw [show (p - 2).succ.succ = p by omega]
      exact per)
    (fun j hj => by
      rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply]
      exact minimal (j+2) (by omega) (by omega))
  rw [run,show p - 1 = (p - 2) + 1 by omega,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1

variable (L : PhysicalLabels) (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (base : ℕ)

/-- **The segment along a run of a face ends at the host ribbon read after the run** (Theorem 14.10). -/
theorem chordTerms_finish : ∀ (q j start : ℕ),
    (∀ i < q, HostPath (hostName (M.name (M.face^[i] start))) (fringe (M.face^[i] start))
      (hostIn (M.face (M.face^[i] start)))) →
    0 < q → ∀ x, segFinish x (chordTerms M fringe base j ((List.range q).map fun i => M.face^[i] start)) =
      hostIn (M.face^[q] start)
  | 0, _, _, _, h, _ => absurd h (by omega)
  | q+1, j, start, paths, _, x => by
      have split : (List.range (q+1)).map (fun i => M.face^[i] start) =
          start :: (List.range q).map fun i => M.face^[i] (M.face start) := by
        rw [List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
      rw [split]
      have p0 := paths 0 (by omega)
      simp only [Function.iterate_zero_apply] at p0
      have fr₂ := segFinish_fringeTerms base (j+1) (hostName (M.name start)) (hostIn (M.face start)) (fringe start) p0
      simp only [chordTerms]
      rw [segFinish_cons]
      simp only [liveTerm]
      rw [segFinish_append,fr₂]
      by_cases hq : q = 0
      · subst hq
        simp [chordTerms,segFinish,Function.iterate_succ_apply]
      · rw [chordTerms_finish q (j + 1 + (fringe start).length) (M.face start) (fun i hi => by
            have := paths (i+1) (by omega)
            simpa [Function.iterate_succ_apply] using this) (by omega)]
        simp [Function.iterate_succ_apply]

/-- The corner of a dart of the segment after the renaming `g` of its leg. -/
def chordCorner (g : ℕ → ℕ) (o : ℕ) : MacroVertex :=
  cornerNode (L.corner (M.shore o)) (g (legName (M.name o))) (hostIn o) (hostName (M.name o))

/-- **The corners of the segment along a run of a face** (Theorem 14.10): read from the host ribbon
of the first dart, the
corners of the segment are the corner of every dart of the run, reading the new name of its leg, followed by the
corners of its fringe leaves; the segment ends at the host ribbon read after the run. -/
theorem chordTerms_corners (g : ℕ → ℕ) : ∀ (q j start : ℕ),
    (∀ i < q, HostPath (hostName (M.name (M.face^[i] start))) (fringe (M.face^[i] start))
      (hostIn (M.face (M.face^[i] start)))) →
    (∀ p ∈ chordLegPairs M fringe base j ((List.range q).map fun i => M.face^[i] start), g p.1 = p.2) →
    (0 < q → ∀ x, segFinish x (chordTerms M fringe base j ((List.range q).map fun i => M.face^[i] start)) =
      hostIn (M.face^[q] start)) ∧
    segCorners L (hostIn start) (chordTerms M fringe base j ((List.range q).map fun i => M.face^[i] start)) =
      ((List.range q).map fun i => M.face^[i] start).flatMap fun o =>
        chordCorner L M hostIn g o :: (fringe o).map (fringeCorner L)
  | 0, _, _, _, _ => ⟨fun h => absurd h (by omega),by simp [chordTerms,segCorners]⟩
  | q+1, j, start, paths, hg => by
      have split : (List.range (q+1)).map (fun i => M.face^[i] start) =
          start :: (List.range q).map fun i => M.face^[i] (M.face start) := by
        rw [List.range_succ_eq_map,List.map_cons,List.map_map]
        congr 1
      rw [split] at hg ⊢
      have p0 := paths 0 (by omega)
      simp only [Function.iterate_zero_apply] at p0
      obtain ⟨fr₁,fr₂⟩ := segCorners_fringeTerms L base (j+1) (hostName (M.name start)) (hostIn (M.face start))
        (fringe start) p0
      have ih := chordTerms_corners g q (j + 1 + (fringe start).length) (M.face start)
        (fun i hi => by
          have := paths (i+1) (by omega)
          simpa [Function.iterate_succ_apply] using this)
        (fun p hp => hg p (List.mem_cons_of_mem _ hp))
      have g0 : g (legName (M.name start)) = chordFresh base j 4 := hg _ List.mem_cons_self
      simp only [chordTerms]
      refine ⟨fun _ x => ?_,?_⟩
      · rw [segFinish_cons]
        simp only [liveTerm]
        rw [segFinish_append,fr₂]
        by_cases hq : q = 0
        · subst hq
          simp [chordTerms,segFinish,Function.iterate_succ_apply]
        · rw [ih.1 (by omega)]
          simp [Function.iterate_succ_apply]
      · simp only [segCorners,liveTerm,List.flatMap_cons]
        rw [segCorners_append,fr₁,fr₂,ih.2]
        simp [chordCorner,g0,PhysicalLabels.corner]

end SymPlGH.Record.Direct
