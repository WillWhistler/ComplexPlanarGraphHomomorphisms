module

public import SymPlGH.Even.Direct.White.WhiteBigonChordNames

/-!
# A white bigon read as one chord in a written state: the facts of the move

See Section 14. In a written state with a white bigon read as one chord
(`ChordAt`), the darts of the segment are distinct black darts of the black face of the deleted `Q`, away from the
three other corners of the bigon (`chordDarts_facts`); the renaming of the move exchanges the leg names of their corners
with new names above every name of the drawing and fixes every other name (`chordRename_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Written

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}

/-- The slot names of a written state are ribbons of its drawing. -/
theorem WrittenData.slot_names (W : WrittenData T M m hostIn legs physical old root stem fringe) {o : ℕ}
    (ho : o ∈ M.blackDarts) : ∀ k < 3, ∀ e ∈ shapePiece M root stem fringe (k,o), e ∈ m.2.1.map Prod.fst := by
  intro k hk e he
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact W.stemNames ho e (List.mem_append_left _ he)
  · simp only [shapePiece,List.mem_cons] at he
    rcases he with rfl | he
    · exact (W.names_of_black T ho).2
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact W.fringe_names ho _ (List.mem_flatMap.mpr ⟨f,hf,by simp [ReplayTable.leafRibbons]⟩)
  · simp only [shapePiece] at he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact W.fringe_names ho _ (List.mem_flatMap.mpr ⟨f,hf,by simp [ReplayTable.leafRibbons,he]⟩)

/-- **The slots of a written state are distinct** (`shape_separation`). -/
theorem WrittenData.slots_nodup (W : WrittenData T M m hostIn legs physical old root stem fringe) :
    ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup ∧
      ∀ e ∈ (shapeSlots M).flatMap (shapePiece M root stem fringe),
        e ∉ M.blackDarts.flatMap (shapeOld stem fringe) := by
  have hn := W.nodes
  exact shape_separation T M m W.wf hostIn legs physical old root stem fringe W.coloured hn W.phys W.ends
    W.copyLegs W.paths

end Written

/-- **The darts of the segment** (Theorem 14.10): distinct black darts of the black face of the deleted `Q`, the
surviving `P` first, none of them a deleted corner or the surviving `Q`; each but the last is followed in its face by
the next, the last by the deleted `Q`. -/
theorem chordDarts_facts {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i)
    {d : ℕ} (b : M.WhiteBigonAt d) :
    ∃ q, 0 < q ∧ M.chordDarts d = (List.range q).map (fun i => M.face^[i] (M.face (M.bigonQ d))) ∧
      M.face^[q] (M.face (M.bigonQ d)) = M.bigonQ d ∧
      (M.chordDarts d).Nodup ∧ (∀ o ∈ M.chordDarts d, o ∈ M.blackDarts) ∧
      M.bigonP d ∉ M.chordDarts d ∧ M.bigonQ d ∉ M.chordDarts d ∧ M.face (M.bigonP d) ∉ M.chordDarts d := by
  obtain ⟨⟨pB,qB,qSB,pSB⟩,-,nd4,-⟩ := b.byShore col sh
  have qlt := ((M.mem_blackDarts _).mp qB).1
  obtain ⟨p,pp,pc,per,minimal⟩ := col.face_minPeriod _ qlt
  have p1 : 1 < p := by
    by_contra h
    have : p = 1 := by omega
    subst this
    simp only [Function.iterate_one] at per
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd4
    exact nd4.2.1.2 per.symm
  refine ⟨p - 1,by omega,chordDarts_eq p p1 pc per minimal,?_,?_,?_,?_,?_,?_⟩
  · rw [← Function.iterate_succ_apply,show (p - 1).succ = p by omega,per]
  · rw [chordDarts_eq p p1 pc per minimal]
    refine List.nodup_iff_injective_get.mpr ?_
    intro i j e
    simp only [List.get_eq_getElem,List.getElem_map,List.getElem_range] at e
    rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply] at e
    have hi := i.isLt; have hj := j.isLt
    simp only [List.length_map,List.length_range] at hi hj
    apply Fin.ext
    by_contra ne
    rcases Nat.lt_or_gt_of_ne ne with lt | lt
    · -- face^[i+1] qD = face^[j+1] qD with i < j: a shorter period
      have : M.face^[j - i] (M.bigonQ d) = M.bigonQ d := by
        have key : ∀ a c, a < c → c < p → M.face^[a] (M.bigonQ d) = M.face^[c] (M.bigonQ d) →
            M.face^[c - a] (M.bigonQ d) = M.bigonQ d := by
          intro a c ac cp
          induction a generalizing c with
          | zero => intro e; simpa using e.symm
          | succ a ih =>
              intro e
              obtain ⟨c',rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1,by omega⟩
              rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
              have := col.faceInj _ _ (col.face_iterate_lt _ qlt a) (col.face_iterate_lt _ qlt c') e
              have := ih c' (by omega) (by omega) this
              rwa [show c' + 1 - (a + 1) = c' - a by omega]
        have := key (i.val+1) (j.val+1) (by omega) (by omega) e
        rwa [show j.val + 1 - (i.val + 1) = j.val - i.val by omega] at this
      exact minimal (j - i) (by omega) (by omega) this
    · have : M.face^[i - j] (M.bigonQ d) = M.bigonQ d := by
        have key : ∀ a c, a < c → c < p → M.face^[a] (M.bigonQ d) = M.face^[c] (M.bigonQ d) →
            M.face^[c - a] (M.bigonQ d) = M.bigonQ d := by
          intro a c ac cp
          induction a generalizing c with
          | zero => intro e; simpa using e.symm
          | succ a ih =>
              intro e
              obtain ⟨c',rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1,by omega⟩
              rw [Function.iterate_succ_apply',Function.iterate_succ_apply'] at e
              have := col.faceInj _ _ (col.face_iterate_lt _ qlt a) (col.face_iterate_lt _ qlt c') e
              have := ih c' (by omega) (by omega) this
              rwa [show c' + 1 - (a + 1) = c' - a by omega]
        have := key (j.val+1) (i.val+1) (by omega) (by omega) e.symm
        rwa [show i.val + 1 - (j.val + 1) = i.val - j.val by omega] at this
      exact minimal (i - j) (by omega) (by omega) this
  · intro o ho
    rw [chordDarts_eq p p1 pc per minimal] at ho
    obtain ⟨i,-,rfl⟩ := List.mem_map.mp ho
    rw [← Function.iterate_succ_apply]
    have qb := ((M.mem_blackDarts _).mp qB).2
    refine (M.mem_blackDarts _).mpr ⟨col.face_iterate_lt _ qlt _,?_⟩
    have : ∀ n, M.black (M.face^[n] (M.bigonQ d)) = M.black (M.bigonQ d) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',col.blackFace _ (col.face_iterate_lt _ qlt n),ih]
    rw [this,qb]
  · -- the deleted `P` lies in the other black face
    intro h
    rw [chordDarts_eq p p1 pc per minimal] at h
    obtain ⟨i,-,e⟩ := List.mem_map.mp h
    rw [← Function.iterate_succ_apply] at e
    have apart := b.apart
    unfold LiveMap.bigonP LiveMap.bigonQ at e
    cases hs : M.shore (M.pair d) <;> simp only [hs,Bool.false_eq_true,eq_self_iff_true,↓reduceIte] at e
    · exact (apart (i+1)).2 e
    · exact (apart (i+1)).1 e
  · intro h
    rw [chordDarts_eq p p1 pc per minimal] at h
    obtain ⟨i,hi,e⟩ := List.mem_map.mp h
    rw [← Function.iterate_succ_apply] at e
    simp only [List.mem_range] at hi
    exact minimal (i+1) (by omega) (by omega) e
  · -- the surviving `Q` lies in the other black face
    intro h
    rw [chordDarts_eq p p1 pc per minimal] at h
    obtain ⟨i,-,e⟩ := List.mem_map.mp h
    rw [← Function.iterate_succ_apply] at e
    -- face^[i+1] qD = face pD, so face^[i] qD... the orbit of qD meets the orbit of pD
    have apart := b.apart
    have plt := ((M.mem_blackDarts _).mp pB).1
    obtain ⟨p',pp',-,per',-⟩ := col.face_minPeriod _ plt
    -- face pD = face^[i+1] qD, so pD = face^[p'-1] (face pD) = face^[p' - 1 + i + 1] qD
    have back : M.face^[p' - 1] (M.face (M.bigonP d)) = M.bigonP d := by
      rw [← Function.iterate_succ_apply,show (p' - 1).succ = p' by omega,per']
    rw [← e,← Function.iterate_add_apply] at back
    unfold LiveMap.bigonP LiveMap.bigonQ at back
    cases hs : M.shore (M.pair d) <;> simp only [hs,Bool.false_eq_true,eq_self_iff_true,↓reduceIte] at back
    · exact (apart _).2 back
    · exact (apart _).1 back


section Rename

variable (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ)

/-- The first entries of the chord leg pairs are the leg names of the run. -/
theorem chordLegPairs_fst : ∀ (j : ℕ) (run : List ℕ),
    (chordLegPairs M fringe base j run).map Prod.fst = run.map fun o => legName (M.name o)
  | _, [] => rfl
  | j, o :: run => by simp [chordLegPairs,chordLegPairs_fst _ run]

/-- The second entries of the chord leg pairs are fresh chord names. -/
theorem chordLegPairs_snd : ∀ (j : ℕ) (run : List ℕ), ∀ p ∈ chordLegPairs M fringe base j run,
    ∃ k, j ≤ k ∧ p.2 = chordFresh base k 4
  | _, [], p, hp => absurd hp (by simp [chordLegPairs])
  | j, o :: run, p, hp => by
      simp only [chordLegPairs,List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨j,le_rfl,rfl⟩
      · obtain ⟨k,hk,e⟩ := chordLegPairs_snd (j + 1 + (fringe o).length) run p hp
        exact ⟨k,by omega,e⟩

/-- The second entries of the chord leg pairs have no repeats. -/
theorem chordLegPairs_snd_nodup : ∀ (j : ℕ) (run : List ℕ), ((chordLegPairs M fringe base j run).map Prod.snd).Nodup
  | _, [] => List.nodup_nil
  | j, o :: run => by
      simp only [chordLegPairs,List.map_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_,chordLegPairs_snd_nodup _ run⟩
      obtain ⟨p,hp,e⟩ := List.mem_map.mp h
      obtain ⟨k,hk,e'⟩ := chordLegPairs_snd M fringe base _ run p hp
      have := (chordFresh_inj (by omega) (by omega) (e'.symm.trans e)).1
      omega

/-- No first entry of the chord leg pairs is a second entry. -/
theorem chordLegPairs_apart (mod : base % 3 = 2) (j : ℕ) (run : List ℕ) :
    ∀ a ∈ (chordLegPairs M fringe base j run).map Prod.fst, a ∉ (chordLegPairs M fringe base j run).map Prod.snd := by
  intro a ha hb
  rw [chordLegPairs_fst] at ha
  obtain ⟨o,-,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,hp,e⟩ := List.mem_map.mp hb
  obtain ⟨k,-,e'⟩ := chordLegPairs_snd M fringe base j run p hp
  have := chordFresh_mod base mod k 4
  rw [← e',e] at this
  unfold legName at this
  omega


/-- The leg names of the darts of a run are distinct in a written state. -/
theorem legNames_nodup {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    (nd : ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup)
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i))
    (run : List ℕ) (ndr : run.Nodup) (hB : ∀ o ∈ run, o ∈ M.blackDarts) :
    (run.map fun o => legName (M.name o)).Nodup := by
  refine List.Nodup.map_on (fun o ho o' ho' e => ?_) ndr
  by_contra ne
  exact slot_ne M fringe nd (hB o ho) (hB o' ho') (k := 0) (k' := 0) (by omega) (by omega)
    (by simp [ne]) (legName_slot M fringe hEnd (hB o ho)) (e ▸ legName_slot M fringe hEnd (hB o' ho'))

/-- **The renaming of the move** (Theorem 14.10): an involution of the names exchanging the leg name of the corner of
every dart of the run with its new name, and fixing every other name. -/
theorem chordLegPairs_rename {root : ℕ → ℕ} {stem : ℕ → List StripLink}
    (nd : ((shapeSlots M).flatMap (shapePiece M root stem fringe)).Nodup)
    (hEnd : ∀ i ∈ M.blackDarts, linkEnd (root i) (stem i) = legName (M.name i)) (mod : base % 3 = 2)
    (run : List ℕ) (ndr : run.Nodup) (hB : ∀ o ∈ run, o ∈ M.blackDarts) :
    let σ := pairSwap (chordLegPairs M fringe base 0 run)
    Function.Injective σ ∧ (∀ x, σ (σ x) = x) ∧
      (∀ p ∈ chordLegPairs M fringe base 0 run, σ p.1 = p.2) ∧
      (∀ e, (∀ o ∈ run, e ≠ legName (M.name o)) → (∀ k, e ≠ chordFresh base k 4) → σ e = e) := by
  intro σ
  set P := chordLegPairs M fringe base 0 run with hP
  have nd₁ : (P.map Prod.fst).Nodup := by
    rw [hP,chordLegPairs_fst]; exact legNames_nodup M fringe nd hEnd run ndr hB
  have nd₂ := chordLegPairs_snd_nodup M fringe base 0 run
  have apart := chordLegPairs_apart M fringe base mod 0 run
  refine ⟨pairSwap_injective P nd₁ nd₂ apart,pairSwap_invol P nd₁ nd₂ apart,fun p hp => pairSwap_fst P nd₁ hp,
    fun e h₁ h₂ => pairSwap_other P ?_ ?_⟩
  · rw [hP,chordLegPairs_fst]
    intro h
    obtain ⟨o,ho,e'⟩ := List.mem_map.mp h
    exact h₁ o ho e'.symm
  · intro h
    obtain ⟨p,hp,e'⟩ := List.mem_map.mp h
    obtain ⟨k,-,e''⟩ := chordLegPairs_snd M fringe base 0 run p hp
    exact h₂ k (e'.symm.trans e'')

end Rename

end SymPlGH.Record.Direct
