module

public import SymPlGH.Even.Direct.Degree.DegreeTwoMoveA
public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBData
public import SymPlGH.Even.Direct.ClearWires

/-!
# The wiring events of the degree-two move of case A

Lemmas 14.8 and 14.23. The events of the move of case A are the
events of the corner pass over the fringe leaves of `dx` and `dz` (`passEvents`, the bundles in the slots `1`, `2` of
the step `0`, the renamed old ribbons from the slot `3`, the auxiliary ribbons at the step `1`) and the events of the
clearings of the stems of `x` (step `2`) and `x'` (step `3`) (`clearStepEvents`); the physical strands are not
recorded (Section 14). They form a well-formed record whose outputs are named at or above the base (`tag0EventsA_wf`).

* `tag0PathA`, `ReplayTable.tag0PassA`, `ReplayTable.tag0EventsA`.
* `tag0PathA_leafOld`, `ReplayTable.tag0EventsA_wf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- **The events of a corner pass at the step `k` are a well-formed record**, the renamed old ribbons in slots of the
step `k` from `o` on, given by an injective renaming. -/
theorem passEvents_step_wf_ren (len : ℕ → ℕ) (base k jB jB' o : ℕ) (σ : ℕ → ℕ) (σinj : Function.Injective σ)
    (σname : ∀ e, ∃ j, o ≤ j ∧ σ e = sweepName base k j) (fs : List FringeLeaf) (hB : jB ≠ jB')
    (ho : jB < o ∧ jB' < o) (ndOld : (fs.flatMap leafOld).Nodup)
    (old : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k ∧ e = sweepName base k' j) :
    WiringWellFormed (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs
      (sweepName base k jB) (sweepName base k jB')) ∧
    NamesBefore base (k+2) (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs
      (sweepName base k jB) (sweepName base k jB')) ∧
    OutputsFrom base k (passEvents len (fun j => sweepName base (k+1) (3 + j)) σ fs
      (sweepName base k jB) (sweepName base k jB')) := by
  have inj : ∀ {a b c d : ℕ}, sweepName base a b = sweepName base c d → a = c ∧ b = d := fun h =>
    sweepName_injective base h
  have crossMem : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
    (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
  have σB : ∀ e j, j < o → σ e ≠ sweepName base k j := fun e j hj h => by
    obtain ⟨j', hj', e'⟩ := σname e
    have := (inj (e'.symm.trans h)).2; omega
  have σK : ∀ e j, σ e ≠ sweepName base (k+1) j := fun e j h => by
    obtain ⟨j', -, e'⟩ := σname e
    have := (inj (e'.symm.trans h)).1; omega
  refine ⟨?_,?_,?_⟩
  · refine wiringWellFormed_passEvents len _ _ (fun a b h => by have := (inj h).2; omega) fs _ _
      (fun h => hB (inj h).2) (ndOld.map (fun a b h => σinj h))
      (fun j => ⟨fun h => by have := (inj h).1; omega,fun h => by have := (inj h).1; omega,
        fun e he => ⟨fun h => ne_sweepName_of_before ((old e he).imp_right fun ⟨k',j',hk,e'⟩ => ⟨k',j',by omega,e'⟩) _
          h.symm,fun h => σK e (3 + j) h.symm⟩⟩)
      (fun e he => ⟨fun h => ne_sweepName_of_before (old e he) _ h.symm,
        fun h => ne_sweepName_of_before (old e he) _ h.symm,fun h => σB e jB ho.1 h.symm,
        fun h => σB e jB' ho.2 h.symm,fun e' he' h => by
          obtain ⟨j', -, e''⟩ := σname e
          exact ne_sweepName_of_before (old e' he') _ (h.symm.trans e'')⟩)
  · intro ev hev iv hiv
    have oldK : ∀ e ∈ fs.flatMap leafOld, e < base ∨ ∃ k' j, k' < k + 2 ∧ e = sweepName base k' j := fun e he =>
      (old e he).imp_right fun ⟨k',j',hk,e'⟩ => ⟨k',j',by omega,e'⟩
    simp only [passEvents,List.mem_append] at hev
    rcases hev with (h | h) | h
    · rcases bundleEvents_names _ _ _ _ ev h iv hiv with h' | ⟨p,hp,h'⟩ | ⟨j,h'⟩
      · exact Or.inr ⟨k,jB,by omega,h'⟩
      · rw [h']; exact oldK _ (crossMem p hp)
      · exact Or.inr ⟨k+1,3 + j,by omega,h'⟩
    · simp [contEvents] at h; subst h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact Or.inr ⟨k,jB,by omega,rfl⟩
      · exact Or.inr ⟨k,jB',by omega,rfl⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hiv
      rcases hiv with rfl | rfl
      · exact oldK e he
      · obtain ⟨j, -, e'⟩ := σname e
        exact Or.inr ⟨k,j,by omega,e'⟩
  · intro ev hev out hout
    rcases passEvents_outputs _ _ _ _ _ _ ev hev out hout with h | h | h | ⟨j,h⟩
    · exact ⟨k,jB,le_rfl,h⟩
    · exact ⟨k,jB',le_rfl,h⟩
    · obtain ⟨e,-,h'⟩ := List.mem_map.mp h
      obtain ⟨j, -, e'⟩ := σname e
      exact ⟨k,j,le_rfl,h'.symm.trans e'⟩
    · exact ⟨k+1,3 + j,by omega,h⟩

/-- The renaming of the move of tag 0 sends every name to a sweep name of index at least three. -/
theorem tag0Rename_name (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d b e : ℕ) : ∃ j, 3 ≤ j ∧ tag0Rename M hostIn stem fringe d b e = sweepName b 0 j :=
  ⟨_, Nat.le_add_right 3 _, rfl⟩

/-- The old ribbons of the passed path are those of the fringe leaves of `dx` and `dz`. -/
theorem tag0PathA_leafOld {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d) :
    (tag0PathA M hostIn stem fringe d).flatMap leafOld =
      (fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d)).flatMap leafOld := by
  obtain ⟨-,-,-,-,-,-,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  unfold tag0PathA
  rw [List.flatMap_append,List.flatMap_append]
  congr 1
  have e : (fringe (M.degreeTwoBlack d)).map (FringeLeaf.renameAll
      (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
        (stem (M.degreeTwoBlack d))))) =
      (fringe (M.degreeTwoBlack d)).map fun f => { f with hostIn := mergeRename (stemPairs (hostIn (M.degreeTwoBlack d))
        (hostName (M.name (M.degreeTwoBlack d))) (stem (M.degreeTwoBlack d))) f.hostIn } := by
    refine List.map_congr_left fun f hf => FringeLeaf.renameAll_eq_hostIn _ f fun x hx => mergeRename_off_snd _ x ?_
    refine (sFixed x ?_).2
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_))))
    exact List.mem_flatMap.mpr ⟨f,List.mem_append_right _ hf,hx⟩
  rw [e,leafOld_hostIn]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The drawing of case A after the corner pass** (Section 14): the empty word appended, the COPY legs at `x` and
`x'` listed with the corner leg first, the stem of `z` contracted, and the corner of `x` passed over the path. -/
def tag0PassA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  let m₀ := m.extendWords [.empty]
  let m₁ := (m₀.replaceRegion [copyNode T.L (legs (M.vertex dx))]
      [copyNode T.L (root dx :: (rotateAt (root dx) (legs (M.vertex dx))).tail)] [] []).replaceRegion
    [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: (rotateAt (root dx') (legs (M.vertex dx'))).tail)] [] []
  let mz := m₁.mergeRegion (T.stemRegion (!M.shore dx) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz))
    (linkLegs (root dz) (stem dz)) (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))
  T.passOpt mz (M.shore dx) (tag0Rename M hostIn stem fringe d b) (tag0PathA M hostIn stem fringe d)
    (linkEnd (root dx) (stem dx)) (hostIn dx) (mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz))
      (hostIn dx')) (hostName (M.name dx)) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) m.1.length

/-- **The events of the move of case A** (for Lemma 14.13): the corner pass (if the path is not
empty) and the clearings of the
stems of `x` and `x'`. -/
def tag0EventsA (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : List WiringEvent :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  let fs := tag0PathA M hostIn stem fringe d
  ((if fs = [] then [] else passEvents (fun e => (macroWord m e).length) (fun j => sweepName b 1 (3 + j))
      (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2)) ++
    clearStepEvents (T.tag0PassA M hostIn legs root stem fringe d b m) b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail)
      (passLinks fs (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))) ++
    clearStepEvents m b 3 ((rotateAt (root dx') (legs (M.vertex dx'))).tail) (stem dx')

/-- **The events of the move of case A are a well-formed record named above the base** (Section 14): on a written state
whose COPY nodes at `x` and `x'` have other legs, with the base above every ribbon of the drawing. -/
theorem tag0EventsA_wf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d)))) (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    WiringWellFormed (T.tag0EventsA M hostIn legs root stem fringe d b m) ∧
      NamesBefore b 4 (T.tag0EventsA M hostIn legs root stem fringe d b m) ∧
      ∀ ev ∈ T.tag0EventsA M hostIn legs root stem fringe d b m, ∀ out ∈ ev.outputs, b ≤ out.1 := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,-⟩ := D
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  set fs := tag0PathA M hostIn stem fringe d with hfs
  -- the ribbons of the drawing are below the base
  have inNodes : ∀ R : List MacroVertex, (∀ v ∈ R, v ∈ m.2.2) → R.Nodup → R.Subperm m.2.2 := fun R h nd =>
    nd.subperm h
  have nodeIn : ∀ v, v ∈ M.blackDarts.flatMap (fun i => linkNodes (T.strip (M.shore i)) (root i) (stem i) ++
      (fringe i).flatMap (FringeLeaf.nodes T)) → v ∈ m.2.2 := fun v hv =>
    W.nodes.symm.subset (List.mem_append_left _ (List.mem_append_right _ (W.phys.symm.subset hv)))
  have port_in : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 < b := fun v hv p hp =>
    hb _ (W.wf.ports v hv p hp)
  have leafBelow : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ e ∈ leafRibbons f, e < b := by
    intro j hj f hf e he
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (leafRibbons_ports T f e he)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact port_in v (nodeIn v (List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨f,hf,hv⟩)⟩)) p hp'
  have stemBelow : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y < b := by
    intro j hj y hy
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (chainYs_mem_portList (T.strip (M.shore j)) (root j) (stem j) y hy)
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact port_in v (nodeIn v (List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hv⟩)) p hp'
  have oldEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  have ndOld : (fs.flatMap leafOld).Nodup := by
    rw [oldEq]
    have sub : [dx,dz].Subperm M.blackDarts :=
      (List.nodup_cons.mpr ⟨by simp [Ne.symm dzx],List.nodup_singleton _⟩).subperm (by
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl <;> assumption)
    obtain ⟨l,pl,sl⟩ := sub
    have big : (M.blackDarts.flatMap fun i => (fringe i).flatMap leafOld).Nodup := W.leafOlds
    have := (pl.flatMap_right (fun i => (fringe i).flatMap leafOld)).nodup_iff.mp (big.sublist (sl.flatMap _))
    rw [List.flatMap_append]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using this
  have oldBelow : ∀ e ∈ fs.flatMap leafOld, e < b := by
    intro e he
    rw [oldEq] at he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hf with hf | hf
    · exact leafBelow dx dxB f hf e (leafOld_mem_ribbons f e he)
    · exact leafBelow dz dzB f hf e (leafOld_mem_ribbons f e he)
  -- the pass
  obtain ⟨w₁,n₁,o₁⟩ : WiringWellFormed (if fs = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName b 1 (3 + j)) (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2)) ∧
      NamesBefore b 2 (if fs = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName b 1 (3 + j)) (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2)) ∧
      OutputsFrom b 0 (if fs = [] then [] else passEvents (fun e => (macroWord m e).length)
        (fun j => sweepName b 1 (3 + j)) (tag0Rename M hostIn stem fringe d b) fs (sweepName b 0 1) (sweepName b 0 2)) := by
    split_ifs
    · exact ⟨wiringWellFormed_nil,fun _ h => absurd h List.not_mem_nil,fun _ h => absurd h List.not_mem_nil⟩
    · exact passEvents_step_wf_ren (fun e => (macroWord m e).length) b 0 1 2 3 _
        (tag0Rename_injective M hostIn stem fringe d b) (tag0Rename_name M hostIn stem fringe d b) fs (by omega)
        (by omega) ndOld (fun e he => Or.inl (oldBelow e he))
  -- the clearing of `x`
  have crossX : ∀ p ∈ chainCross (passLinks fs (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)),
      p.1 < b ∨ ∃ k' j, k' < 2 ∧ p.1 = sweepName b k' j := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    have outer : ∀ l : StripLink, linkOuter l = l.1 ∨ linkOuter l = l.2.1 := linkOuter_mem
    unfold passLinks at hl
    split_ifs at hl
    · left
      rcases outer l with h | h <;> rw [h] <;> exact stemBelow dx dxB _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
    · rcases List.mem_append.mp hl with hl | hl
      · left
        rcases outer l with h | h <;> rw [h] <;> exact stemBelow dx dxB _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
      · rw [List.mem_singleton] at hl; subst hl
        right
        rcases outer (sweepName b 0 1,sweepName b 0 2,sweepName b 0 0,true) with h | h <;> rw [h]
        · exact ⟨0,1,by omega,rfl⟩
        · exact ⟨0,2,by omega,rfl⟩
  have w₂ := clearStepEvents_wf (T.tag0PassA M hostIn legs root stem fringe d b m) b 2 _ _ h₁ crossX
  have n₂ := clearStepEvents_names (T.tag0PassA M hostIn legs root stem fringe d b m) b 2 _ _ h₁ crossX
  have o₂ := clearStepEvents_outputs (T.tag0PassA M hostIn legs root stem fringe d b m) b 2 _
    (passLinks fs (stem dx) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) h₁
  -- the clearing of `x'`
  have crossX' : ∀ p ∈ chainCross (stem dx'), p.1 < b ∨ ∃ k' j, k' < 3 ∧ p.1 = sweepName b k' j := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    left
    rcases linkOuter_mem l with h | h <;> rw [h] <;> exact stemBelow dx' dx'B _ (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have w₃ := clearStepEvents_wf m b 3 _ _ h₂ crossX'
  have n₃ := clearStepEvents_names m b 3 _ _ h₂ crossX'
  have o₃ := clearStepEvents_outputs m b 3 _ (stem dx') h₂
  have w₁₂ := wiringWellFormed_append_steps b 2 _ _ w₁ w₂ n₁ o₂
  have n₁₂ := (n₁.mono (by omega : 2 ≤ 3)).append n₂
  have w₁₂₃ := wiringWellFormed_append_steps b 3 _ _ w₁₂ w₃ n₁₂ o₃
  refine ⟨w₁₂₃,(n₁₂.mono (by omega)).append n₃,fun ev hev out hout => ?_⟩
  have o : OutputsFrom b 0 (T.tag0EventsA M hostIn legs root stem fringe d b m) :=
    (o₁.append (o₂.mono (by omega))).append (o₃.mono (by omega))
  obtain ⟨k,j,-,e⟩ := o ev hev out hout
  rw [e]; exact sweepName_ge b k j

end ReplayTable

end SymPlGH.Record.Direct
