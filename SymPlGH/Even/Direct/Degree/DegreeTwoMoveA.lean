module

public import SymPlGH.Even.Direct.Degree.DegreeTwoTag
public import SymPlGH.Even.Direct.Bigon.BigonEventsWF

/-!
# The degree-two move of case A with its names and its wiring events

Lemmas 14.8 and 14.23. When both neighbours `x` and `x'` of the
degree-two vertex `z` keep other edges, the stem of `z` contracts, the corner of `x` passes the fringe leaves of `dx`
and `dz`, the stems of `x` and `x'` are cleared and the two corners fuse (`tag0WriteA`). The new ribbons are named
in the slots of the sweep from a base `b` (`sweepName b k j`): the pass at the step `0` (the new leg in the slot `0`,
the two bundles in the slots `1`, `2`, the renamed old ribbons of the passed leaves from the slot `3` on) with its
auxiliary ribbons at the step `1`, the clearing of `x` at the step `2` and that of `x'` at the step `3`
(`tag0WriteASwept`). The events of the move are those of the pass and of the two clearings (`tag0EventsA`); they form a
well-formed record whose outputs lie at or above the base (`tag0EventsA_wf`).

* `ReplayTable.tag0WriteASwept`, `ReplayTable.tag0WriteASwept_fresh`, `ReplayTable.tag0WriteASwept_value`,
  `ReplayTable.tag0WriteS`, `ReplayTable.tag0WriteS_value`.
* `tag0PassA`, `tag0EventsA`, `tag0EventsA_wf`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- Sweep names are at least the base. -/
theorem sweepName_ge (b k j : ℕ) : b ≤ sweepName b k j := by unfold sweepName; omega

/-- Sweep names are not names of a state whose names are below the base. -/
theorem sweepName_out (m : Macro) (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) (k j : ℕ) :
    sweepName b k j ∉ m.2.1.map Prod.fst := fun h => by
  have := hb _ h; have := sweepName_ge b k j; omega

/-- The names written by the clearing of one side at the step `k`: its two bundles, its new legs and its middles are
distinct ribbons of the step `k`. -/
theorem clearNames_props (b k : ℕ) (os : List ℕ) (ne : os ≠ []) :
    (sweepName b k 0 :: chainOut (sweepName b k 0) (clearChain b k os 0) ::
      ((clearChain b k os 0).map (·.2.1) ++ chainMiddles (clearChain b k os 0))).Nodup ∧
    ∀ x ∈ sweepName b k 0 :: chainOut (sweepName b k 0) (clearChain b k os 0) ::
      ((clearChain b k os 0).map (·.2.1) ++ chainMiddles (clearChain b k os 0)), ∃ j, x = sweepName b k j := by
  obtain ⟨-,-,BB',tsNe,ndts,tsJ,outJ⟩ := clearChain_props b k os ne
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun h => (tsNe _ h).2 rfl,ndts⟩⟩,fun x hx => ?_⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨fun h => BB' h.symm,fun h => (tsNe _ h).1 rfl⟩
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0,rfl⟩
    · exact outJ
    · exact tsJ x hx

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The path passed by the corner of `x` in case A: the fringe leaves of `dx`, then those of `dz` after the
contraction of the stem of `z`. -/
def tag0PathA (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) :
    List FringeLeaf :=
  fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ (fringe (M.degreeTwoBlack d)).map (FringeLeaf.renameAll
    (mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d)))))

/-- The index of a passed old ribbon in the list of the passed olds (past the list, the ribbon itself). -/
def oldIndex (olds : List ℕ) (e : ℕ) : ℕ := if e ∈ olds then olds.idxOf e else olds.length + e

/-- The old index is injective. -/
theorem oldIndex_injective (olds : List ℕ) : Function.Injective (oldIndex olds) := by
  intro a c h
  unfold oldIndex at h
  split_ifs at h with ha hc hc
  · rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha), ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hc)]
    simp only [h]
  · have := List.idxOf_lt_length_of_mem ha; omega
  · have := List.idxOf_lt_length_of_mem hc; omega
  · omega

/-- The old index of an old ribbon is below the number of old ribbons. -/
theorem oldIndex_lt {olds : List ℕ} {e : ℕ} (h : e ∈ olds) : oldIndex olds e < olds.length := by
  simp only [oldIndex, h, ↓reduceIte]
  exact List.idxOf_lt_length_of_mem h

/-- **The renaming of the passed old ribbons** in case A: the old ribbon of index `i` among the passed olds gets the
name `sweepName b 0 (3 + i)`, so the names of the move stay within a polynomial of the base and of its size. -/
def tag0Rename (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d b : ℕ)
    (e : ℕ) : ℕ :=
  sweepName b 0 (3 + oldIndex ((tag0PathA M hostIn stem fringe d).flatMap leafOld) e)

/-- The renaming of the move of tag 0 is injective. -/
theorem tag0Rename_injective (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : Function.Injective (tag0Rename M hostIn stem fringe d b) := by
  intro a c h
  have := (sweepName_injective b h).2
  exact oldIndex_injective ((tag0PathA M hostIn stem fringe d).flatMap leafOld) (by omega)

/-- **The writer of case A with the names of the sweep** (Section 14): the pass at the step `0` (auxiliary
ribbons of its events at the step `1`), the clearing of `x` at the step `2`, that of `x'` at the step `3`. -/
def tag0WriteASwept (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) (m : Macro) : Macro :=
  let dz := M.degreeTwoBlack d
  let dx := M.pair (M.rot dz)
  let dx' := M.face dz
  let tx := clearChain b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail) 0
  let tx' := clearChain b 3 ((rotateAt (root dx') (legs (M.vertex dx'))).tail) 0
  T.tag0WriteA M hostIn legs root stem fringe d (tag0Rename M hostIn stem fringe d b) (sweepName b 0 0) (sweepName b 0
      1)
    (sweepName b 0 2) tx (sweepName b 2 0) (chainOut (sweepName b 2 0) tx) tx' (sweepName b 3 0)
    (chainOut (sweepName b 3 0) tx') m

/-- **The names of the sweep in case A** (for Lemma 14.13): the passed olds renamed by `tag0Rename`,
the names of the pass at
the step `0` and those of the clearings of `x` and `x'` at the steps `2` and `3` are distinct and not ribbons of the
drawing, and the two clearings have legs. -/
theorem tag0WriteASwept_fresh (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    let dz := M.degreeTwoBlack d
    let dx := M.pair (M.rot dz)
    let dx' := M.face dz
    let tx := clearChain b 2 ((rotateAt (root dx) (legs (M.vertex dx))).tail) 0
    let tx' := clearChain b 3 ((rotateAt (root dx') (legs (M.vertex dx'))).tail) 0
    (((fringe dx ++ fringe dz).flatMap leafOld).map (tag0Rename M hostIn stem fringe d b) ++
        [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2] ++
      (sweepName b 2 0 :: chainOut (sweepName b 2 0) tx :: (tx.map (·.2.1) ++ chainMiddles tx) ++
        (sweepName b 3 0 :: chainOut (sweepName b 3 0) tx' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup ∧
    (∀ x ∈ ((fringe dx ++ fringe dz).flatMap leafOld).map (tag0Rename M hostIn stem fringe d b) ++
        [sweepName b 0 0,sweepName b 0 1,sweepName b 0 2] ++
      (sweepName b 2 0 :: chainOut (sweepName b 2 0) tx :: (tx.map (·.2.1) ++ chainMiddles tx) ++
        (sweepName b 3 0 :: chainOut (sweepName b 3 0) tx' :: (tx'.map (·.2.1) ++ chainMiddles tx'))),
      x ∉ m.2.1.map Prod.fst) ∧
    tx ≠ [] ∧ tx' ≠ [] := by
  dsimp only
  have col := W.coloured
  obtain ⟨dzlt,dzb,-,-,dxb,dx'b,-,-,dx'lt⟩ := z.facts col
  have verts := z.vertices col
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have dxlt : dx < M.count := col.pairLt _ (col.rotLt dz dzlt)
  have memB : ∀ i, i < M.count → M.black i = true → i ∈ M.blackDarts := fun i hi hb =>
    (M.mem_blackDarts i).mpr ⟨hi,hb⟩
  have dzB := memB dz dzlt dzb
  have dxB := memB dx dxlt dxb
  have dx'B := memB dx' dx'lt dx'b
  have dzx : dz ≠ dx := fun e => by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at verts
    exact verts.1.1 (by rw [e])
  have others : ∀ j ∈ M.blackDarts, (legs (M.vertex j)).length ≠ 1 → (rotateAt (root j) (legs (M.vertex j))).tail ≠
      [] := by
    intro j hj hl e
    have p := W.copyLegs (M.vertex j) (col.vertex_mem_reps j ((M.mem_blackDarts j).mp hj).1)
    have mem : root j ∈ legs (M.vertex j) :=
      p.symm.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨hj,by simp⟩))
    have := List.length_erase_of_mem mem
    rw [← (rotateAt_tail_perm mem).length_eq] at this
    have pos := List.length_pos_of_mem mem
    rw [e] at this
    simp only [List.length_nil] at this
    omega
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  have neX := others dx dxB h₁
  have neX' := others dx' dx'B h₂
  have ndOld : ((fringe dx ++ fringe dz).flatMap leafOld).Nodup := by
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
  set olds := (fringe dx ++ fringe dz).flatMap leafOld with hOlds
  set tx := clearChain b 2 Ox 0 with htx
  set tx' := clearChain b 3 Ox' 0 with htx'
  set S := sweepName b with hS
  obtain ⟨nd₂,in₂⟩ := clearNames_props b 2 Ox neX
  obtain ⟨nd₃,in₃⟩ := clearNames_props b 3 Ox' neX'
  have inj : ∀ {a c e f : ℕ}, S a c = S e f → a = e ∧ c = f := fun h => sweepName_injective b h
  have nd₀ : (olds.map (tag0Rename M hostIn stem fringe d b) ++ [S 0 0,S 0 1,S 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨ndOld.map fun a c h => tag0Rename_injective M hostIn stem fringe d b h,(show
        ([0,1,2].map (S 0)).Nodup from List.Nodup.map (fun a c h => (inj h).2) (by decide)),?_⟩
    intro a ha c hc e
    subst e
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h <;> have := (inj h).2 <;> omega
  have step0 : ∀ x ∈ olds.map (tag0Rename M hostIn stem fringe d b) ++ [S 0 0,S 0 1,S 0 2], ∃ j, x = S 0 j := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,-,rfl⟩ := List.mem_map.mp h; exact ⟨_,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> exact ⟨_,h⟩
  have fresh : (olds.map (tag0Rename M hostIn stem fringe d b) ++ [S 0 0,S 0 1,S 0 2] ++
      (S 2 0 :: chainOut (S 2 0) tx :: (tx.map (·.2.1) ++ chainMiddles tx) ++
        (S 3 0 :: chainOut (S 3 0) tx' :: (tx'.map (·.2.1) ++ chainMiddles tx')))).Nodup := by
    refine List.nodup_append.mpr ⟨nd₀,List.nodup_append.mpr ⟨nd₂,nd₃,fun a ha c hc e => ?_⟩,fun a ha c hc e => ?_⟩
    · subst e
      obtain ⟨j,hj⟩ := in₂ a ha
      obtain ⟨j',hj'⟩ := in₃ a hc
      have := (inj (hj.symm.trans hj')).1; omega
    · subst e
      obtain ⟨j,hj⟩ := step0 a ha
      rcases List.mem_append.mp hc with h | h
      · obtain ⟨j',hj'⟩ := in₂ a h
        have := (inj (hj.symm.trans hj')).1; omega
      · obtain ⟨j',hj'⟩ := in₃ a h
        have := (inj (hj.symm.trans hj')).1; omega
  have freshOut : ∀ x ∈ olds.map (tag0Rename M hostIn stem fringe d b) ++ [S 0 0,S 0 1,S 0 2] ++
      (S 2 0 :: chainOut (S 2 0) tx :: (tx.map (·.2.1) ++ chainMiddles tx) ++
        (S 3 0 :: chainOut (S 3 0) tx' :: (tx'.map (·.2.1) ++ chainMiddles tx'))), x ∉ m.2.1.map Prod.fst := by
    intro x hx
    have : ∃ k j, x = S k j := by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨j,hj⟩ := step0 x h; exact ⟨0,j,hj⟩
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨j,hj⟩ := in₂ x h; exact ⟨2,j,hj⟩
        · obtain ⟨j,hj⟩ := in₃ x h; exact ⟨3,j,hj⟩
    obtain ⟨k,j,rfl⟩ := this
    exact sweepName_out m b hb k j
  exact ⟨fresh,freshOut,clearChain_ne b 2 Ox 0 neX,clearChain_ne b 3 Ox' 0 neX'⟩

/-- **The value of case A with the names of the sweep** (Section 14): on a written state whose COPY nodes at `x` and
`x'` have other legs, the written drawing has the value of the state and is well formed, when the base is above every
ribbon of the drawing. The drawing written from a plane drawing is plane. -/
theorem tag0WriteASwept_value_full (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag0WriteASwept M hostIn legs root stem fringe d b m) ∧
      (T.tag0WriteASwept M hostIn legs root stem fringe d b m).WellFormed ∧
      (m.toMap.IsPlanar → (T.tag0WriteASwept M hostIn legs root stem fringe d b m).toMap.IsPlanar) := by
  obtain ⟨fresh,freshOut,ne,ne'⟩ := T.tag0WriteASwept_fresh M m hostIn legs physical old root stem fringe W d z h₁ h₂
    b hb
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  exact T.tag0WriteA_written_full M m hostIn legs physical old root stem fringe W d z (tag0Rename M hostIn stem fringe
      d b)
    (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2) (clearChain b 2 Ox 0) (sweepName b 2 0)
    (chainOut (sweepName b 2 0) (clearChain b 2 Ox 0)) (clearChain b 3 Ox' 0) (sweepName b 3 0)
    (chainOut (sweepName b 3 0) (clearChain b 3 Ox' 0)) fresh freshOut ne (clearChain_fst b 2 Ox 0) rfl ne'
    (clearChain_fst b 3 Ox' 0) rfl mates

/-- **The value of case A with the names of the sweep** (for Lemma 14.13): on a written state whose
COPY nodes at `x` and
`x'` have other legs, the written drawing has the value of the state and is well formed, when the base is above every
ribbon of the drawing. -/
theorem tag0WriteASwept_value (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))).length ≠ 1)
    (h₂ : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length ≠ 1)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.tag0WriteASwept M hostIn legs root stem fringe d b m) ∧
      (T.tag0WriteASwept M hostIn legs root stem fringe d b m).WellFormed :=
  let h := T.tag0WriteASwept_value_full M m hostIn legs physical old root stem fringe W d z h₁ h₂ mates b hb
  ⟨h.1,h.2.1⟩

end ReplayTable

end SymPlGH.Record.Direct
