module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeBeyondFacts
public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskCap

/-!
# The unshaded bigon on records: the disk before the merge (Theorem 14.10)

The cleaned disk before the merge reads the first side of the root strip and the first sides of the stack, as the
disk itself does (`merge_canon_disk_reading`): no ghost reads a leg of the disk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

section Disk

variable {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : MergePlan D} (dat : MergeData st pl)

include inv dat in
/-- **The cleaned disk reads the first side of the root strip and the first sides of the stack.** -/
theorem merge_canon_disk_reading :
    st.strip.canonBase.deco.reading [pl.d, facePerm st.S pl.d] = (pl.a ++ stackFirst pl.ps).map Sum.inl := by
  have hf : ∀ x, st.fringes x = [] → st.strip.canonBase.deco.fringeLegs x = [] := fun x hx => by
    rw [canonBase_deco_eq]
    show (if x ∈ st.blacks.flatten then fringeClean (st.fringes x) else st.fringes x).flatMap _ = []
    rw [hx]; split <;> rfl
  have hf₁ := hf _ dat.fringe₁
  have hf₂ := hf _ dat.fringe₂
  have hkeep : ((pl.a ++ stackFirst pl.ps).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).filter notMark =
      (pl.a ++ stackFirst pl.ps).map Sum.inl := List.filter_eq_self.mpr fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx; rfl
  have hkeep' : ((pl.a ++ stackFirst pl.ps).map (Sum.inl : ℕ → SymPlGH.Decision.Even.Open.Item)).filter
      (ghostKeep st.strip.ghostLegsAll) = (pl.a ++ stackFirst pl.ps).map Sum.inl :=
    List.filter_eq_self.mpr fun x hx => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
      have : n ∉ st.strip.ghostLegsAll := acd_not_ghost inv dat (by
        simp only [MergePlan.acd, List.mem_append] at hn ⊢; tauto)
      simp [ghostKeep, this]
  show st.strip.canonBase.deco.chain (facePerm st.S pl.d) [pl.d, facePerm st.S pl.d] = _
  simp only [Deco.chain, Deco.entry, List.nil_append]
  have hs : ∀ x, st.strip.canonBase.deco.seg x =
      ((st.seg x).filter notMark).filter (ghostKeep st.strip.ghostLegsAll) := fun x => rfl
  change (st.strip.canonBase.deco.fringeLegs (st.S.right (facePerm st.S pl.d))).map Sum.inl ++
      st.strip.canonBase.deco.seg (st.S.right pl.d) ++
      ((st.strip.canonBase.deco.fringeLegs (st.S.right pl.d)).map Sum.inl ++
        st.strip.canonBase.deco.seg (st.S.right (facePerm st.S pl.d))) = _
  rw [hf₁, hf₂, hs, hs, (dat.split_y inv).1, dat.right_phi inv, (dat.split_x inv).1, hkeep, hkeep']
  rfl

/-- No ghost reads legs that are legs of no ghost. -/
theorem readers_eq_nil_of {G : List CTree} {N : List ℕ} (h : ∀ n ∈ N, n ∉ G.flatMap CTree.legs) :
    readers G N = [] := by
  unfold readers
  refine List.filter_eq_nil_iff.mpr fun g hg => ?_
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Bool.not_eq_true]
  intro n hn hnN
  exact h n hnN (List.mem_flatMap.mpr ⟨g, hg, hn⟩)

include inv dat in
/-- **The disk of the record reads the old map of the disk**: on the legs of the cleaned disk, the content of the face
of `d` is the map of the disk. -/
theorem merge_disk_value (hsup : Supply st.ltr) {ds₀ : List D} (hp : st.pieces = [.face ds₀])
    {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e (st.strip.canonU Kt)) (hS : StageInv K letters r)
    (hfD : r.faceIdx (e pl.d).val < r.faces.length)
    (hLfd : readingLegs r.program nm (Record.faceReading (r.mgFD (e pl.d).val)) = pl.a ++ stackFirst pl.ps) :
    ∀ ℓ : ℕ → ℕ, (∀ n ∈ pl.a ++ stackFirst pl.ps, ℓ n < K.A.dim (st.ltr n).1) →
      contentMap K r (r.mgFD (e pl.d).val).2.2 ((pl.a ++ stackFirst pl.ps).map ℓ) =
        pl.disk ((pl.a ++ stackFirst pl.ps).map ℓ) := by
  intro ℓ hℓ
  obtain ⟨-, ⟨-, -, -, -, -, -, -, outer, inner, hfaces, ⟨ds₀', hp₀, hfo⟩, ws, hwp, hwf⟩, -⟩ := hD
  set fD := r.mgFD (e pl.d).val with hfDdef
  have hfDm : fD ∈ r.faces := by
    rw [hfDdef]; unfold Record.mgFD
    rw [List.getD_eq_getElem _ _ hfD]; exact List.getElem_mem _
  have hifD : (e pl.d).val ∈ fD.1 := by
    have := List.findIdx_getElem (w := hfD)
    rw [hfDdef]; unfold Record.mgFD
    rw [List.getD_eq_getElem _ _ hfD]
    unfold Record.faceIdx at this ⊢
    simpa using this
  have hp' : st.pieces = [.face ds₀'] := hp₀
  -- the face of `d` is an inner face of the record
  have hne : fD ≠ outer := by
    intro h
    obtain ⟨-, j, -, hj, -⟩ := hfo
    have hd : pl.d ∈ ds₀' := by rw [hj, List.mem_rotate, mem_dartsOf_enum, ← h]; exact hifD
    exact merge_d_not_rest inv dat (List.mem_append_right _ (by rw [hp']; exact List.mem_singleton_self _)) hd
  have hfDi : fD ∈ inner := by
    rw [hfaces] at hfDm
    rcases List.mem_cons.mp hfDm with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨w', hw', hfw⟩ := forall₂_right_of_mem_mg hwf hfDi
  have hw'c : w' ∈ (st.strip.canonU Kt).whites := hwp.subset hw'
  obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'c
  have hd₀ : pl.d ∈ w₀.ds := by
    obtain ⟨-, j, -, hj, -⟩ := hfw
    have : pl.d ∈ (dartsOf e fD.1).rotate j := by rw [List.mem_rotate, mem_dartsOf_enum]; exact hifD
    rw [← hj] at this; exact this
  have hw₀d : w₀ = ⟨[pl.d, facePerm st.S pl.d], pl.disk⟩ := by
    have hw₀' : w₀ ∈ st.whites := hw₀
    rw [dat.whites] at hw₀'
    rcases List.mem_cons.mp hw₀' with h | h
    · exact h
    · exact absurd hd₀ (merge_d_not_rest inv dat (List.mem_append_left _ (List.mem_map_of_mem h)))
  subst hw₀d
  obtain ⟨j, t, -, hrd, hval⟩ := hfw.names
  -- the cleaned disk reads its legs in order
  have hcr := merge_canon_disk_reading inv dat (Kt := Kt)
  have hrd' : (st.strip.canonU Kt).frame.dc.reading [pl.d, facePerm st.S pl.d] =
      (pl.a ++ stackFirst pl.ps).map Sum.inl := hcr
  rw [hrd', hLfd] at hrd
  have hrot : (pl.a ++ stackFirst pl.ps).rotate t = pl.a ++ stackFirst pl.ps := by
    rw [← List.map_rotate] at hrd
    exact (List.map_injective_iff.mpr Sum.inl_injective hrd).symm
  have hv := hval ℓ (by rw [hLfd]; exact hℓ)
  rw [hLfd, hrot] at hv
  rw [← hv]
  -- no ghost reads the disk
  have hacd := (dat.acd_ok inv).1
  have hnd : (pl.a ++ stackFirst pl.ps).Nodup := hacd.sublist (by simp [MergePlan.acd])
  have hstrip : itemLegs (st.strip.deco.reading [pl.d, facePerm st.S pl.d]) = pl.a ++ stackFirst pl.ps := by
    rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark, dat.disk_reading inv, itemLegs_map_inl]
  have hcanon : itemLegs (st.strip.canonBase.deco.reading [pl.d, facePerm st.S pl.d]) = pl.a ++ stackFirst pl.ps := by
    rw [hcr, itemLegs_map_inl]
  show ghostCapMap (fun n => Kt.dim (st.ltr n).1) st.strip.ghostList
    (itemLegs (st.strip.deco.reading [pl.d, facePerm st.S pl.d]))
    (itemLegs (st.strip.canonBase.deco.reading [pl.d, facePerm st.S pl.d])) pl.disk _ = _
  rw [hstrip, hcanon]
  refine vac_ghostCapMap_none _ (readers_eq_nil_of fun n hn => acd_not_ghost inv dat (by
    simp only [MergePlan.acd, List.mem_append] at hn ⊢; tauto)) hnd pl.disk (by simp)

end Disk

end SymPlGH.Paper.Section14Record
