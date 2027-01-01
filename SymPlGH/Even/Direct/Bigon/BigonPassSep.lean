module

public import SymPlGH.Even.Direct.Bigon.BigonSeparation

/-!
# The separation hypotheses of the pass of a black bigon

See Lemma 14.9. Before the sweep the corner of `d` passes the fringe leaves of the
face after it; the separation hypotheses of the pass (`ReplayTable.passOpt_spec`) hold in a written state
(`bigon_pass_sep`), from `blackBigon_separation`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

variable {M : LiveMap}

/-- **The separation hypotheses of the pass of the corner of `d`** (Lemma 14.9): the host ribbon written by the corner
and the ribbons of the fringe leaves after it are distinct; the corner leg and the host ribbon read by the corner are
not among them; the legs and `Y` ribbons of the stem of `d` are not inside the path. -/
theorem bigon_pass_sep {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (b : M.BlackBigonAt d) :
    (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Nodup ∧
    linkEnd (root d) (stem d) ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    hostIn d ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons ∧
    (∀ x ∈ linkLegs (root d) (stem d) ++ chainYs (stem d), x ∉ hostName (M.name d) :: pathInternal (fringe d)) := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨elt,eb,fe,-,-,-,-,-,-,-⟩ := b.facts col
  obtain ⟨bxlt,-,bxb,bxE,-,-,-,-,vbx,-⟩ := b.others col sh
  obtain ⟨ayB,vay,aye,-,-⟩ := b.afterFace col sh
  have dB : d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨b.lt,b.black⟩
  have eB : M.face d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨elt,eb⟩
  have bxB : M.rotBefore (M.pair (M.face d)) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨bxlt,bxb⟩
  simp only [LiveMap.bigonErased,List.mem_cons,List.not_mem_nil,or_false,not_or] at bxE
  obtain ⟨-,ndM,ysOut,oldOut,-,ndOld,ysOld,-⟩ := blackBigon_separation T m hostIn legs physical old root stem fringe W
    d b (M.rot (M.rot (M.face d))) ayB vay aye _ _
    (legs_perm_two T m hostIn legs physical old root stem fringe W dB bxB vbx bxE.1)
    (legs_perm_two T m hostIn legs physical old root stem fringe W eB ayB vay aye)
  have inE : hostIn d ∈ hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut := by
    have := hostPath_ins (fringe (M.face d)) _ _ (W.paths _ eB)
    rw [fe] at this
    rw [← this]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  set master := linkLegs (root d) (stem d) ++ linkLegs (root (M.rotBefore (M.pair (M.face d))))
      (stem (M.rotBefore (M.pair (M.face d)))) ++ linkLegs (root (M.face d)) (stem (M.face d)) ++
      linkLegs (root (M.rot (M.rot (M.face d)))) (stem (M.rot (M.rot (M.face d)))) ++
      ((legs (M.vertex d)).erase (root d)).erase (root (M.rotBefore (M.pair (M.face d)))) ++
      ((legs (M.vertex (M.face d))).erase (root (M.face d))).erase (root (M.rot (M.rot (M.face d)))) ++
      (hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) ++
      [hostName (M.name (M.rotBefore (M.pair (M.face d)))),hostName (M.name (M.rot (M.rot (M.face d))))] ++
      ((fringe d).flatMap fun f => linkLegs f.leg f.links) ++
      ((fringe (M.face d)).flatMap fun f => linkLegs f.leg f.links) with hmaster
  have ndOd : ((fringe d).flatMap leafOld).Nodup := (List.nodup_append.mp ndOld).1
  have oldOutD : ∀ y ∈ (fringe d).flatMap leafOld, y ∉ master := fun y hy => oldOut y (List.mem_append_left _ hy)
  -- the ribbons of the path
  have big : ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_iff_count_le_one.mpr fun x =>
      le_trans ?_ (List.nodup_iff_count_le_one.mp ndM x),ndOd,fun a ha b hb e => ?_⟩
    · simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
    · subst e
      refine oldOutD a hb ?_
      simp only [hmaster,List.mem_append,List.mem_cons] at ha ⊢
      tauto
  have pPath : (hostName (M.name d) :: (fringe d).flatMap leafRibbons).Perm
      ((hostName (M.name d) :: ((fringe d).map FringeLeaf.hostOut ++
        (fringe d).flatMap (fun f => linkLegs f.leg f.links))) ++ (fringe d).flatMap leafOld) := by
    refine (List.Perm.cons _ (leafRibbons_split (fringe d))).trans ?_
    simp only [List.cons_append,List.append_assoc]
    exact List.Perm.refl _
  have clsPath : ∀ x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons,
      (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
        x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) ∨ x ∈ (fringe d).flatMap leafOld := by
    intro x hx
    have := pPath.subset hx
    simp only [List.mem_append,List.mem_cons] at this ⊢
    tauto
  have inMaster : ∀ x, (x ∈ hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut ∨
      x ∈ (fringe d).flatMap (fun f => linkLegs f.leg f.links)) → x ∈ master := by
    intro x hx
    rw [hmaster]
    rcases hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hx))))
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
  -- the pieces apart from the path
  have sub2 : ∀ L₁ : List ℕ, (∀ x, (L₁ ++ ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
      (fringe d).flatMap (fun f => linkLegs f.leg f.links))).count x ≤ master.count x) →
      ∀ x ∈ L₁, x ∉ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    intro L₁ h x hx hp
    have nd := List.nodup_iff_count_le_one.mpr fun y => le_trans (h y) (List.nodup_iff_count_le_one.mp ndM y)
    rcases clsPath x hp with hq | hq
    · exact (List.nodup_append.mp nd).2.2 x hx x (List.mem_append.mpr hq) rfl
    · exact oldOutD x hq (by
        have := List.count_pos_iff.mpr (List.mem_append_left _ hx : x ∈ L₁ ++
          ((hostName (M.name d) :: (fringe d).map FringeLeaf.hostOut) ++
            (fringe d).flatMap (fun f => linkLegs f.leg f.links)))
        exact List.count_pos_iff.mp (lt_of_lt_of_le this (h x)))
  have apA := sub2 (linkLegs (root d) (stem d)) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  have apE := sub2 (hostName (M.name (M.face d)) :: (fringe (M.face d)).map FringeLeaf.hostOut) fun x => by
    simp only [hmaster,List.count_append,List.count_cons,List.count_nil]; omega
  refine ⟨pPath.nodup_iff.mpr big,apA _ (linkEnd_mem _ _),apE _ inE,fun x hx hp => ?_⟩
  have hp' : x ∈ hostName (M.name d) :: (fringe d).flatMap leafRibbons := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((pathInternal_sublist _).subset hp)
  rcases List.mem_append.mp hx with hx | hx
  · exact apA x hx hp'
  · rcases clsPath x hp' with hq | hq
    · exact ysOut d (by simp) x hx (inMaster x hq)
    · exact ysOld d (by simp) x hx (List.mem_append_left _ hq)

end SymPlGH.Record.Direct
