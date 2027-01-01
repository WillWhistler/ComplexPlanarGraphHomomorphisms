module

public import SymPlGH.Even.Direct.Leaf.LeafNextGrafts
public import SymPlGH.Even.Direct.Leaf.LeafDigonState
public import SymPlGH.Even.Direct.Bigon.BigonNextMaterial

/-!
# The physical nodes after the black leaf petal

Lemmas 14.9 and 14.22. Through the preparation, the
sweep, the closing and the merge of the two-leg COPY node of the bare corner `ay`, the physical nodes of a written state
at a black leaf petal with a hub of degree at least three become (`tag2Write_physOf`, `tag2WriteBare_physOf`,
`tag2WriteHub_physOf`) the bare corner `ay`, the physical rest away from the three darts of the move with the strips
moved there by the two clearings of the preparation of the hub, renamed by the sweep, the leaves slid to the hub, the
decoders grafted onto the COPY node of the leaf, the chain moved by the clearing that closes the face at the hub, the
COPY node of the hub on its new legs and the detached COPY node of the leaf, all renamed by the merge (`tag2PhysPre`).
Without grafts the closing merges the endpoint of degree two into the host identity; that merge renames only the host
ribbon read by the corner of `e` and the second wire of the strip of the leaf, which no other physical node reads
(`sweepPhysX2_avoid`, `SweepState2.others_ne_uIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **Without a leaf of the other shore the sweep grafts nothing.** -/
theorem sweepGraftsV_bare (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (y₂ vIn : ℕ),
    (∀ f ∈ fs, f.shore = s) → sweepGraftsV s base n k fs y₂ vIn = []
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, [], _, _, _ => rfl
  | n + 1, k, f :: rest, y₂, vIn, h => by
      simp only [sweepGraftsV,h f List.mem_cons_self,↓reduceIte]
      exact sweepGraftsV_bare s base n (k+1) rest y₂ vIn fun g hg => h g (List.mem_cons_of_mem _ hg)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The names of a state of the sweep of the black leaf petal are safe for the grafts**: the ribbons of the leaves of
the interval and the wire `y₂` of the strip of the leaf are names of the drawing other than the host ribbon read by the
bare corner of the hub, which is itself a name of the drawing. -/
theorem SweepState2.graft_safe {m : Macro} {s : Bool} {U : SlideSide} {V : GraftSide} {uIn uOut vIn : ℕ}
    {fs : List FringeLeaf} {base e₀ k : ℕ} {X : List MacroVertex}
    (St : T.SweepState2 m s U V uIn uOut vIn fs base e₀ k X) :
    (∀ f ∈ fs, ∀ x ∈ f.input :: (linkLegs f.leg f.links ++ chainYs f.links), GraftSafe base k U.bin x) ∧
      GraftSafe base k U.bin V.y₂ ∧ (U.bin < base ∨ ∃ k' j, k' < k ∧ U.bin = sweepName base k' j) := by
  have C := St.core
  have names := C.namesIn T
  have nd := C.nd
  have binIn : U.bin ∈ coreNames U (graftNames V) uIn ++ (uOut :: fs.flatMap leafRibbons) := by
    simp [coreNames]
  refine ⟨fun f hf x hx => ⟨fun e => ?_,C.fresh x (names x ?_)⟩,⟨fun e => ?_,C.fresh _ (names _ (by
    simp [coreNames,graftNames]))⟩,C.fresh _ (names _ binIn)⟩
  · have hxR : x ∈ fs.flatMap leafRibbons :=
      List.mem_flatMap.mpr ⟨f,hf,by simp only [leafRibbons]; exact List.mem_cons_of_mem _ hx⟩
    exact List.disjoint_of_nodup_append nd (by simp [coreNames,e] : x ∈ coreNames U (graftNames V) uIn)
      (List.mem_cons_of_mem _ hxR)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨f,hf,by simp only [leafRibbons]; exact List.mem_cons_of_mem _ hx⟩))
  · have h₁ : (coreNames U (graftNames V) uIn).Nodup := (List.nodup_append.mp nd).1
    have h₂ : [U.bin,V.y₂].Nodup := nodup_of_count_le h₁ fun x => by
      simp only [coreNames,graftNames,List.count_cons,List.count_append,List.count_nil]; omega
    simp only [List.nodup_cons,List.mem_singleton,List.not_mem_nil,List.nodup_nil,and_true] at h₂
    exact h₂.1 e.symm

/-- **A name avoided by the physical other nodes of a sweep without grafts stays avoided** (Lemma 14.9): a slide
exchanges a fresh name of its step with the host ribbon read by the bare corner of the hub and adds the slid leaf, whose
ribbons are those of the leaf, the wire of the strip of the hub, fresh names of its step and that host ribbon. -/
theorem sweepPhysX2_avoid (s : Bool) (base : ℕ) : ∀ (n k : ℕ) (fs : List FringeLeaf) (U : SlideSide) (V : GraftSide)
    (vIn : ℕ) (X : List MacroVertex) (z : ℕ), (∀ f ∈ fs, f.shore = s) → (∀ v ∈ X, ∀ p ∈ v.2, p.1 ≠ z) →
      z ≠ U.bin → z ≠ U.y₁ → (∀ f ∈ fs, ∀ x ∈ f.hostIn :: leafRibbons f, x ≠ z) →
      (∀ k' j, k ≤ k' → z ≠ sweepName base k' j) →
      ∀ v ∈ T.sweepPhysX2 s base n k fs U V vIn X, ∀ p ∈ v.2, p.1 ≠ z := by
  intro n
  induction n with
  | zero => intro k fs U V vIn X z _ hX _ _ _ _; simpa [sweepPhysX2] using hX
  | succ n ih =>
      intro k fs U V vIn X z bare hX hbin hy hfs hnew
      rcases fs with _ | ⟨f,rest⟩
      · simpa [sweepPhysX2] using hX
      have hf := bare f List.mem_cons_self
      simp only [sweepPhysX2,hf,↓reduceIte]
      refine ih (k+1) rest _ V vIn _ z (fun g hg => bare g (List.mem_cons_of_mem _ hg)) ?_ hbin
        (hnew k 0 le_rfl) (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
        (fun k' j hk => hnew k' j (by omega))
      intro v hv p hp
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
        simp only [renameNode,List.mem_map] at hp
        obtain ⟨q,hq,rfl⟩ := hp
        have hqz := hX w hw q hq
        simp only
        intro e
        by_cases h₁ : q.1 = sweepName base k 1
        · rw [h₁,Equiv.swap_apply_left] at e; exact hbin e.symm
        · by_cases h₂ : q.1 = U.bin
          · rw [h₂,Equiv.swap_apply_right] at e; exact hnew k 1 le_rfl e.symm
          · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at e; exact hqz e
      · have hp' := leaf_ports T _ v hv p hp
        have fR := hfs f List.mem_cons_self
        simp only [slideLeafBefore,leafRibbons,List.mem_cons,List.mem_append] at hp'
        intro e
        rw [e] at hp'
        rw [linkLegs_append_single] at hp'
        simp only [chainYs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
          List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp'
        rcases hp' with h | h | h | (h | h) | (h | h | h)
        · exact hnew k 1 le_rfl h
        · exact hbin h
        · exact fR z (by simp [leafRibbons,h]) rfl
        · exact fR z (by simp [leafRibbons,h]) rfl
        · exact hnew k 2 le_rfl h
        · exact fR z (by simp [leafRibbons,chainYs,h]) rfl
        · exact hy h
        · exact hnew k 3 le_rfl h

/-- The ports of the physical rest after the preparation of the black leaf petal are names below the base, the fresh
host ribbon of step 0 of the bare corner, and names of the steps 5 and 6 of the preparation of the hub. -/
theorem tag2PrepRest_ports (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b) :
    ∀ v ∈ T.tag2PrepRest M hostIn legs root stem fringe d b, ∀ p ∈ v.2,
      p.1 < b ∨ p.1 = sweepName b 0 4 ∨ ∃ j, p.1 = sweepName b 5 j ∨ p.1 = sweepName b 6 j := by
  obtain ⟨-,inB,vay,-,-,-,-,-,vy,-⟩ := blackLeaf_darts T m hostIn legs physical old root stem fringe W d bl hub
  have ayB := inB _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have restIn : ∀ v ∈ blackLeafRest T M hostIn legs [] root stem fringe d, v ∈ m.2.2 := by
    intro v hv
    have L := (blackLeaf_layout T m hostIn legs physical old root stem fringe W d bl hub).2
    rw [T.blackLeafRest_old] at L
    refine L.symm.subset ?_
    simp only [List.mem_cons,List.mem_append,hv,true_or,or_true]
  have hostAy : hostIn (M.rot (M.rot (M.face d))) < b :=
    hb _ (W.wf.ports _ (W.nodes.symm.subset (by
      simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map_of_mem ayB))))))
      (hostIn (M.rot (M.rot (M.face d))),false) (by simp [LiveMap.cornerOf,cornerNode]))
  have osyLt : ∀ x ∈ tag1OthersY M legs root d, x < b := by
    intro x hx
    have p := (rotateAt_perm (root (M.face d)) (legs (M.vertex (M.face d)))).symm
    rw [W.tag2_hry bl hub] at p
    exact hb x (W.copy_leg_names vy x (p.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))
  intro v hv p hp
  simp only [tag2PrepRest,List.mem_append,List.mem_singleton] at hv
  rcases hv with ((hv | rfl) | hv) | hv
  · exact Or.inl (hb _ (W.wf.ports v (restIn v hv) p hp))
  · simp only [copyNode,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rcases hx with rfl | rfl
    · exact Or.inl hostAy
    · exact Or.inr (Or.inl rfl)
  · rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · exact Or.inr (Or.inr ⟨0,Or.inl h⟩)
    · rw [clearChain_fst] at h
      exact Or.inl (osyLt _ (List.mem_reverse.mp h))
    · obtain ⟨j,-,e⟩ := clearChain_new_nodup b 5 _ 0 |>.2 _ h
      exact Or.inr (Or.inr ⟨j,Or.inl e⟩)
    · obtain ⟨j,-,e⟩ := clearChain_out_mem b 5 _ 0 _ h
      exact Or.inr (Or.inr ⟨j,Or.inl e⟩)
  · rcases stripChain_portCases _ _ _ v hv p hp with h | h | h | h
    · exact Or.inr (Or.inr ⟨2,Or.inr h⟩)
    · rw [clearChain_fst] at h
      have h' := List.mem_reverse.mp h
      simp only [tag1RestY,List.mem_reverse] at h'
      obtain ⟨j,e⟩ := clearChain_new_mem b 5 _ 0 _ h'
      exact Or.inr (Or.inr ⟨j,Or.inl e⟩)
    · obtain ⟨j,-,e⟩ := clearChain_new_nodup b 6 _ 2 |>.2 _ h
      exact Or.inr (Or.inr ⟨j,Or.inr e⟩)
    · obtain ⟨j,-,e⟩ := clearChain_out_mem b 6 _ 2 _ h
      exact Or.inr (Or.inr ⟨j,Or.inr e⟩)

/-- **The physical nodes written by the black leaf petal, before the renaming of its merge**: the bare corner `ay`, the
physical rest and the strips moved by the two clearings of the preparation of the hub renamed by the sweep, the leaves
slid to the hub, the grafted decoders, the chain moved by the clearing that closes the face at the hub, the COPY node of
the hub on its new legs and the detached COPY node of the leaf. -/
def tag2PhysPre (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (d b : ℕ) : List MacroVertex :=
  [cornerNode (T.L.corner (M.shore (M.face d))) (tag1SideY M legs root stem d b).r (tag1SideY M legs root stem d b).bin
      (tag1SideY M legs root stem d b).bout] ++
  (blackLeafRest T M hostIn legs [] root stem fringe d ++ T.tag1StripsAY M legs root d b ++
      T.tag1StripsBY M legs root d b).map (renameNode (tag2Track M hostIn legs root stem fringe d b)) ++
  (tag2SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
  (graftsPetal M hostIn legs root stem fringe d b).flatMap (GraftedDecoder.nodes T) ++
  stripChain (T.strip (M.shore (M.face d))) (sweepName b (tag2StepY M hostIn fringe d b) 0)
    (tag2ChainCY M hostIn legs root stem fringe d b) ++
  [copyNode T.L ((clearChain b (tag2StepY M hostIn fringe d b)
    ((tag1SideY M legs root stem d b).r :: (tag1SideY M legs root stem d b).others) 0).map (·.2.1))] ++
  (detachedPetal M hostIn legs root stem fringe d b).map (copyNode T.L)

/-- **The drawing of the black leaf petal with grafts before its merge** (Lemma 14.9): a well-formed drawing holding the
identity COPY node of the bare corner `ay`, on its two names renamed by the sweep, whose other physical nodes are those
of `tag2PhysPre`; the writer merges that COPY node away. -/
theorem tag2Write_closed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (graft : ∃ f ∈ tag1Interval M hostIn fringe d b, f.shore ≠ M.shore (M.face d)) :
    ∃ mC : Macro, mC.WellFormed ∧
      copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)] ∈ mC.2.2 ∧
      tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4) ∧
      (T.physOf mC.2.2).Perm ([copyNode T.L [tag2Track M hostIn legs root stem fringe d b
          (hostIn (M.rot (M.rot (M.face d)))),tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] ++
        T.tag2PhysPre M hostIn legs root stem fringe d b) ∧
      T.tag2Write M hostIn legs root stem fringe d b m =
        mC.mergeRegion [copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
          tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] []
          [(tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
            tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))] := by
  have hry := W.tag2_hry bl hub
  have Cl := T.tag2Close_value M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  have Dm := T.tag2Merge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry graft
  dsimp only at Cl Dm
  obtain ⟨-,wfC,-⟩ := Cl
  obtain ⟨cC,-,-,neC⟩ := Dm
  have Pst := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,X₈,St⟩ := Pst
  have rest₈ := T.tag2Prepare_restPhys M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP X₈ St
  have Sw := T.sweep2_physNodes _ b m.1.length mates _ 8 _ _ _ _ _ _ _ X₈ le_rfl St
  obtain ⟨X',Sf,phX'⟩ := Sw
  have safe := St.graft_safe T
  obtain ⟨hfs,hy,hbin⟩ := safe
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfsD
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set τ := tag2Track M hostIn legs root stem fringe d b with hτ
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
    (hostIn (M.face d)) vIn with hmS
  have sides := sweepEnd2_sides se b n 8 fs U V vIn
  obtain ⟨-,er,-,eo,eb,ebo,-,-⟩ := sides
  have bare : ¬ ∀ f ∈ fs, f.shore = se := fun h => by
    obtain ⟨f,hf,ne⟩ := graft; exact ne (h f hf)
  have stepY : tag2StepY M hostIn fringe d b = 8 + 2 * n + 1 := by
    unfold tag2StepY; exact ite_eq_right_iff.mpr fun h => absurd h bare
  -- the physical nodes at the end of the sweep
  have phS : (T.physOf mS.2.2).Perm (T.sideNodes se E.1 (hostIn (M.face d)) E.2.2 ++
      T.graftSideNodes (!se) E.2.1 E.2.2 (hostIn (M.face d)) ++ T.physOf X') := by
    have e := Sf.core.nodes
    rw [List.flatMap_nil,List.append_nil] at e
    have e' := T.physOf_perm e
    rw [T.physOf_append,T.physOf_append,T.physOf_of_phys _ (T.physNode_sideNodes _ _ _ _),
      T.physOf_of_phys _ (T.physNode_graftSideNodes _ _ _ _)] at e'
    exact e'
  have phC := T.physOf_close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length (T.physOf X') phS
  rw [er,eo,eb,ebo] at phC
  -- the physical other nodes at the end of the sweep, written out
  have gN := T.sweepGraftNodes2_perm se b n 8 fs U V vIn hfs hy hbin
  have phX : (T.physOf X').Perm ((T.tag2PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) ++
      (tag2SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T) ++
      (sweepGraftsV se b n 8 fs V.y₂ vIn).flatMap (GraftedDecoder.nodes T)) :=
    phX'.trans ((T.sweepPhysX2_perm se b n 8 fs U V vIn (T.physOf X₈)).trans
      (((rest₈.map _).append_right _).append gN))
  -- the grafted decoders after the clearing of the stem of the leaf
  have ndV : E.2.1.others.Nodup := by
    obtain ⟨l,hl,ndl,-⟩ := sweepEnd2_others se b n 8 fs U V vIn
    rw [hl]; exact ndl
  have eV : E.2.1.others = petalLegsV M hostIn legs root stem fringe d b := rfl
  have gP := T.graftsPetal_nodes M hostIn legs root stem fringe d b (eV ▸ ndV)
  -- the identity COPY node of the bare corner, renamed by the sweep
  set hy₀ := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy₀
  set hy₁ := τ (sweepName b 0 4) with hhy₁
  have idy : renameNode τ (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]) =
      copyNode T.L [hy₀,hy₁] := renameNode_copyNode_two _ _ _ _
  have restMap : (T.tag2PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) =
      (blackLeafRest T M hostIn legs [] root stem fringe d).map (renameNode τ) ++ [copyNode T.L [hy₀,hy₁]] ++
        ((T.tag1StripsAY M legs root d b).map (renameNode τ) ++
          (T.tag1StripsBY M legs root d b).map (renameNode τ)) := by
    simp only [tag2PrepRest,List.map_append,List.map_cons,List.map_nil,idy,List.append_assoc]
  rw [restMap] at phX
  set mC := T.close2 mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  have hdet : detachedPetal M hostIn legs root stem fringe d b =
      [(clearChain b (8 + 2 * n) E.2.1.others 0).map (·.2.1)] := by
    unfold detachedPetal; exact ite_eq_right_iff.mpr fun h => absurd h bare
  have hVy : V.y₂ = sweepName b 1 2 := rfl
  rw [hVy] at phX
  have p₁ : (T.physOf mC.2.2).Perm ([copyNode T.L [hy₀,hy₁]] ++ T.tag2PhysPre M hostIn legs root stem fringe d b) := by
    refine phC.trans (List.perm_iff_count.mpr fun v => ?_)
    have c₁ := phX.count_eq v
    have c₂ := gP.count_eq v
    simp only [tag2PhysPre,tag2ChainCY,stepY,hdet,List.map_append,List.map_cons,List.map_nil,
      List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc,
      ← hτ,← hse,← hU,← hfsD,← hn,← hvIn,← eV] at c₁ c₂ ⊢
    omega
  exact ⟨mC,wfC,cC,neC,p₁,rfl⟩

/-- **The drawing of the black leaf petal without grafts before its merge** (Lemma 14.9): a well-formed drawing holding
the identity COPY node of the bare corner `ay`, on its two names renamed by the sweep, whose other physical nodes are
those of `tag2PhysPre`; the writer merges that COPY node away. -/
theorem tag2WriteBare_closed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false)
    (bare : ∀ f ∈ tag1Interval M hostIn fringe d b, f.shore = M.shore (M.face d)) :
    ∃ mC : Macro, mC.WellFormed ∧
      copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)] ∈ mC.2.2 ∧
      tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4) ∧
      (T.physOf mC.2.2).Perm ([copyNode T.L [tag2Track M hostIn legs root stem fringe d b
          (hostIn (M.rot (M.rot (M.face d)))),tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] ++
        T.tag2PhysPre M hostIn legs root stem fringe d b) ∧
      T.tag2WriteBare M hostIn legs root stem fringe d b m =
        mC.mergeRegion [copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
          tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] []
          [(tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
            tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))] := by
  have hry := W.tag2_hry bl hub
  have Dm := T.tag2BareMerge_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
    T.q_nonzero bare
  dsimp only at Dm
  obtain ⟨cC,-,-,neC⟩ := Dm
  have Pst := T.tag2Prepare_state M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
  obtain ⟨-,X₈,St⟩ := Pst
  have Dc := T.tag2BareClose_data M m hostIn legs physical old root stem fringe W d bl hub b hb mates hry
    T.q_nonzero bare
    X₈ St
  dsimp only at Dc
  obtain ⟨-,-,-,-,-,wfC,-,-,-⟩ := Dc
  have rest₈ := T.tag2Prepare_restPhys M m hostIn legs physical old root stem fringe W d bl hub b hb hry oldNP X₈ St
  have Sw := T.sweep2_physNodes _ b m.1.length mates _ 8 _ _ _ _ _ _ _ X₈ le_rfl St
  obtain ⟨X',Sf,phX'⟩ := Sw
  have safe := St.graft_safe T
  obtain ⟨hfs,hy,hbin⟩ := safe
  have C₈ := St.core
  set se := M.shore (M.face d) with hse
  set U := tag1SideY M legs root stem d b with hU
  set V := leafSide (root d) (passLinks (fringe d) (stem d) (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2)) b 1
    with hV
  set fs := tag1Interval M hostIn fringe d b with hfsD
  set vIn := passIn (fringe d) (hostIn d) (hostName (M.name d)) with hvIn
  set n := fs.length with hn
  set τ := tag2Track M hostIn legs root stem fringe d b with hτ
  set E := sweepEnd2 se b n 8 fs U V vIn with hE
  set mS := T.sweep2 se b m.1.length n 8 fs (T.tag2Prepare M hostIn legs root stem fringe d b m) U V
    (hostIn (M.face d)) vIn with hmS
  have sides := sweepEnd2_sides se b n 8 fs U V vIn
  obtain ⟨-,er,-,eo,eb,ebo,-,-⟩ := sides
  have eV : E.2.1 = V := sweepEnd2_bare se b n 8 fs U V vIn bare
  have bareV : E.2.1.others = [] := by rw [eV]; rfl
  have stepY : tag2StepY M hostIn fringe d b = 8 + 2 * n := by
    unfold tag2StepY; exact ite_eq_left_iff.mpr fun h => absurd bare h
  have hdet : detachedPetal M hostIn legs root stem fringe d b = [] := by
    unfold detachedPetal; exact ite_eq_left_iff.mpr fun h => absurd bare h
  have hgr : graftsPetal M hostIn legs root stem fringe d b = [] := by
    unfold graftsPetal; rw [sweepGraftsV_bare _ _ _ _ _ _ _ bare,List.map_nil]
  -- the physical other nodes at the end of the sweep, written out
  have gN := T.sweepGraftNodes2_perm se b n 8 fs U V vIn hfs hy hbin
  rw [sweepGraftsV_bare _ _ _ _ _ _ _ bare,List.flatMap_nil] at gN
  have phX : (T.physOf X').Perm ((T.tag2PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) ++
      (tag2SlidU M hostIn legs root stem fringe d b).flatMap (FringeLeaf.nodes T)) := by
    have h := phX'.trans ((T.sweepPhysX2_perm se b n 8 fs U V vIn (T.physOf X₈)).trans
      (((rest₈.map _).append_right _).append gN))
    rwa [List.append_nil] at h
  -- the merge of the endpoint of degree two renames no physical node at the end of the sweep
  have phC := T.physOf_closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b m.1.length (8 + 2 * n) X' Sf bareV
  rw [er,eo,eb,ebo] at phC
  have noIn := Sf.others_ne_uIn T
  have y₂V : E.2.1.y₂ = sweepName b 1 2 := by rw [eV]; rfl
  have avoid : ∀ v ∈ T.sweepPhysX2 se b n 8 fs U V vIn (T.physOf X₈), ∀ p ∈ v.2, p.1 ≠ sweepName b 1 2 := by
    refine T.sweepPhysX2_avoid se b n 8 fs U V vIn _ _ bare ?_ ?_ ?_ ?_ ?_
    · intro v hv p hp e
      rcases T.tag2PrepRest_ports M m hostIn legs physical old root stem fringe W d bl hub b hb v
        (rest₈.subset hv) p hp with h | h | ⟨j,h | h⟩ <;> rw [e] at h
      · have := sweepName_ge b 1 2; omega
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
      · have := (sweepName_injective b h).1; omega
    · intro e; have := (sweepName_injective b e).1; omega
    · intro e; have := (sweepName_injective b e).1; omega
    · intro f hf x hx e
      have nd := C₈.nd
      have yIn : V.y₂ ∈ coreNames U (graftNames V) (hostIn (M.face d)) := by simp [coreNames,graftNames]
      have hx' : x ∈ hostName (M.name (M.face d)) :: fs.flatMap leafRibbons := by
        rcases List.mem_cons.mp hx with rfl | hx
        · have hi := hostPath_ins fs _ _ C₈.path
          have : f.hostIn ∈ fs.map FringeLeaf.hostIn ++ [vIn] := List.mem_append_left _ (List.mem_map_of_mem hf)
          rw [hi] at this
          rcases List.mem_cons.mp this with h | h
          · exact h ▸ List.mem_cons_self
          · obtain ⟨g,hg,eg⟩ := List.mem_map.mp h
            rw [← eg]
            exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨g,hg,List.mem_cons_self⟩)
        · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hx⟩)
      have hz : V.y₂ = x := e.symm
      exact List.disjoint_of_nodup_append nd yIn (by rw [hz]; exact hx')
    · intro k' j hk e; have := (sweepName_injective b e).1; omega
  have fixX : (T.physOf X').map (renameNode (mergeRename (stemPairs E.2.2 (hostIn (M.face d))
      [(E.2.1.y₁,E.2.1.y₂,E.2.1.ℓ,false)]))) = T.physOf X' := by
    conv_rhs => rw [← List.map_id (T.physOf X')]
    refine List.map_congr_left fun v hv => renameNode_eq_self _ v fun p hp => ?_
    refine mergeRename_off_snd _ _ fun h => ?_
    simp only [stemPairs,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h
    · exact noIn v (List.mem_of_mem_filter hv) p hp h
    · rw [y₂V] at h
      exact avoid v (phX'.subset hv) p hp h
  rw [fixX] at phC
  -- the identity COPY node of the bare corner, renamed by the sweep
  set hy₀ := τ (hostIn (M.rot (M.rot (M.face d)))) with hhy₀
  set hy₁ := τ (sweepName b 0 4) with hhy₁
  have idy : renameNode τ (copyNode T.L [hostIn (M.rot (M.rot (M.face d))),sweepName b 0 4]) =
      copyNode T.L [hy₀,hy₁] := renameNode_copyNode_two _ _ _ _
  have restMap : (T.tag2PrepRest M hostIn legs root stem fringe d b).map (renameNode τ) =
      (blackLeafRest T M hostIn legs [] root stem fringe d).map (renameNode τ) ++ [copyNode T.L [hy₀,hy₁]] ++
        ((T.tag1StripsAY M legs root d b).map (renameNode τ) ++
          (T.tag1StripsBY M legs root d b).map (renameNode τ)) := by
    simp only [tag2PrepRest,List.map_append,List.map_cons,List.map_nil,idy,List.append_assoc]
  rw [restMap] at phX
  set mC := T.closeBare mS se E.1 E.2.1 (hostIn (M.face d)) E.2.2 b (8 + 2 * n) m.1.length with hmC
  have p₁ : (T.physOf mC.2.2).Perm ([copyNode T.L [hy₀,hy₁]] ++ T.tag2PhysPre M hostIn legs root stem fringe d b) := by
    refine phC.trans (List.perm_iff_count.mpr fun v => ?_)
    have c₁ := phX.count_eq v
    simp only [tag2PhysPre,tag2ChainCY,stepY,hdet,hgr,List.map_append,List.map_cons,List.map_nil,List.flatMap_nil,
      List.count_append,List.count_cons,List.count_nil,List.cons_append,List.nil_append,List.append_assoc,
      ← hτ,← hse,← hU,← hfsD,← hn,← hvIn] at c₁ ⊢
    omega
  exact ⟨mC,wfC,cC,neC,p₁,rfl⟩

/-- **The drawing of the black leaf petal at a hub of degree at least three before its merge** (Lemma 14.9): a
well-formed drawing holding the identity COPY node of the bare corner `ay`, on its two names renamed by the sweep, whose
other physical nodes are those of `tag2PhysPre`; the writer merges that COPY node away. -/
theorem tag2WriteHub_closed (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∃ mC : Macro, mC.WellFormed ∧
      copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)] ∈ mC.2.2 ∧
      tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))) ≠
        tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4) ∧
      (T.physOf mC.2.2).Perm ([copyNode T.L [tag2Track M hostIn legs root stem fringe d b
          (hostIn (M.rot (M.rot (M.face d)))),tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] ++
        T.tag2PhysPre M hostIn legs root stem fringe d b) ∧
      T.tag2WriteHub M hostIn legs root stem fringe d b m =
        mC.mergeRegion [copyNode T.L [tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
          tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4)]] []
          [(tag2Track M hostIn legs root stem fringe d b (hostIn (M.rot (M.rot (M.face d)))),
            tag2Track M hostIn legs root stem fringe d b (sweepName b 0 4))] := by
  unfold tag2WriteHub
  split_ifs with h
  · exact T.tag2WriteBare_closed M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP h
  · push Not at h
    exact T.tag2Write_closed M m hostIn legs physical old root stem fringe W d bl hub b hb mates oldNP h

/-- **The physical nodes after the black leaf petal at a hub of degree at least three** (Lemma 14.9): those of
`tag2PhysPre`, renamed by the merge. -/
theorem tag2WriteHub_physOf (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (bl : M.BlackLeafAt d)
    (hub : M.rot (M.rot (M.face d)) ≠ M.face d) (b : ℕ) (hb : ∀ x ∈ m.2.1.map Prod.fst, x < b)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) (oldNP : ∀ v ∈ old, T.physNode v = false) :
    (T.physOf (T.tag2WriteHub M hostIn legs root stem fringe d b m).2.2).Perm
      ((T.tag2PhysPre M hostIn legs root stem fringe d b).map
        (renameNode (tag2Merge M hostIn legs root stem fringe d b))) := by
  obtain ⟨mC,-,-,-,p₁,e⟩ := T.tag2WriteHub_closed M m hostIn legs physical old root stem fringe W d bl hub b hb mates
    oldNP
  rw [e]
  exact T.physOf_mergeStep (m := mC) _ _ (fun v hv => by rw [List.mem_singleton.mp hv]; exact T.physNode_copy _) p₁

end ReplayTable

end SymPlGH.Record.Direct
