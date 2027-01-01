module

public import SymPlGH.Even.Direct.Leaf.LeafStepWords
public import SymPlGH.Even.Direct.Degree.DegreeTwoWordsA

/-!
# The leaf-labelled words of the degree-two move of case A

Lemmas 14.8, 14.23, 14.34 and 14.37. The move of case A (the contraction of the stem of `z`, the
corner pass of `x`, the clearings
of the stems of `x` and `x'` and the fusion of their corners) gives every ribbon of the new drawing a leaf-labelled
word: a ribbon of the state keeps its own, a ribbon created at or above the base reads the leaf-labelled word of its
kind (a renamed old ribbon of a passed leaf that of its original, a bundle of the pass or of a clearing the
concatenated leaf-labelled word of its crossings), and a leg carries the strand letter of the shore of `x`
(`leafTag0WriteASwept_words`).

* `LeafWordsVia.low`, `ReplayTable.leafWordsVia_of_parts`, `ReplayTable.leafTag0WriteASwept_words`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

/-- Ribbons below the base keep their leaf-labelled words when every created ribbon is at or above it. -/
theorem LeafWordsVia.low {m m' : Macro} {F : ℕ → LabelledWord → Prop} (h : LeafWordsVia m m' F) {b : ℕ}
    (hF : ∀ e w, F e w → b ≤ e) {e : ℕ} (he : e ∈ m'.2.1.map Prod.fst) (hb : e < b) :
    e ∈ m.2.1.map Prod.fst ∧ m'.leafWord e = m.leafWord e :=
  (h e he).resolve_right fun hf => by have := hF e _ hf; omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A drawing with the same word program and the same ribbon names carries the same leaf-labelled words. -/
theorem leafWordsVia_of_parts {m d d' : Macro} {F : ℕ → LabelledWord → Prop} (h₁ : d'.1 = d.1)
    (h₂ : d'.2.1 = d.2.1) (h : LeafWordsVia m d F) : LeafWordsVia m d' F := by
  intro e he
  have hw : d'.leafWord e = d.leafWord e := by simp only [Macro.leafWord, h₁, h₂]
  rw [hw]
  exact h e (by rwa [h₂] at he)

/-- **The leaf-labelled words of the drawing after the move of case A** (Lemmas 14.8, 14.23, 14.34 and 14.37): every
ribbon of the new drawing is a ribbon of the state with the same leaf-labelled word, a ribbon created by the move at or
above the base (a renamed old ribbon of a passed leaf, a bundle of the pass, a bundle or middle of a clearing, with
their leaf-labelled words), or a leg whose letters are the strand letter of the shore of `x`. -/
theorem leafTag0WriteASwept_words (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (h₁ : (rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
      (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail ≠ [])
    (h₂ : (rotateAt (root (M.face (M.degreeTwoBlack d))) (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail ≠ [])
    (b : ℕ) (hb : ∀ e ∈ m.2.1.map Prod.fst, e < b) :
    LeafWordsVia m (T.tag0WriteASwept M hostIn legs root stem fringe d b m) (fun e w =>
      (b ≤ e ∧ ((∃ e' ∈ (tag0PathA M hostIn stem fringe d).flatMap leafOld,
            e = tag0Rename M hostIn stem fringe d b e' ∧ w = m.leafWord e') ∨
        ((e = sweepName b 0 1 ∨ e = sweepName b 0 2) ∧
          w = (pathCrossings (tag0PathA M hostIn stem fringe d)).flatMap (crossLabelled m.leafWord)) ∨
        (passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d)))) (sweepName b 0 0)
            (sweepName b 0 1) (sweepName b 0 2) ≠ [] ∧
          (e = sweepName b 2 0 ∨ e = chainOut (sweepName b 2 0)
              (clearChain b 2 ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
                (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) 0) ∨
            e ∈ chainMiddles (clearChain b 2 ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
                (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) 0)) ∧
          w = (chainCross (passLinks (tag0PathA M hostIn stem fringe d) (stem (M.pair (M.rot (M.degreeTwoBlack d))))
              (sweepName b 0 0) (sweepName b 0 1) (sweepName b 0 2))).flatMap
            (crossLabelled (T.tag0PassA M hostIn legs root stem fringe d b m).leafWord)) ∨
        (stem (M.face (M.degreeTwoBlack d)) ≠ [] ∧
          (e = sweepName b 3 0 ∨ e = chainOut (sweepName b 3 0)
              (clearChain b 3 ((rotateAt (root (M.face (M.degreeTwoBlack d)))
                (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) 0) ∨
            e ∈ chainMiddles (clearChain b 3 ((rotateAt (root (M.face (M.degreeTwoBlack d)))
                (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) 0)) ∧
          w = (chainCross (stem (M.face (M.degreeTwoBlack d)))).flatMap (crossLabelled m.leafWord)))) ∨
      (w.map Prod.fst = [(T.L.strand (M.shore (M.pair (M.rot (M.degreeTwoBlack d)))),false)] ∧
        (e = sweepName b 0 0 ∨
          e ∈ (clearChain b 2 ((rotateAt (root (M.pair (M.rot (M.degreeTwoBlack d))))
            (legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d)))))).tail) 0).map (·.2.1) ∨
          e ∈ (clearChain b 3 ((rotateAt (root (M.face (M.degreeTwoBlack d)))
            (legs (M.vertex (M.face (M.degreeTwoBlack d))))).tail) 0).map (·.2.1) ∨
          e = linkEnd (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d)))))) ∧
    (∀ e ∈ chainYs (stem (M.pair (M.rot (M.degreeTwoBlack d)))),
      (T.tag0PassA M hostIn legs root stem fringe d b m).leafWord e = m.leafWord e) ∧
    (tag0PathA M hostIn stem fringe d ≠ [] → ∀ j, j = 1 ∨ j = 2 →
      (T.tag0PassA M hostIn legs root stem fringe d b m).leafWord (sweepName b 0 j) =
        (pathCrossings (tag0PathA M hostIn stem fringe d)).flatMap (crossLabelled m.leafWord)) := by
  have col := W.coloured
  obtain ⟨sZ,sPath,sX,sX',sPhys,sYs,sFixed,-,-,-,-⟩ := degreeTwo_separation T M m W.wf hostIn legs physical old
    root stem fringe W.coloured W.nodes W.phys W.ends W.copyLegs W.paths W.shored W.stemOld W.stemYs W.stemsApart
    W.leafOlds d z
  obtain ⟨-,shX',-⟩ := z.shores col W.shored
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,vzx,vzx',vxx',-⟩ := D
  have pathEq := tag0PathA_eq T M m hostIn legs physical old root stem fringe W d z
  have oldsEq := tag0PathA_leafOld T M m hostIn legs physical old root stem fringe W d z
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  set S := sweepName b with hS
  set Ox := (rotateAt (root dx) (legs (M.vertex dx))).tail with hOx
  set Ox' := (rotateAt (root dx') (legs (M.vertex dx'))).tail with hOx'
  set fs := tag0PathA M hostIn stem fringe d with hfs
  set ρz := mergeRename (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) with hρz
  set Lx₁ := passLinks fs (stem dx) (S 0 0) (S 0 1) (S 0 2) with hLx₁
  set tx := clearChain b 2 Ox 0 with htx
  set tx' := clearChain b 3 Ox' 0 with htx'
  set LR := (fringe dx ++ fringe dz).flatMap leafRibbons with hLR
  have dzx : dz ≠ dx := fun e => vzx (by rw [e])
  have inj : ∀ {a c e f : ℕ}, S a c = S e f → a = e ∧ c = f := fun h => sweepName_injective b h
  have geB : ∀ k j, b ≤ S k j := sweepName_ge b
  have lowNe : ∀ k j x, x ∈ m.2.1.map Prod.fst → S k j ≠ x := fun k j x hx h => by
    have := hb x hx; have := geB k j; omega
  -- the ribbons of the state
  obtain ⟨stX,frX⟩ := W.stem_in dxB
  obtain ⟨-,frZ⟩ := W.stem_in dzB
  obtain ⟨stX',-⟩ := W.stem_in dx'B
  have inLR : ∀ e ∈ LR, e ∈ m.2.1.map Prod.fst := by
    intro e he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    rcases List.mem_append.mp hf with hf | hf
    · exact frX f hf e he
    · exact frZ f hf e he
  have rootX : root dx ∈ linkLegs (root dx) (stem dx) := head_mem_linkLegs _ _
  have rootX' : root dx' ∈ linkLegs (root dx') (stem dx') := head_mem_linkLegs _ _
  have endX : legName (M.name dx) ∈ linkLegs (root dx) (stem dx) := by rw [← W.ends dx dxB]; exact linkEnd_mem _ _
  have endX' : legName (M.name dx') ∈ linkLegs (root dx') (stem dx') := by
    rw [← W.ends dx' dx'B]; exact linkEnd_mem _ _
  have hostX := (W.names_of_black T dxB).2
  -- the separation of the region
  have PIeq : pathInternal fs = pathInternal (fringe dx ++ fringe dz) := by rw [pathEq,pathInternal_hostIn]
  have PIsub : ∀ e ∈ pathInternal fs, e ∈ LR := fun e he => by
    rw [PIeq] at he; exact (pathInternal_sublist _).subset he
  have phys := List.nodup_append.mp sPhys
  have physL := List.nodup_append.mp phys.1
  have LLapart : ∀ a ∈ linkLegs (root dx) (stem dx), ∀ c ∈ linkLegs (root dx') (stem dx'), a ≠ c := by
    intro a ha c hc
    exact physL.2.2 a (List.mem_append_right _ ha) c (List.mem_append_right _ hc)
  have LLout : ∀ a ∈ linkLegs (root dx) (stem dx) ++ linkLegs (root dx') (stem dx'),
      a ∉ hostName (M.name dx) :: LR := by
    intro a ha h
    refine phys.2.2 a ?_ a ?_ rfl
    · rcases List.mem_append.mp ha with ha | ha
      · exact List.mem_append_left _ (List.mem_append_right _ ha)
      · exact List.mem_append_right _ (List.mem_append_right _ ha)
    · simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h ⊢
      tauto
  have notPI : ∀ a ∈ linkLegs (root dx) (stem dx) ++ linkLegs (root dx') (stem dx'),
      a ∉ hostName (M.name dx) :: pathInternal fs := by
    intro a ha h
    refine LLout a ha ?_
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (PIsub a h)
  have ysNotPI : ∀ y ∈ chainYs (stem dx) ++ chainYs (stem dx'), y ∉ hostName (M.name dx) :: pathInternal fs := by
    intro y hy h
    refine sYs y hy ?_
    rw [← PIeq]
    exact List.mem_append_right _ h
  have ysNotL : ∀ y ∈ chainYs (stem dx'), y ∉ linkLegs (root dx) (stem dx) := fun y hy h =>
    sYs y (List.mem_append_right _ hy) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have fixZ : ∀ e ∈ hostName (M.name dx) :: LR ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx)) ++
      (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')),
      e ∉ linkLegs (root dz) (stem dz) ∧ e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro e he
    refine sFixed e ?_
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he ⊢
    tauto
  -- the drawing after the contraction of `z`
  set m₀ := m.extendWords [.empty] with hm₀
  set m₁a := m₀.replaceRegion [copyNode T.L (legs (M.vertex dx))] [copyNode T.L (root dx :: Ox)] [] [] with hm₁a
  set m₁ := m₁a.replaceRegion [copyNode T.L (legs (M.vertex dx'))] [copyNode T.L (root dx' :: Ox')] [] [] with hm₁
  set mz := m₁.mergeRegion (T.stemRegion (!M.shore dx) (root dz) (hostIn dz) (hostName (M.name dz)) (stem dz))
    (linkLegs (root dz) (stem dz)) (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)) with hmz
  have h0 : NamesOK m := NamesOK.of_wellFormed W.wf
  have ok₁ : NamesOK m₁ := ((h0.extendWords _).replaceRegion _ _ _ [] List.nodup_nil (by simp) (by simp)).replaceRegion
    _ _ _ [] List.nodup_nil (by simp) (by simp)
  have hmzOK : NamesOK mz := ok₁.mergeRegion _ _ _
  have W₁ : LeafWordsVia m m₁ (fun _ _ => False) :=
    ((leafWordsVia_extendWords m h0 _ (fun _ _ => False)).trans
      ((leafWordsVia_replaceRegion m₀ _ _ [] [] List.nodup_nil (by simp)).trans
        (leafWordsVia_replaceRegion m₁a _ _ [] [] List.nodup_nil (by simp)))).mono (by simp)
  have Wz : LeafWordsVia m mz (fun _ _ => False) :=
    (W₁.trans (leafWordsVia_mergeRegion m₁ _ _ _ (fun _ _ => False))).mono (by simp)
  have nm₁ : ∀ e, e ∈ m₁.2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst := by
    intro e
    rw [hm₁,mem_names_replaceRegion,hm₁a,mem_names_replaceRegion]
    simp [hm₀,Macro.extendWords]
  have nmz : ∀ e, e ∈ mz.2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ linkLegs (root dz) (stem dz) ∧
      e ∉ (stemPairs (hostIn dz) (hostName (M.name dz)) (stem dz)).map Prod.snd := by
    intro e; rw [hmz,Macro.mem_names_mergeRegion,nm₁]
  have wz : ∀ e ∈ mz.2.1.map Prod.fst, mz.leafWord e = m.leafWord e := fun e he =>
    ((Wz e he).resolve_right id).2
  have inMz : ∀ e ∈ hostName (M.name dx) :: LR ++ (linkLegs (root dx) (stem dx) ++ chainYs (stem dx)) ++
      (linkLegs (root dx') (stem dx') ++ chainYs (stem dx')), e ∈ m.2.1.map Prod.fst → e ∈ mz.2.1.map Prod.fst :=
    fun e he hm => (nmz e).mpr ⟨hm,fixZ e he⟩
  have mzSub : ∀ e ∈ mz.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst := fun e he => ((nmz e).mp he).1
  -- the pass
  set σ : ℕ → ℕ := tag0Rename M hostIn stem fringe d b with hσ
  have ndOld : (fs.flatMap leafOld).Nodup := by
    rw [oldsEq]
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
  have oldsLR : ∀ e ∈ fs.flatMap leafOld, e ∈ LR := by
    intro e he
    rw [oldsEq] at he
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨f,hf,leafOld_mem_ribbons f e he⟩
  have inOld : ∀ e ∈ fs.flatMap leafOld, e ∈ mz.2.1.map Prod.fst := fun e he =>
    inMz e (by simp only [List.mem_append,List.mem_cons]; exact Or.inl (Or.inl (Or.inr (oldsLR e he))))
      (inLR e (oldsLR e he))
  have inPI : ∀ e ∈ hostName (M.name dx) :: pathInternal fs, e ∈ mz.2.1.map Prod.fst := by
    intro e he
    have he' : e ∈ hostName (M.name dx) :: LR := by
      rcases List.mem_cons.mp he with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (PIsub e h)
    refine inMz e (List.mem_append_left _ (List.mem_append_left _ he')) ?_
    rcases List.mem_cons.mp he' with h | h
    · rw [h]; exact hostX
    · exact inLR e h
  have ℓeq : linkEnd (root dx) (stem dx) = legName (M.name dx) := W.ends dx dxB
  have inℓ : linkEnd (root dx) (stem dx) ∈ mz.2.1.map Prod.fst := by
    rw [ℓeq]
    exact inMz _ (by simp only [List.mem_append]; exact Or.inl (Or.inr (Or.inl endX))) (W.names_of_black T dxB).1
  have freshNew : ∀ x ∈ (fs.flatMap leafOld).map σ ++ [S 0 0,S 0 1,S 0 2], x ∉ mz.2.1.map Prod.fst := by
    intro x hx hm
    have hm' := mzSub x hm
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨e,-,h⟩ := List.mem_map.mp h; exact lowNe _ _ _ hm' h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> exact lowNe _ _ _ hm' h.symm
  have ndPI : (hostName (M.name dx) :: pathInternal fs).Nodup := by
    have sub : (hostName (M.name dx) :: pathInternal fs).Sublist (hostName (M.name dx) :: LR) := by
      refine List.Sublist.cons_cons _ ?_
      rw [PIeq]; exact pathInternal_sublist _
    exact sPath.sublist sub
  have nd₀ : ((fs.flatMap leafOld).map σ ++ [S 0 0,S 0 1,S 0 2]).Nodup := by
    refine List.nodup_append.mpr ⟨ndOld.map fun a c h => tag0Rename_injective M hostIn stem fringe d b h,
      (show ([0,1,2].map (S 0)).Nodup from List.Nodup.map (fun a c h => (inj h).2) (by decide)),?_⟩
    intro a ha c hc e
    subst e
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h | h | h <;> have := (inj h).2 <;> omega
  have ndPass :
      ((fs.flatMap leafOld).map σ ++ (S 0 0 :: S 0 1 :: S 0 2 :: (hostName (M.name dx) :: pathInternal fs))).Nodup := by
    have p : ((fs.flatMap leafOld).map σ ++ (S 0 0 :: S 0 1 :: S 0 2 :: (hostName (M.name dx) :: pathInternal fs))).Perm
        (((fs.flatMap leafOld).map σ ++ [S 0 0,S 0 1,S 0 2]) ++ (hostName (M.name dx) :: pathInternal fs)) := by
      simp only [List.append_assoc,List.cons_append,List.nil_append]; exact List.Perm.refl _
    refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨nd₀,ndPI,fun a ha c hc e => ?_⟩)
    subst e
    exact freshNew a ha (inPI a hc)
  obtain ⟨okProgram,WP⟩ := T.leafPassOpt_words mz hmzOK (M.shore dx) σ fs (linkEnd (root dx) (stem dx)) (hostIn dx)
    (ρz (hostIn dx')) (hostName (M.name dx)) (S 0 0) (S 0 1) (S 0 2) m.1.length freshNew ndPass inPI inOld inℓ
  obtain ⟨PK1,PK2⟩ := T.passOpt_names mz (M.shore dx) σ fs (linkEnd (root dx) (stem dx)) (hostIn dx)
    (ρz (hostIn dx')) (hostName (M.name dx)) (S 0 0) (S 0 1) (S 0 2) m.1.length
  set mP := T.passOpt mz (M.shore dx) σ fs (linkEnd (root dx) (stem dx)) (hostIn dx)
    (ρz (hostIn dx')) (hostName (M.name dx)) (S 0 0) (S 0 1) (S 0 2) m.1.length with hmP
  have mPeq : T.tag0PassA M hostIn legs root stem fringe d b m = mP := rfl
  have WmP := Wz.trans WP
  have namesP : ∀ x ∈ mP.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ ∃ j, x = S 0 j := by
    intro x hx
    rcases WmP x hx with ⟨h,-⟩ | (h | h)
    · exact Or.inl h
    · exact h.elim
    · rcases h with ⟨e',-,h,-⟩ | ⟨h,-⟩ | ⟨(h | h),-⟩
      · exact Or.inr ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩
      · exact Or.inr ⟨_,h⟩
  have lowP : ∀ e ∈ mP.2.1.map Prod.fst, e < b → mP.leafWord e = m.leafWord e := fun e he hl =>
    (WmP.low (b := b) (fun e w hf => by
      rcases hf with hf | hf
      · exact hf.elim
      · rcases hf with ⟨e',-,h,-⟩ | ⟨h,-⟩ | ⟨(h | h),-⟩ <;> rw [h] <;> exact geB _ _) he hl).2
  -- the clearing of `x`
  obtain ⟨nd₂,in₂⟩ := clearNames_props b 2 Ox h₁
  obtain ⟨nd₃,in₃⟩ := clearNames_props b 3 Ox' h₂
  simp only [← hS] at nd₂ in₂ nd₃ in₃
  have freshP : ∀ k j, k ≠ 0 → S k j ∉ mP.2.1.map Prod.fst := by
    intro k j hk hm
    rcases namesP _ hm with h | ⟨j',h⟩
    · exact lowNe _ _ _ h rfl
    · exact hk (inj h).1
  have ndLX : (linkLegs (root dx) (stem dx)).Nodup :=
    ((List.nodup_append.mp sX).2.1).sublist (List.sublist_append_left _ _)
  have ndLX' : (linkLegs (root dx') (stem dx')).Nodup :=
    ((List.nodup_append.mp sX').2.1).sublist (List.sublist_append_left _ _)
  have rootNotTail : root dx ∉ (linkLegs (root dx) (stem dx)).tail := by
    have := ndLX
    rw [linkLegs_eq_cons_tail] at this
    exact (List.nodup_cons.mp this).1
  have tailX : ∀ e ∈ (linkLegs (root dx) Lx₁).tail, e ∈ (linkLegs (root dx) (stem dx)).tail ∨ e = S 0 0 := by
    intro e he
    rw [linkLegs_tail_map] at he
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    rw [hLx₁] at hl
    unfold passLinks at hl
    split_ifs at hl
    · left; rw [linkLegs_tail_map]; exact List.mem_map_of_mem hl
    · rcases List.mem_append.mp hl with hl | hl
      · left; rw [linkLegs_tail_map]; exact List.mem_map_of_mem hl
      · right; rw [List.mem_singleton] at hl; subst hl; rfl
  have rootOut : root dx ∉ (linkLegs (root dx) Lx₁).tail.dropLast := by
    intro h
    rcases tailX _ (List.dropLast_subset _ h) with h | h
    · exact rootNotTail h
    · exact lowNe _ _ _ (stX _ (List.mem_append_left _ rootX)) h.symm
  have inRoot : root dx ∈ mP.2.1.map Prod.fst :=
    PK1 _ (inMz _ (by simp only [List.mem_append]; exact Or.inl (Or.inr (Or.inl rootX)))
      (stX _ (List.mem_append_left _ rootX))) (notPI _ (List.mem_append_left _ rootX))
  have inYs : ∀ y ∈ chainYs (stem dx), y ∈ mP.2.1.map Prod.fst := fun y hy =>
    PK1 _ (inMz _ (by simp only [List.mem_append]; exact Or.inl (Or.inr (Or.inr hy)))
      (stX _ (List.mem_append_right _ hy))) (ysNotPI y (List.mem_append_left _ hy))
  have inCross : ∀ e ∈ (chainCross Lx₁).map Prod.fst, e ∈ mP.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    have yOf : ∀ l ∈ stem dx, linkOuter l ∈ chainYs (stem dx) := fun l hl => by
      rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    rw [hLx₁] at hl
    unfold passLinks at hl
    split_ifs at hl with hfs'
    · exact inYs _ (yOf l hl)
    · rcases List.mem_append.mp hl with hl | hl
      · exact inYs _ (yOf l hl)
      · rw [List.mem_singleton] at hl; subst hl
        exact PK2 hfs' _ (by simp [linkOuter])
  obtain ⟨jB',hjB'⟩ := in₂ (chainOut (S 2 0) tx) (List.mem_cons_of_mem _ List.mem_cons_self)
  have nd₂' := List.nodup_cons.mp nd₂
  have nd₂'' := List.nodup_cons.mp nd₂'.2
  have tsFresh : ∀ x ∈ tx.map (·.2.1) ++ chainMiddles tx, x ∉ mP.2.1.map Prod.fst ∧ x ≠ S 2 0 ∧
      x ≠ chainOut (S 2 0) tx := by
    intro x hx
    obtain ⟨j,hj⟩ := in₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    refine ⟨by rw [hj]; exact freshP _ _ (by omega),fun h => nd₂'.1 (by rw [← h]; exact List.mem_cons_of_mem _ hx),
      fun h => nd₂''.1 (by rw [← h]; exact hx)⟩
  obtain ⟨ok₂,WX⟩ := T.leafClearOpt_words mP okProgram (M.shore dx) (root dx) Lx₁ tx (S 2 0) (chainOut (S 2 0) tx)
    m.1.length inRoot rootOut inCross (freshP _ _ (by omega)) (by rw [hjB']; exact freshP _ _ (by omega))
    (fun h => nd₂'.1 (List.mem_cons.mpr (Or.inl h))) tsFresh nd₂''.2
  have rootLow : ∀ k j, S k j ≠ root dx := fun k j => lowNe k j _ (stX _ (List.mem_append_left _ rootX))
  obtain ⟨XK1,XK2⟩ := T.clearOpt_names mP (M.shore dx) (root dx) Lx₁ tx (S 2 0) (chainOut (S 2 0) tx) m.1.length
    (rootLow 2 0) (by rw [hjB']; exact rootLow 2 jB')
  set m₂ := T.clearOpt mP (M.shore dx) (root dx) Lx₁ tx (S 2 0) (chainOut (S 2 0) tx) m.1.length with hm₂
  have Wm₂ := WmP.trans WX
  have clsX : ∀ e w, ((Lx₁ ≠ [] ∧ (e = S 2 0 ∨ e = chainOut (S 2 0) tx ∨ e ∈ chainMiddles tx) ∧
      w = (chainCross Lx₁).flatMap (crossLabelled mP.leafWord)) ∨
      (Lx₁ ≠ [] ∧ e ∈ tx.map (·.2.1) ∧ w = mP.leafWord (root dx))) →
      ∃ j, e = S 2 j := by
    intro e w h
    rcases h with ⟨-,h,-⟩ | ⟨-,h,-⟩
    · rcases h with h | h | h
      · exact ⟨0,h⟩
      · exact ⟨jB',h.trans hjB'⟩
      · exact in₂ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    · exact in₂ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  have names₂ : ∀ x ∈ m₂.2.1.map Prod.fst, x ∈ m.2.1.map Prod.fst ∨ ∃ k j, k ≠ 1 ∧ k < 3 ∧ x = S k j := by
    intro x hx
    rcases WX x hx with ⟨h,-⟩ | h
    · rcases namesP x h with h | ⟨j,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨0,j,by omega,by omega,h⟩
    · obtain ⟨j,h⟩ := clsX x _ h; exact Or.inr ⟨2,j,by omega,by omega,h⟩
  have low₂ : ∀ e ∈ m₂.2.1.map Prod.fst, e < b → m₂.leafWord e = m.leafWord e := fun e he hl =>
    (Wm₂.low (b := b) (fun e w hf => by
      rcases hf with (hf | hf) | hf
      · exact hf.elim
      · rcases hf with ⟨e',-,h,-⟩ | ⟨h,-⟩ | ⟨(h | h),-⟩ <;> rw [h] <;> exact geB _ _
      · obtain ⟨j,h⟩ := clsX e w hf; rw [h]; exact geB _ _) he hl).2
  -- the clearing of `x'`
  have freshM₂ : ∀ k j, 3 ≤ k → S k j ∉ m₂.2.1.map Prod.fst := by
    intro k j hk hm
    rcases names₂ _ hm with h | ⟨k',j',-,hk',h⟩
    · exact lowNe _ _ _ h rfl
    · have := (inj h).1; omega
  have notTailX : ∀ e, e ∈ m.2.1.map Prod.fst → e ∉ linkLegs (root dx) (stem dx) →
      e ∉ (linkLegs (root dx) Lx₁).tail.dropLast := by
    intro e hm hn h
    rcases tailX _ (List.dropLast_subset _ h) with h | h
    · exact hn (List.mem_of_mem_tail h)
    · exact lowNe _ _ _ hm h.symm
  have inRoot' : root dx' ∈ m₂.2.1.map Prod.fst := by
    have hm := stX' _ (List.mem_append_left _ rootX')
    refine XK1 _ (PK1 _ (inMz _ (by simp only [List.mem_append]; exact Or.inr (Or.inl rootX')) hm)
      (notPI _ (List.mem_append_right _ rootX'))) (fun h => LLapart _ rootX _ rootX' h.symm)
      (notTailX _ hm (fun h => LLapart _ h _ rootX' rfl))
  have rootNotTail' : root dx' ∉ (linkLegs (root dx') (stem dx')).tail := by
    have := ndLX'
    rw [linkLegs_eq_cons_tail] at this
    exact (List.nodup_cons.mp this).1
  have inCross' : ∀ e ∈ (chainCross (stem dx')).map Prod.fst, e ∈ m₂.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    have hy : linkOuter l ∈ chainYs (stem dx') := by
      rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
    have hm := stX' _ (List.mem_append_right _ hy)
    exact XK1 _ (PK1 _ (inMz _ (by simp only [List.mem_append]; exact Or.inr (Or.inr hy)) hm)
      (ysNotPI _ (List.mem_append_right _ hy))) (fun h => ysNotL _ hy (h ▸ rootX))
      (notTailX _ hm (ysNotL _ hy))
  obtain ⟨jC',hjC'⟩ := in₃ (chainOut (S 3 0) tx') (List.mem_cons_of_mem _ List.mem_cons_self)
  have nd₃' := List.nodup_cons.mp nd₃
  have nd₃'' := List.nodup_cons.mp nd₃'.2
  have tsFresh' : ∀ x ∈ tx'.map (·.2.1) ++ chainMiddles tx', x ∉ m₂.2.1.map Prod.fst ∧ x ≠ S 3 0 ∧
      x ≠ chainOut (S 3 0) tx' := by
    intro x hx
    obtain ⟨j,hj⟩ := in₃ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    refine ⟨by rw [hj]; exact freshM₂ _ _ le_rfl,fun h => nd₃'.1 (by rw [← h]; exact List.mem_cons_of_mem _ hx),
      fun h => nd₃''.1 (by rw [← h]; exact hx)⟩
  obtain ⟨ok₃,WX'⟩ := T.leafClearOpt_words m₂ ok₂ (M.shore dx) (root dx') (stem dx') tx' (S 3 0) (chainOut (S 3 0) tx')
    m.1.length inRoot' (fun h => rootNotTail' (List.dropLast_subset _ h)) inCross' (freshM₂ _ _ le_rfl)
    (by rw [hjC']; exact freshM₂ _ _ le_rfl) (fun h => nd₃'.1 (List.mem_cons.mpr (Or.inl h))) tsFresh' nd₃''.2
  have rootLow' : ∀ k j, S k j ≠ root dx' := fun k j => lowNe k j _ (stX' _ (List.mem_append_left _ rootX'))
  obtain ⟨XK'1,-⟩ := T.clearOpt_names m₂ (M.shore dx) (root dx') (stem dx') tx' (S 3 0) (chainOut (S 3 0) tx')
    m.1.length (rootLow' 3 0) (by rw [hjC']; exact rootLow' 3 jC')
  set m₃ := T.clearOpt m₂ (M.shore dx) (root dx') (stem dx') tx' (S 3 0) (chainOut (S 3 0) tx') m.1.length with hm₃
  have clsX' : ∀ e w, ((stem dx' ≠ [] ∧ (e = S 3 0 ∨ e = chainOut (S 3 0) tx' ∨ e ∈ chainMiddles tx') ∧
      w = (chainCross (stem dx')).flatMap (crossLabelled m₂.leafWord)) ∨
      (stem dx' ≠ [] ∧ e ∈ tx'.map (·.2.1) ∧ w = m₂.leafWord (root dx'))) → ∃ j, e = S 3 j := by
    intro e w h
    rcases h with ⟨-,h,-⟩ | ⟨-,h,-⟩
    · rcases h with h | h | h
      · exact ⟨0,h⟩
      · exact ⟨jC',h.trans hjC'⟩
      · exact in₃ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    · exact in₃ e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
  -- the fusion
  set ℓA := linkEnd (root dx) Lx₁ with hℓA
  have ℓAcases : (fs = [] ∧ ℓA = legName (M.name dx)) ∨ (fs ≠ [] ∧ ℓA = S 0 0) := by
    rw [hℓA,hLx₁,linkEnd_passLinks]
    by_cases hfs : fs = []
    · exact Or.inl ⟨hfs,by rw [ite_eq_left hfs]; exact ℓeq⟩
    · exact Or.inr ⟨hfs,by rw [ite_eq_right_iff.mpr fun h => absurd h hfs]⟩
  have ℓAin : ℓA ∈ linkLegs (root dx) (stem dx) ∨ ℓA = S 0 0 := by
    rcases ℓAcases with ⟨-,h⟩ | ⟨-,h⟩
    · exact Or.inl (h ▸ endX)
    · exact Or.inr h
  have ℓAne : ∀ e ∈ linkLegs (root dx') (stem dx'), ℓA ≠ e := by
    intro e he h
    rcases ℓAin with h' | h'
    · exact LLapart _ h' _ he h
    · exact lowNe _ _ _ (stX' _ (List.mem_append_left _ he)) (h'.symm.trans h)
  have inℓA₂ : ℓA ∈ m₂.2.1.map Prod.fst := by
    rcases ℓAcases with ⟨hfs,h⟩ | ⟨hfs,h⟩
    · have inProgram : ℓA ∈ mP.2.1.map Prod.fst := by
        rw [h]; rw [ℓeq] at inℓ
        exact PK1 _ inℓ (notPI _ (List.mem_append_left _ endX))
      by_cases hL : Lx₁ = []
      · have : m₂ = mP := by rw [hm₂]; unfold clearOpt; rw [ite_eq_left hL]
        rw [this]; exact inProgram
      · have stemNe : stem dx ≠ [] := by
          intro hs; apply hL; rw [hLx₁]; unfold passLinks; rw [ite_eq_left hfs]; exact hs
        have LxEq : Lx₁ = stem dx := by rw [hLx₁]; unfold passLinks; rw [ite_eq_left hfs]
        refine XK1 _ inProgram ?_ ?_
        · rw [h,← ℓeq]
          intro he
          apply rootNotTail
          rw [linkLegs_tail_map,← he]
          exact linkEnd_mem_tail _ _ stemNe
        · rw [hℓA,LxEq]
          exact linkEnd_not_tail_dropLast _ _ ndLX
    · have Lne : Lx₁ ≠ [] := by rw [hLx₁]; unfold passLinks; rw [ite_eq_right hfs]; simp
      refine XK1 _ (by rw [h]; exact PK2 hfs _ (by simp)) (by rw [h]; exact rootLow 0 0) ?_
      rw [h]
      intro hm
      rcases tailX _ (List.dropLast_subset _ hm) with h' | h'
      · exact lowNe _ _ _ (stX _ (List.mem_append_left _ (List.mem_of_mem_tail h'))) rfl
      · have e₁ : linkLegs (root dx) Lx₁ = linkLegs (root dx) (stem dx) ++ [S 0 0] := by
          rw [hLx₁]; unfold passLinks; rw [ite_eq_right hfs]; exact linkLegs_append_single _ _ _ _ _ _
        rw [e₁,List.tail_append_of_ne_nil (by rw [linkLegs_eq_cons_tail]; simp),List.dropLast_concat] at hm
        exact lowNe _ _ _ (stX _ (List.mem_append_left _ (List.mem_of_mem_tail hm))) rfl
  have inℓA : ℓA ∈ m₃.2.1.map Prod.fst :=
    XK'1 _ inℓA₂ (ℓAne _ rootX') (fun h => ℓAne _ (List.mem_of_mem_tail (List.dropLast_subset _ h)) rfl)
  have ne : ℓA ≠ linkEnd (root dx') (stem dx') := ℓAne _ (linkEnd_mem _ _)
  have FU := leafFuse_words m₃ ok₃ [copyNode T.L (linkEnd (root dx) Lx₁ :: clearOthers Lx₁ Ox tx),
      copyNode T.L (linkEnd (root dx') (stem dx') :: clearOthers (stem dx') Ox' tx'),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (ρz (hostIn dx')),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))]
    [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx')),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (hostName (M.name dx'))]
    ℓA (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) inℓA ne
  set Xf := m₃.replaceRegion [copyNode T.L (linkEnd (root dx) Lx₁ :: clearOthers Lx₁ Ox tx),
      copyNode T.L (linkEnd (root dx') (stem dx') :: clearOthers (stem dx') Ox' tx'),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (ρz (hostIn dx')),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx') (stem dx')) (ρz (hostIn dx')) (hostName (M.name dx'))]
    [copyNode T.L (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx')),
      cornerNode (T.L.corner (M.shore dx)) (linkEnd (root dx) Lx₁) (passIn fs (hostIn dx) (hostName (M.name dx)))
        (hostName (M.name dx'))]
    [ℓA,linkEnd (root dx') (stem dx'),ρz (hostIn dx')] [(ℓA,(m₃.2.1.lookup ℓA).getD 0)] with hXf
  have eqd : T.tag0WriteASwept M hostIn legs root stem fringe d b m =
      (T.permCopy Xf (linkEnd (root dx) Lx₁ :: (clearOthers Lx₁ Ox tx ++ clearOthers (stem dx') Ox' tx'))
        (linkEnd (root dx) Lx₁ :: (clearOthers (stem dx') Ox' tx' ++ clearOthers Lx₁ Ox tx))).rename
      (Equiv.swap ℓA (linkEnd (root dx') (stem dx'))) := rfl
  have aux₁ : ∀ e ∈ chainYs (stem dx),
      (T.tag0PassA M hostIn legs root stem fringe d b m).leafWord e = m.leafWord e :=
    fun e he => by rw [mPeq]; exact lowP e (inYs e he) (hb _ (stX _ (List.mem_append_right _ he)))
  have aux₂ : fs ≠ [] → ∀ j, j = 1 ∨ j = 2 →
      (T.tag0PassA M hostIn legs root stem fringe d b m).leafWord (S 0 j) =
        (pathCrossings fs).flatMap (crossLabelled m.leafWord) := by
    intro hfs j hj
    rw [mPeq]
    have inProgram : S 0 j ∈ mP.2.1.map Prod.fst := PK2 hfs _ (by rcases hj with rfl | rfl <;> simp)
    rcases WP _ inProgram with ⟨hz,-⟩ | hc
    · exact absurd (mzSub _ hz) (fun hm => lowNe _ _ _ hm rfl)
    · rcases hc with ⟨e',-,he,-⟩ | ⟨he,-⟩ | ⟨-,hw⟩
      · exact absurd (inj he).2 (by omega)
      · exact absurd (inj he).2 (by omega)
      · rw [hw]
        exact flatMap_crossLabelled_congr fun p hp =>
          wz p.1 (inOld p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp)))
  refine ⟨?_,aux₁,aux₂⟩
  rw [eqd]
  refine leafWordsVia_of_parts (d := Xf.rename (Equiv.swap ℓA (linkEnd (root dx') (stem dx'))))
    (by simp [Macro.rename, permCopy, Macro.replaceRegion]) (by simp [Macro.rename, permCopy, Macro.replaceRegion]) ?_
  rw [hXf]
  -- the letters of the leg of the fused corner
  have wℓA : (m₃.leafWord ℓA).map Prod.fst = [(T.L.strand (M.shore dx),false)] := by
    have s₃ : m₃.leafWord ℓA = m₂.leafWord ℓA := by
      rcases WX' ℓA inℓA with ⟨-,h⟩ | h
      · exact h
      · obtain ⟨j,hj⟩ := clsX' _ _ h
        rcases ℓAin with h' | h'
        · exact absurd hj.symm (lowNe _ _ _ (stX _ (List.mem_append_left _ h')))
        · exact absurd ((inj (hj.symm.trans h')).1) (by omega)
    have s₂ : m₂.leafWord ℓA = mP.leafWord ℓA := by
      rcases WX ℓA inℓA₂ with ⟨-,h⟩ | h
      · exact h
      · obtain ⟨j,hj⟩ := clsX _ _ h
        rcases ℓAin with h' | h'
        · exact absurd hj.symm (lowNe _ _ _ (stX _ (List.mem_append_left _ h')))
        · exact absurd ((inj (hj.symm.trans h')).1) (by omega)
    rw [s₃,s₂]
    rcases ℓAcases with ⟨hfs,h⟩ | ⟨hfs,h⟩
    · have hm := (W.names_of_black T dxB).1
      have inProgram : legName (M.name dx) ∈ mP.2.1.map Prod.fst := by
        rw [ℓeq] at inℓ; exact PK1 _ inℓ (notPI _ (List.mem_append_left _ endX))
      rw [h,lowP _ inProgram (hb _ hm),Macro.map_fst_leafWord]
      exact W.legWord T dxB
    · have inProgram : S 0 0 ∈ mP.2.1.map Prod.fst := PK2 hfs _ (by simp)
      rw [h]
      rcases WP _ inProgram with ⟨hz,-⟩ | hc
      · exact absurd (mzSub _ hz) (fun hm => lowNe _ _ _ hm rfl)
      · rcases hc with ⟨e',-,he,-⟩ | ⟨-,hw⟩ | ⟨hB,-⟩
        · exact absurd (inj he).2 (by omega)
        · rw [hw,wz _ inℓ,ℓeq,Macro.map_fst_leafWord]; exact W.legWord T dxB
        · rcases hB with hB | hB <;> exact absurd (inj hB).2 (by omega)
  refine ((Wm₂.trans WX').trans FU.2).mono ?_
  intro e w h
  rcases h with (((hF | hP) | hX) | hX') | hU
  · exact hF.elim
  · rcases hP with ⟨e',he',he,hw⟩ | ⟨hg,hw⟩ | ⟨hB,hw⟩
    · exact Or.inl ⟨by rw [he]; exact geB _ _,Or.inl ⟨e',he',he,by rw [hw]; exact wz e' (inOld e' he')⟩⟩
    · right; refine ⟨?_,Or.inl hg⟩
      rw [hw,wz _ inℓ,ℓeq,Macro.map_fst_leafWord]; exact W.legWord T dxB
    · refine Or.inl ⟨by rcases hB with h | h <;> rw [h] <;> exact geB _ _,Or.inr (Or.inl ⟨hB,?_⟩)⟩
      rw [hw]
      exact flatMap_crossLabelled_congr fun p hp =>
        wz p.1 (inOld p.1 ((pathCrossings_perm fs).subset (List.mem_map_of_mem hp)))
  · rcases hX with ⟨hL,he,hw⟩ | ⟨hL,he,hw⟩
    · obtain ⟨j,hj⟩ := clsX e w (Or.inl ⟨hL,he,hw⟩)
      refine Or.inl ⟨by rw [hj]; exact geB _ _,Or.inr (Or.inr (Or.inl ⟨hL,he,?_⟩))⟩
      rw [mPeq]; exact hw
    · right; refine ⟨?_,Or.inr (Or.inl he)⟩
      rw [hw,lowP _ inRoot (hb _ (stX _ (List.mem_append_left _ rootX))),Macro.map_fst_leafWord]
      exact (W.chains dx dxB).1 _ rootX
  · rcases hX' with ⟨hL,he,hw⟩ | ⟨hL,he,hw⟩
    · obtain ⟨j,hj⟩ := clsX' e w (Or.inl ⟨hL,he,hw⟩)
      refine Or.inl ⟨by rw [hj]; exact geB _ _,Or.inr (Or.inr (Or.inr ⟨hL,he,?_⟩))⟩
      rw [hw]
      refine flatMap_crossLabelled_congr fun p hp =>
        low₂ p.1 (inCross' p.1 (List.mem_map_of_mem hp)) (hb _ ?_)
      have he : p.1 ∈ (chainCross (stem dx')).map Prod.fst := List.mem_map_of_mem hp
      simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
      obtain ⟨l,hl,hle⟩ := he
      have hy : linkOuter l ∈ chainYs (stem dx') := by
        rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩
      rw [← hle]
      exact stX' _ (List.mem_append_right _ hy)
    · right; refine ⟨?_,Or.inr (Or.inr (Or.inl he))⟩
      rw [hw,low₂ _ inRoot' (hb _ (stX' _ (List.mem_append_left _ rootX'))),← shX',Macro.map_fst_leafWord]
      exact (W.chains dx' dx'B).1 _ rootX'
  · obtain ⟨he,hw⟩ := hU
    right; exact ⟨by rw [hw]; exact wℓA,Or.inr (Or.inr (Or.inr he))⟩

end ReplayTable

end SymPlGH.Record.Direct
