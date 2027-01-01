module

public import SymPlGH.Even.Direct.White.WhiteBigonChordWF

/-!
# The ribbons of the drawing after the move on a white bigon read as one chord

Theorem 14.10 and Lemma 14.23. In a written state the drawing after
the move is well formed (`tag3WriteChord_wellFormed`). Every ribbon of it below the base of the state is a ribbon of
the drawing before the move with the same word; above the base lie the new `Y` ribbons, which carry the word of the
outer ribbon `e₃` of the deleted `Q` stem, and new legs, which carry a strand letter (`tag3WriteChord_ribbons`). The
renamed leg of the corner of a dart of the segment, its leg name and the new legs of its fringe leaves carry the words
of the legs they replace (`tag3WriteChord_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

/-- The corner of the `k`-th fringe leaf of a block is a corner of the block. -/
theorem fringeTerm_mem_fringeTerms (base : ℕ) : ∀ (j : ℕ) (fs : List FringeLeaf) (k : ℕ) (f : FringeLeaf),
    fs[k]? = some f → fringeTerm base (j + k) f ∈ fringeTerms base j fs
  | _, [], _, _, h => by simp at h
  | j, f' :: fs, 0, f, h => by
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      simp [fringeTerms]
  | j, _ :: fs, k+1, f, h => by
      simp only [List.getElem?_cons_succ] at h
      rw [show j + (k+1) = j + 1 + k by omega]
      simp only [fringeTerms]
      exact List.mem_cons_of_mem _ (fringeTerm_mem_fringeTerms base (j+1) fs k f h)

/-- **The corners of the darts of a run and of their fringe leaves are corners of its segment.** -/
theorem chordTerms_mem_of (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base : ℕ) :
    ∀ (j : ℕ) (run : List ℕ), run.Nodup → ∀ o ∈ run,
      liveTerm M base (chordIdx fringe j run o) o ∈ chordTerms M fringe base j run ∧
      ∀ (k : ℕ) (f : FringeLeaf), (fringe o)[k]? = some f →
        fringeTerm base (chordIdx fringe j run o + 1 + k) f ∈ chordTerms M fringe base j run
  | _, [], _, _, h => absurd h List.not_mem_nil
  | j, o' :: run, nd, o, h => by
      by_cases e : o' = o
      · subst e
        rw [chordIdx_head]
        refine ⟨by simp [chordTerms],fun k f hk => ?_⟩
        simp only [chordTerms]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ (fringeTerm_mem_fringeTerms base (j+1) _ k f hk))
      · have h' : o ∈ run := (List.mem_cons.mp h).resolve_left (Ne.symm e)
        rw [chordIdx_tail fringe j o' o run e]
        obtain ⟨h₁,h₂⟩ := chordTerms_mem_of M fringe base _ run (List.nodup_cons.mp nd).2 o h'
        refine ⟨?_,fun k f hk => ?_⟩
        · simp only [chordTerms]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ h₁)
        · simp only [chordTerms]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (h₂ k f hk))

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The hypotheses of the writer in a written state** (Theorem 14.10): the prepared drawing is
well formed, the segment
ends at the host ribbon read by the deleted `Q`, the old region is a part of the prepared drawing, the names of the
unfolding are new, the roots of the deleted corners are legs of the COPY nodes, and the names of the segment and of
the chord are distinct. -/
theorem chordSeg_writer (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (chordPrepared M fringe base d m).WellFormed ∧
    segFinish base (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d) = hostIn (M.bigonQ d) ∧
    (segCorners T.L (hostName (M.name (M.face (M.bigonQ d)))) (chordRest M fringe base d) ++
      T.chordOld ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
        ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) Oold
        (chordNamesOf M hostIn root d e₁ u w e₃ base)).Subperm (chordPrepared M fringe base d m).2.2 ∧
    (∀ t ∈ liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d,
      t.ℓ ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.x ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.yo ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.y ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst) ∧
    root (M.bigonP d) ∈ (legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d) ∧
    root (M.bigonQ d) ∈ (legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d) ∧
    ((base + 3) :: e₃ :: hostIn (M.bigonP d) :: w :: base ::
      (liveTerm M base 0 (M.face (M.bigonQ d)) :: chordRest M fringe base d).flatMap SegTerm.names).Nodup := by
  obtain ⟨inj,-,-,-,-⟩ := chordRename_written T W b base mod
  have wfR : (m.rename (chordRename M fringe base d)).WellFormed := Macro.wellFormed_rename m W.wf _ inj
  have last := chordSeg_finish T W b base base
  rw [chordSeg_eq] at last
  obtain ⟨freshSeg,-,-⟩ := chordSeg_fresh T W b base below mod
  rw [chordSeg_eq] at freshSeg
  obtain ⟨-,rxX,-,-,ryY,-⟩ := chordLegs_written T W b base below mod C
  have segNd := chordSeg_segNd T W b base below C
  rw [chordSeg_eq] at segNd
  exact ⟨(m.rename _).wellFormed_extendWords wfR _,last,chordOld_subperm T W b base below mod C,freshSeg,rxX,ryY,
    segNd⟩

include W b in
/-- **The drawing after the move is well formed** (Section 14). -/
theorem tag3WriteChord_wellFormed (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).WellFormed := by
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  obtain ⟨wf₀,last,sub,freshSeg,rxX,ryY,segNd⟩ := chordSeg_writer T W b base below mod C
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  set t₁ := liveTerm M base 0 (M.face (M.bigonQ d)) with ht₁
  set rest := chordRest M fringe base d with hrest
  set legsX := (legs (M.vertex (M.bigonP d))).map σ with hX
  set legsY := (legs (M.vertex (M.bigonQ d))).map σ with hY
  obtain ⟨-,-,-,bdName,-,-,-,-,-⟩ := T.tag3WriteChordSeg_names m₀ wf₀ legsX legsY IO Oold n t₁ rest rfl last sub
    C.ports freshSeg rxX ryY segNd
  have m'eq : T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m =
      T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀ := rfl
  rw [m'eq]
  refine T.tag3WriteChordSeg_wellFormed m₀ wf₀ legsX legsY IO Oold n m.1.length (m.address e₃) ?_ ?_ t₁ rest rfl rfl
    last sub C.ports freshSeg rxX ryY segNd ?_
  · show m.1.length < (m.1 ++ [WordNode.empty]).length
    simp only [List.length_append,List.length_singleton]
    omega
  · show m.address e₃ < (m.1 ++ [WordNode.empty]).length
    have := Macro.address_lt m W.wf e₃ he₃
    simp only [List.length_append,List.length_singleton]
    omega
  · intro t ht
    refine bdName _ ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · show n.lx₂ ∈ chordSegBoundary n legsX legsY rest
      simp [chordSegBoundary]
    · simp only [chordSegBoundary,List.mem_append]
      exact Or.inr (List.mem_map_of_mem ht)

include W b in
/-- The renaming of the move fixes every name below the base that it sends below the base. -/
theorem chordRename_below (base : ℕ) (mod : base % 3 = 2) (x : ℕ) (hx : x < base)
    (hσ : chordRename M fringe base d x < base) : chordRename M fringe base d x = x := by
  obtain ⟨-,-,pairs,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨-,-,-,-,Dnd,-,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  by_contra ne
  have legOf : ∃ o ∈ M.chordDarts d, x = legName (M.name o) := by
    by_contra h
    refine ne (fix x (fun o ho e => h ⟨o,ho,e⟩) (fun k e => ?_))
    have := chordFresh_ge base k 4
    omega
  obtain ⟨o,ho,rfl⟩ := legOf
  have e := pairs _ (chordLegPairs_idx M fringe base 0 (M.chordDarts d) Dnd o ho)
  simp only at e
  rw [e] at hσ
  have := chordFresh_ge base (chordIdx fringe 0 (M.chordDarts d) o) 4
  omega

include W b in
/-- **The names and words of the corners of the segment in a written state**: the leg read by the corner of a dart of
the segment is its new name, which the renaming sends back to the leg name; the leg read by the corner of a fringe
leaf is the end of its chain; every host ribbon written is a slot ribbon, fixed by the renaming. -/
theorem chordSeg_names (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    ∀ t ∈ chordSeg M fringe base d,
      t.out ∈ m.2.1.map Prod.fst ∧ chordRename M fringe base d t.out = t.out ∧
      ((∃ o ∈ M.chordDarts d, ∃ k, t = liveTerm M base k o ∧ chordRename M fringe base d t.r = legName (M.name o)) ∨
        (∃ o ∈ M.chordDarts d, ∃ f ∈ fringe o, ∃ k, t = fringeTerm base k f ∧
          chordRename M fringe base d t.r = t.r ∧ macroWord m t.r = [(T.L.strand f.shore,false)])) := by
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨-,invol,pairs,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨-,fixSlot⟩ := chordRename_fixes T W b base below mod
  intro t ht
  rcases chordTerms_mem M fringe base 0 _ t ht with ⟨o,ho,k,-,rfl⟩ | ⟨o,ho,f,hf,k,-,rfl⟩
  · have oB := DB o ho
    have hp := liveTerm_pair M fringe base mod 0 (M.chordDarts d) k o ht
    refine ⟨(W.names_of_black T oB).2,fixSlot _ oB 1 (by omega) _ (hostName_slot M fringe o) (by omega),
      Or.inl ⟨o,ho,k,rfl,?_⟩⟩
    show chordRename M fringe base d (chordFresh base k 4) = legName (M.name o)
    have pr : chordRename M fringe base d (legName (M.name o)) = chordFresh base k 4 := pairs _ hp
    rw [← pr,invol]
  · have oB := DB o ho
    obtain ⟨-,-,chf,-,-⟩ := W.leaves o oB f hf
    refine ⟨W.slot_names T oB 1 (by omega) _ (hostOut_slot M fringe hf),
      fixSlot _ oB 1 (by omega) _ (hostOut_slot M fringe hf) (by omega),Or.inr ⟨o,ho,f,hf,k,rfl,?_,?_⟩⟩
    · exact fixSlot _ oB 2 (by omega) _ (chainEnd_slot M fringe hf) (by omega)
    · exact chf.1 _ (ReplayTable.linkEnd_mem _ _)

include W b in
/-- **The ribbons of the drawing after the move** (Section 14): a ribbon below the base is a ribbon of the
drawing before the move with the same word; a ribbon above the base is a new `Y` ribbon, with the word of `e₃`, or
carries a strand letter. -/
theorem tag3WriteChord_ribbons (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst,
      (e < base ∧ e ∈ m.2.1.map Prod.fst ∧
        macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) e = macroWord m e) ∨
      (base ≤ e ∧ e ∈ chordNewYs M fringe base d ∧
        macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) e = macroWord m e₃) ∨
      (base ≤ e ∧ ∃ sh, macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) e =
        [(T.L.strand sh,false)]) := by
  have col := W.coloured
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore col W.shored
  obtain ⟨wf₀,last,sub,freshSeg,rxX,ryY,segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨inj,invol,-,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  have segN := chordSeg_names T W b base below mod
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  set t₁ := liveTerm M base 0 (M.face (M.bigonQ d)) with ht₁
  set rest := chordRest M fringe base d with hrest
  set legsX := (legs (M.vertex (M.bigonP d))).map σ with hX
  set legsY := (legs (M.vertex (M.bigonQ d))).map σ with hY
  obtain ⟨-,-,-,-,-,newOut,-,-,-⟩ := T.tag3WriteChordSeg_names m₀ wf₀ legsX legsY IO Oold n t₁ rest rfl last sub
    C.ports freshSeg rxX ryY segNd
  obtain ⟨nw,nIO,nc,nseg,ndrop⟩ := T.macroWord_tag3WriteChordSeg_new m₀ wf₀ legsX legsY IO Oold n m.1.length
    (m.address e₃) t₁ rest rfl last sub C.ports freshSeg rxX ryY segNd
  have word₀ : ∀ x, macroWord m₀ x = macroWord m (σ x) := macroWord_chordPrepared M fringe base d m W.wf inj invol
  have names₀ : m₀.2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [hm₀,hσ,chordPrepared,Macro.extendWords,Macro.rename,Function.comp_def]
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have aW : m₀.1.word (m.address e₃) = macroWord m e₃ := by
    show (m.1 ++ [WordNode.empty]).word (m.address e₃) = _
    exact WordProgram.word_append m.1 _ (Macro.address_lt m W.wf e₃ he₃)
  have seg : t₁ :: rest = chordSeg M fringe base d := (chordSeg_eq M fringe base d).symm
  have m'eq : T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m =
      T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀ := rfl
  intro e he
  rw [m'eq] at he ⊢
  rw [T.ribbonNames_tag3WriteChordSeg m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest] at he
  rcases List.mem_append.mp he with hk | hN
  · -- a ribbon outside both regions
    obtain ⟨hk₀,hkI⟩ := List.mem_filter.mp hk
    have notI : e ∉ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := by simpa using hkI
    have notN : e ∉ chordUnfoldedInner n IO (t₁ :: rest) := fun h => notI (newOut e h hk₀)
    rw [T.macroWord_tag3WriteChordSeg_kept m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest e notI notN,
      word₀]
    rw [names₀] at hk₀
    obtain ⟨e',he',ee'⟩ := List.mem_map.mp hk₀
    have back : σ e = e' := by rw [← ee',invol]
    rw [back]
    by_cases lt : e < base
    · have lt' : σ e' < base := by rw [ee']; exact lt
      have fix' : σ e' = e' := chordRename_below T W b base mod e' (below e' he') lt'
      rw [fix'] at ee'
      subst ee'
      exact Or.inl ⟨lt,he',rfl⟩
    · -- a renamed leg of the corner of a dart of the segment
      refine Or.inr (Or.inr ⟨by omega,?_⟩)
      have ne : σ e' ≠ e' := fun h => by
        rw [h] at ee'
        have := below e' he'
        omega
      have legOf : ∃ o ∈ M.chordDarts d, e' = legName (M.name o) := by
        by_contra h
        refine ne (fix e' (fun o ho e'' => h ⟨o,ho,e''⟩) (fun k e'' => ?_))
        have := chordFresh_ge base k 4
        have := below e' he'
        omega
      obtain ⟨o,ho,rfl⟩ := legOf
      obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts col W.shored b
      exact ⟨M.shore o,W.legWord T (DB o ho)⟩
  · -- a new ribbon
    unfold chordUnfoldedInner at hN
    rcases List.mem_append.mp hN with hN | hN
    · rcases List.mem_append.mp hN with hw | hio
      · -- the inner ribbon `w` of the deleted `Q` stem
        rw [List.mem_singleton] at hw
        subst e
        have wF : σ w = w := fixOld w (W.stemNames qB w (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs])))
          (fun hs => (W.slots_nodup T).2 w hs (List.mem_flatMap.mpr ⟨M.bigonQ d,qB,List.mem_append_left _ (by
            rw [C.stemQ]; simp [chainYs])⟩))
        have wm : w ∈ m.2.1.map Prod.fst :=
          W.stemNames qB w (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
        refine Or.inl ⟨below w wm,wm,?_⟩
        show macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀) n.w = macroWord m w
        rw [nw,word₀]
        show macroWord m (σ w) = macroWord m w
        rw [wF]
      · -- a ribbon of the interior
        have hp : e ∈ portList Oold := C.ports.symm.subset (List.mem_append_left _ hio)
        obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hpv
        have inNodes : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv))
        have pm : p.1 ∈ m.2.1.map Prod.fst := W.wf.ports v inNodes p hp'
        have pF : σ p.1 = p.1 := fixOld p.1 pm (W.old_ports_apart T v (C.interior.subset hv) p hp')
        refine Or.inl ⟨below _ pm,pm,?_⟩
        rw [nIO _ hio,word₀,pF]
    · rcases List.mem_cons.mp hN with hc | hu
      · -- the host ribbon read by the deleted `Q`
        subst e
        obtain ⟨o',o'B,-,hc⟩ := W.hostIn_slot T qB
        have cm : hostIn (M.bigonQ d) ∈ m.2.1.map Prod.fst := W.slot_names T o'B 1 (by omega) _ hc
        have cF : σ (hostIn (M.bigonQ d)) = hostIn (M.bigonQ d) := fixSlot _ o'B 1 (by omega) _ hc (by omega)
        refine Or.inl ⟨below _ cm,cm,?_⟩
        show macroWord (T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀) n.c =
          macroWord m (hostIn (M.bigonQ d))
        rw [nc,word₀]
        show macroWord m (σ (hostIn (M.bigonQ d))) = _
        rw [cF]
      · rcases unfoldInner_fields _ e hu with ⟨u',hu',h'⟩ | ⟨u',hu',h'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu'
          simp only [SegTerm.xOut] at h'
          have htS : t ∈ chordSeg M fringe base d := seg ▸ ht
          obtain ⟨wℓ,wyo⟩ := nseg t ht
          obtain ⟨-,-,kind⟩ := segN t htS
          rcases h' with rfl | rfl
          · -- a new leg
            rcases kind with ⟨o,ho,k,rfl,back⟩ | ⟨_,-,f,-,k,rfl,fr,wr⟩
            · obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts col W.shored b
              have lm : legName (M.name o) ∈ m.2.1.map Prod.fst := (W.names_of_black T (DB o ho)).1
              refine Or.inl ⟨below _ lm,lm,?_⟩
              rw [wℓ,word₀,back]
              rfl
            · refine Or.inr (Or.inr ⟨le_trans (by omega) (chordFresh_ge base k 0),f.shore,?_⟩)
              rw [wℓ,word₀,fr,wr]
          · -- a new outer `Y` ribbon
            refine Or.inr (Or.inl ⟨?_,List.mem_append_left _ (List.mem_map_of_mem htS),by rw [wyo,aW]⟩)
            rcases kind with ⟨_,-,k,rfl,-⟩ | ⟨_,-,_,-,k,rfl,-,-⟩
            · exact le_trans (by omega) (chordFresh_ge base k 2)
            · exact le_trans (by omega) (chordFresh_ge base k 2)
        · rw [← List.map_dropLast] at hu'
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu'
          simp only [SegTerm.xOut] at h'
          have htS : t ∈ chordSeg M fringe base d := seg ▸ List.mem_of_mem_dropLast ht
          obtain ⟨wout,wy⟩ := ndrop t ht
          obtain ⟨om,oF,kind⟩ := segN t htS
          rcases h' with rfl | rfl
          · -- a host ribbon written again
            refine Or.inl ⟨below _ om,om,?_⟩
            rw [wout,word₀,oF]
          · -- a new `Y` ribbon written by a junction
            have htD : t ∈ (chordSeg M fringe base d).dropLast := seg ▸ ht
            refine Or.inr (Or.inl ⟨?_,List.mem_append_right _ (List.mem_map_of_mem htD),by rw [wy,aW]⟩)
            rcases kind with ⟨_,-,k,rfl,-⟩ | ⟨_,-,_,-,k,rfl,-,-⟩
            · exact le_trans (by omega) (chordFresh_ge base k 3)
            · exact le_trans (by omega) (chordFresh_ge base k 3)

include W b in
/-- The inner ribbon `w` of the deleted `Q` stem is a ribbon of the drawing after the move, with its word. -/
theorem tag3WriteChord_w (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    w ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst ∧
      macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) w = macroWord m w := by
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have wm : w ∈ m.2.1.map Prod.fst :=
    W.stemNames qB w (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have mem : w ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst := by
    show w ∈ (T.tag3WriteChordSeg ((legs (M.vertex (M.bigonP d))).map (chordRename M fringe base d))
      ((legs (M.vertex (M.bigonQ d))).map (chordRename M fringe base d)) IO Oold
      (chordNamesOf M hostIn root d e₁ u w e₃ base) m.1.length (m.address e₃)
      (liveTerm M base 0 (M.face (M.bigonQ d))) (chordRest M fringe base d) (chordPrepared M fringe base d m)).2.1.map
        Prod.fst
    rw [T.ribbonNames_tag3WriteChordSeg]
    exact List.mem_append_right _ (by simp [chordUnfoldedInner,chordNamesOf])
  refine ⟨mem,?_⟩
  rcases tag3WriteChord_ribbons T W b base below mod C w mem with ⟨-,-,h⟩ | ⟨h,-⟩ | ⟨h,-⟩
  · exact h
  · have := below w wm; omega
  · have := below w wm; omega

include W b in
/-- **The new legs of the segment carry the words of the legs they replace** (Theorem 14.10): the
renamed leg of the corner
of a dart of the segment and its leg name, read and written by the new strip, carry the word of its leg; the new leg
of a fringe leaf carries the word of the end of its chain. -/
theorem tag3WriteChord_legs (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    (∀ o ∈ M.chordDarts d,
      macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m)
          (chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4) = macroWord m (legName (M.name o)) ∧
      macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) (legName (M.name o)) =
        macroWord m (legName (M.name o))) ∧
    ∀ o ∈ M.chordDarts d, ∀ (k : ℕ) (f : FringeLeaf), (fringe o)[k]? = some f →
      macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m)
          (chordFresh base (chordIdx fringe 0 (M.chordDarts d) o + 1 + k) 0) = macroWord m (linkEnd f.leg f.links) := by
  obtain ⟨wf₀,last,sub,freshSeg,rxX,ryY,segNd⟩ := chordSeg_writer T W b base below mod C
  obtain ⟨inj,invol,pairs,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨-,-,-,-,Dnd,-,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  have segN := chordSeg_names T W b base below mod
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  set t₁ := liveTerm M base 0 (M.face (M.bigonQ d)) with ht₁
  set rest := chordRest M fringe base d with hrest
  set legsX := (legs (M.vertex (M.bigonP d))).map σ with hX
  set legsY := (legs (M.vertex (M.bigonQ d))).map σ with hY
  obtain ⟨-,IBd,-,-,-,newOut,-,-,-⟩ := T.tag3WriteChordSeg_names m₀ wf₀ legsX legsY IO Oold n t₁ rest rfl last sub
    C.ports freshSeg rxX ryY segNd
  obtain ⟨-,-,-,nseg,-⟩ := T.macroWord_tag3WriteChordSeg_new m₀ wf₀ legsX legsY IO Oold n m.1.length
    (m.address e₃) t₁ rest rfl last sub C.ports freshSeg rxX ryY segNd
  have word₀ : ∀ x, macroWord m₀ x = macroWord m (σ x) := macroWord_chordPrepared M fringe base d m W.wf inj invol
  have names₀ : m₀.2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [hm₀,hσ,chordPrepared,Macro.extendWords,Macro.rename,Function.comp_def]
  have seg : t₁ :: rest = chordSeg M fringe base d := (chordSeg_eq M fringe base d).symm
  have m'eq : T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m =
      T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀ := rfl
  rw [m'eq]
  -- the legs read by the corners of the segment are boundary ribbons
  have rBd : ∀ t ∈ t₁ :: rest, t.r ∈ chordSegBoundary n legsX legsY rest := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [chordSegBoundary,ht₁,hn,liveTerm,chordNamesOf]
    · simp only [chordSegBoundary,List.mem_append]
      exact Or.inr (List.mem_map_of_mem ht)
  refine ⟨fun o ho => ?_,fun o ho k f hk => ?_⟩
  · obtain ⟨tL,-⟩ := chordTerms_mem_of M fringe base 0 (M.chordDarts d) Dnd o ho
    have tS : liveTerm M base (chordIdx fringe 0 (M.chordDarts d) o) o ∈ t₁ :: rest := by
      rw [seg]; exact tL
    have hp := chordLegPairs_idx M fringe base 0 (M.chordDarts d) Dnd o ho
    have fwd : σ (legName (M.name o)) = chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4 := pairs _ hp
    have back : σ (chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4) = legName (M.name o) := by
      rw [← fwd,invol]
    refine ⟨?_,?_⟩
    · -- the renamed leg stays outside both regions
      have lm : legName (M.name o) ∈ m.2.1.map Prod.fst := by
        obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
        exact (W.names_of_black T (DB o ho)).1
      have mem₀ : chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4 ∈ m₀.2.1.map Prod.fst := by
        rw [names₀,← fwd]; exact List.mem_map_of_mem lm
      have notI : chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4 ∉
          (t₁ :: rest).map SegTerm.out ++ n.oldInner IO := fun h =>
        IBd _ h (rBd _ tS)
      have notN : chordFresh base (chordIdx fringe 0 (M.chordDarts d) o) 4 ∉ chordUnfoldedInner n IO (t₁ :: rest) :=
        fun h => notI (newOut _ h mem₀)
      rw [T.macroWord_tag3WriteChordSeg_kept m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest _ notI notN,
        word₀,back]
    · have := (nseg _ tS).1
      simp only [liveTerm] at this
      rw [this,word₀,back]
  · obtain ⟨-,tF⟩ := chordTerms_mem_of M fringe base 0 (M.chordDarts d) Dnd o ho
    have tS : fringeTerm base (chordIdx fringe 0 (M.chordDarts d) o + 1 + k) f ∈ t₁ :: rest := by
      rw [seg]; exact tF k f hk
    obtain ⟨-,-,kind⟩ := segN _ (seg ▸ tS)
    have fix : σ (linkEnd f.leg f.links) = linkEnd f.leg f.links := by
      rcases kind with ⟨_,-,_,e',-⟩ | ⟨_,-,_,-,_,-,fr,-⟩
      · have := congrArg SegTerm.ℓ e'
        simp only [fringeTerm,liveTerm] at this
        have m1 := chordFresh_mod base mod (chordIdx fringe 0 (M.chordDarts d) o + 1 + k) 0
        rw [this] at m1
        unfold legName at m1
        omega
      · simp only [fringeTerm] at fr
        exact fr
    have := (nseg _ tS).1
    simp only [fringeTerm] at this
    rw [this,word₀,fix]

include W b in
/-- **The new `Y` ribbons carry the word of `e₃`** (Theorem 14.10): the outer `Y` ribbon of every
new strip and the ribbon
written by every grouping junction but the last read the word `W` of the deleted `Q` stem. -/
theorem tag3WriteChord_ys (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    ∀ y ∈ chordNewYs M fringe base d,
      macroWord (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m) y = macroWord m e₃ := by
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  obtain ⟨wf₀,last,sub,freshSeg,rxX,ryY,segNd⟩ := chordSeg_writer T W b base below mod C
  set σ := chordRename M fringe base d with hσ
  set m₀ := chordPrepared M fringe base d m with hm₀
  set n := chordNamesOf M hostIn root d e₁ u w e₃ base with hn
  set t₁ := liveTerm M base 0 (M.face (M.bigonQ d)) with ht₁
  set rest := chordRest M fringe base d with hrest
  set legsX := (legs (M.vertex (M.bigonP d))).map σ with hX
  set legsY := (legs (M.vertex (M.bigonQ d))).map σ with hY
  obtain ⟨-,-,-,nseg,ndrop⟩ := T.macroWord_tag3WriteChordSeg_new m₀ wf₀ legsX legsY IO Oold n m.1.length
    (m.address e₃) t₁ rest rfl last sub C.ports freshSeg rxX ryY segNd
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have aW : m₀.1.word (m.address e₃) = macroWord m e₃ := by
    show (m.1 ++ [WordNode.empty]).word (m.address e₃) = _
    exact WordProgram.word_append m.1 _ (Macro.address_lt m W.wf e₃ he₃)
  have seg : chordSeg M fringe base d = t₁ :: rest := chordSeg_eq M fringe base d
  have m'eq : T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m =
      T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀ := rfl
  intro y hy
  rw [m'eq]
  unfold chordNewYs at hy
  rw [seg] at hy
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rw [(nseg t ht).2,aW]
  · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    rw [(ndrop t ht).2,aW]

end Chord

end SymPlGH.Record.Direct
