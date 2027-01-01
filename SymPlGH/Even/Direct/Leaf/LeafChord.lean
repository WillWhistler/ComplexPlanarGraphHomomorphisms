module

public import SymPlGH.Even.Direct.Leaf.LeafWriters
public import SymPlGH.Even.Direct.White.WhiteBigonChordShape

/-!
# The history of the leaves through the move on a white bigon read as one chord

Theorem 14.10 and Lemma 14.23 (only word nodes are shared). The
move writes its new ribbons at addresses of the prepared drawing: the new `Y` ribbons at the address of the outer
ribbon `e₃` of the deleted `Q` stem, the kept and rewritten ribbons at their own addresses. So the ribbons of the
drawing after the move have the leaf-labelled words that their words come from (`tag3WriteChord_leafRibbons`, as
`tag3WriteChord_ribbons`), and the continuations of `e₃` onto the `Y` ribbons write them by the replay
(`replay_contEvents`): the move keeps the history of the leaves (`tag3StateChord_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

namespace ReplayTable

/-- **A ribbon outside both regions keeps its leaf-labelled word.** -/
theorem leafWord_tag3WriteChordSeg_kept (m : Macro) (legsX legsY IO : List ℕ) (Oold : List MacroVertex)
    (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (e : ℕ)
    (notI : e ∉ (t₁ :: rest).map SegTerm.out ++ n.oldInner IO) (notN : e ∉ chordUnfoldedInner n IO (t₁ :: rest)) :
    (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).leafWord e = m.leafWord e :=
  Macro.leafWord_replaceRegion m _ _ _ _ e notI (by rw [chordSegFresh_fst]; exact notN)

/-- **A new ribbon reads the leaf-labelled word at its address** (Section 14). -/
theorem leafWord_tag3WriteChordSeg_fresh (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup)
    (e a : ℕ) (mem : (e,a) ∈ chordSegFresh m n IO aW (t₁ :: rest)) :
    (T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m).leafWord e = m.1.leafWord a := by
  obtain ⟨-,-,-,-,ndN,newOut,-,-,-⟩ :=
    T.tag3WriteChordSeg_names m wf legsX legsY IO Oold n t₁ rest o₁ last sub Oports freshSeg rxX ryY segNd
  have eN : e ∈ chordUnfoldedInner n IO (t₁ :: rest) := by
    rw [← chordSegFresh_fst m n IO aW]; exact List.mem_map_of_mem (f := Prod.fst) mem
  exact Macro.leafWord_replaceRegion_fresh m _ _ _ _ (by rw [chordSegFresh_fst]; exact ndN) e a mem (newOut e eN)

/-- **The leaf-labelled words of the new ribbons of the move** (Section 14), as
`macroWord_tag3WriteChordSeg_new`. -/
theorem leafWord_tag3WriteChordSeg_new (m : Macro) (wf : m.WellFormed) (legsX legsY IO : List ℕ)
    (Oold : List MacroVertex) (n : ChordNames) (e₀ aW : ℕ) (t₁ : SegTerm) (rest : List SegTerm) (o₁ : t₁.out = n.d)
    (last : segFinish n.a' (t₁ :: rest) = n.c)
    (sub : (segCorners T.L n.d rest ++ T.chordOld legsX legsY Oold n).Subperm m.2.2)
    (Oports : (portList Oold).Perm (IO ++ (IO ++ [n.u,n.w])))
    (freshSeg : ∀ t ∈ t₁ :: rest, t.ℓ ∉ m.ribbonNames ∧ t.x ∉ m.ribbonNames ∧ t.yo ∉ m.ribbonNames ∧
      t.y ∉ m.ribbonNames)
    (rxX : n.rx ∈ legsX) (ryY : n.ry ∈ legsY)
    (segNd : (n.c' :: n.e₃ :: n.a :: n.w :: n.a' :: (t₁ :: rest).flatMap SegTerm.names).Nodup) :
    let m' := T.tag3WriteChordSeg legsX legsY IO Oold n e₀ aW t₁ rest m
    m'.leafWord n.w = m.leafWord n.w ∧ (∀ e ∈ IO, m'.leafWord e = m.leafWord e) ∧
      m'.leafWord n.c = m.leafWord n.c ∧
      (∀ t ∈ t₁ :: rest, m'.leafWord t.ℓ = m.leafWord t.r ∧ m'.leafWord t.yo = m.1.leafWord aW) ∧
      ∀ t ∈ (t₁ :: rest).dropLast, m'.leafWord t.out = m.leafWord t.out ∧ m'.leafWord t.y = m.1.leafWord aW := by
  intro m'
  have fw := T.leafWord_tag3WriteChordSeg_fresh m wf legsX legsY IO Oold n e₀ aW t₁ rest o₁ last sub Oports
    freshSeg rxX ryY segNd
  refine ⟨fw n.w (m.address n.w) (by simp [chordSegFresh]),
    fun e he => fw e (m.address e) (by simp [chordSegFresh,he]),
    fw n.c (m.address n.c) (by simp [chordSegFresh]),fun t ht => ?_,fun t ht => ?_⟩
  · have h := mem_unfoldFresh_ℓyo m aW ((t₁ :: rest).map SegTerm.xOut) t.xOut (List.mem_map_of_mem ht)
    exact ⟨fw t.ℓ (m.address t.r) (List.mem_append_right _ (List.mem_cons_of_mem _ h.1)),
      fw t.yo aW (List.mem_append_right _ (List.mem_cons_of_mem _ h.2))⟩
  · have h := mem_unfoldFresh_xy m aW ((t₁ :: rest).map SegTerm.xOut) t.xOut
      (by rw [← List.map_dropLast]; exact List.mem_map_of_mem ht)
    exact ⟨fw t.out (m.address t.out) (List.mem_append_right _ (List.mem_cons_of_mem _ h.1)),
      fw t.y aW (List.mem_append_right _ (List.mem_cons_of_mem _ h.2))⟩

end ReplayTable

/-- The leaf-labelled word of the prepared drawing at a name is that of the drawing at the renamed name. -/
theorem leafWord_chordPrepared (M : LiveMap) (fringe : ℕ → List FringeLeaf) (base d : ℕ) (m : Macro)
    (wf : m.WellFormed) (inj : Function.Injective (chordRename M fringe base d))
    (invol : ∀ x, chordRename M fringe base d (chordRename M fringe base d x) = x) (e : ℕ) :
    (chordPrepared M fringe base d m).leafWord e = m.leafWord (chordRename M fringe base d e) := by
  unfold chordPrepared
  rw [Macro.leafWord_extendEmpty _ (Macro.wellFormed_rename m wf _ inj)]
  conv_lhs => rw [← invol e]
  exact Macro.leafWord_rename inj m _

section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The ribbons of the drawing after the move, with their leaf-labelled words** (Section 14): a ribbon below
the base is a ribbon of the drawing before the move with the same leaf-labelled word; a ribbon above the base is a new
`Y` ribbon, with the leaf-labelled word of `e₃`, or carries a strand letter. -/
theorem tag3WriteChord_leafRibbons (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    ∀ e ∈ (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).2.1.map Prod.fst,
      (e < base ∧ e ∈ m.2.1.map Prod.fst ∧
        (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).leafWord e = m.leafWord e) ∨
      (base ≤ e ∧ e ∈ chordNewYs M fringe base d ∧
        (T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base m).leafWord e = m.leafWord e₃) ∨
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
  obtain ⟨-,-,-,nseg,-⟩ := T.macroWord_tag3WriteChordSeg_new m₀ wf₀ legsX legsY IO Oold n m.1.length
    (m.address e₃) t₁ rest rfl last sub C.ports freshSeg rxX ryY segNd
  obtain ⟨lw,lIO,lc,lseg,ldrop⟩ := T.leafWord_tag3WriteChordSeg_new m₀ wf₀ legsX legsY IO Oold n m.1.length
    (m.address e₃) t₁ rest rfl last sub C.ports freshSeg rxX ryY segNd
  have word₀ : ∀ x, macroWord m₀ x = macroWord m (σ x) := macroWord_chordPrepared M fringe base d m W.wf inj invol
  have leaf₀ : ∀ x, m₀.leafWord x = m.leafWord (σ x) := leafWord_chordPrepared M fringe base d m W.wf inj invol
  have names₀ : m₀.2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [hm₀,hσ,chordPrepared,Macro.extendWords,Macro.rename,Function.comp_def]
  have he₃ : e₃ ∈ m.2.1.map Prod.fst :=
    W.stemNames qB e₃ (List.mem_append_right _ (by rw [C.stemQ]; simp [chainYs]))
  have aW : m₀.1.leafWord (m.address e₃) = m.leafWord e₃ := by
    show WordProgram.leafWord (m.1 ++ [WordNode.empty]) (m.address e₃) = _
    exact WordProgram.leafWord_append m.1 _ (Macro.address_lt m W.wf e₃ he₃)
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
    rw [T.leafWord_tag3WriteChordSeg_kept m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest e notI notN,
      T.macroWord_tag3WriteChordSeg_kept m₀ legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest e notI notN,
      leaf₀, word₀]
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
        show (T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀).leafWord n.w =
          m.leafWord w
        rw [lw,leaf₀]
        show m.leafWord (σ w) = m.leafWord w
        rw [wF]
      · -- a ribbon of the interior
        have hp : e ∈ portList Oold := C.ports.symm.subset (List.mem_append_left _ hio)
        obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
        obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hpv
        have inNodes : v ∈ m.2.2 := W.nodes.symm.subset (List.mem_append_right _ (C.interior.subset hv))
        have pm : p.1 ∈ m.2.1.map Prod.fst := W.wf.ports v inNodes p hp'
        have pF : σ p.1 = p.1 := fixOld p.1 pm (W.old_ports_apart T v (C.interior.subset hv) p hp')
        refine Or.inl ⟨below _ pm,pm,?_⟩
        rw [lIO _ hio,leaf₀,pF]
    · rcases List.mem_cons.mp hN with hc | hu
      · -- the host ribbon read by the deleted `Q`
        subst e
        obtain ⟨o',o'B,-,hc⟩ := W.hostIn_slot T qB
        have cm : hostIn (M.bigonQ d) ∈ m.2.1.map Prod.fst := W.slot_names T o'B 1 (by omega) _ hc
        have cF : σ (hostIn (M.bigonQ d)) = hostIn (M.bigonQ d) := fixSlot _ o'B 1 (by omega) _ hc (by omega)
        refine Or.inl ⟨below _ cm,cm,?_⟩
        show (T.tag3WriteChordSeg legsX legsY IO Oold n m.1.length (m.address e₃) t₁ rest m₀).leafWord n.c =
          m.leafWord (hostIn (M.bigonQ d))
        rw [lc,leaf₀]
        show m.leafWord (σ (hostIn (M.bigonQ d))) = _
        rw [cF]
      · rcases unfoldInner_fields _ e hu with ⟨u',hu',h'⟩ | ⟨u',hu',h'⟩
        · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu'
          simp only [SegTerm.xOut] at h'
          have htS : t ∈ chordSeg M fringe base d := seg ▸ ht
          obtain ⟨wℓ,-⟩ := nseg t ht
          obtain ⟨lℓ,lyo⟩ := lseg t ht
          obtain ⟨-,-,kind⟩ := segN t htS
          rcases h' with rfl | rfl
          · -- a new leg
            rcases kind with ⟨o,ho,k,rfl,back⟩ | ⟨_,-,f,-,k,rfl,fr,wr⟩
            · obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts col W.shored b
              have lm : legName (M.name o) ∈ m.2.1.map Prod.fst := (W.names_of_black T (DB o ho)).1
              refine Or.inl ⟨below _ lm,lm,?_⟩
              rw [lℓ,leaf₀,back]
              rfl
            · refine Or.inr (Or.inr ⟨le_trans (by omega) (chordFresh_ge base k 0),f.shore,?_⟩)
              rw [wℓ,word₀,fr,wr]
          · -- a new outer `Y` ribbon
            refine Or.inr (Or.inl ⟨?_,List.mem_append_left _ (List.mem_map_of_mem htS),by rw [lyo,aW]⟩)
            rcases kind with ⟨_,-,k,rfl,-⟩ | ⟨_,-,_,-,k,rfl,-,-⟩
            · exact le_trans (by omega) (chordFresh_ge base k 2)
            · exact le_trans (by omega) (chordFresh_ge base k 2)
        · rw [← List.map_dropLast] at hu'
          obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu'
          simp only [SegTerm.xOut] at h'
          have htS : t ∈ chordSeg M fringe base d := seg ▸ List.mem_of_mem_dropLast ht
          obtain ⟨lout,ly⟩ := ldrop t ht
          obtain ⟨om,oF,kind⟩ := segN t htS
          rcases h' with rfl | rfl
          · -- a host ribbon written again
            refine Or.inl ⟨below _ om,om,?_⟩
            rw [lout,leaf₀,oF]
          · -- a new `Y` ribbon written by a junction
            have htD : t ∈ (chordSeg M fringe base d).dropLast := seg ▸ ht
            refine Or.inr (Or.inl ⟨?_,List.mem_append_right _ (List.mem_map_of_mem htD),by rw [ly,aW]⟩)
            rcases kind with ⟨_,-,k,rfl,-⟩ | ⟨_,-,_,-,k,rfl,-,-⟩
            · exact le_trans (by omega) (chordFresh_ge base k 3)
            · exact le_trans (by omega) (chordFresh_ge base k 3)

end Chord

/-- **The move on a white bigon read as one chord keeps the history of the leaves** (for Lemma 14.13): the
continuations of the whole word of `e₃` write on every new `Y` ribbon the leaf-labelled word of `e₃`, which is its
leaf-labelled word, and the ribbons below the base keep theirs. -/
theorem tag3StateChord_leafHistory (entrance : MacroState) (M : LiveMap) (s : MacroState) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (shape : Shape T entrance M s hostIn legs [] physical old)
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (d : ℕ) (b : M.WhiteBigonAt d)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s).LeafHistory T.oldLetters := by
  set base := s.freshBase with hbase
  have below : ∀ x ∈ s.1.2.1.map Prod.fst, x < base := fun x hx => s.drawingName_lt_freshBase hx
  have mod : base % 3 = 2 := s.freshBase_mod
  have ribbons := tag3WriteChord_leafRibbons T W b base below mod C
  have physLetter : ∀ sh : Bool, T.L.strand sh ∉ T.oldLetters := by
    intro sh; cases sh
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  obtain ⟨⟨-,qB,-,-⟩,-,-,-⟩ := b.byShore W.coloured W.shored
  have e₃Q : e₃ ∈ chainYs (stem (M.bigonQ d)) := by rw [C.stemQ]; simp [chainYs]
  have he₃ : e₃ ∈ s.1.2.1.map Prod.fst := W.stemNames qB e₃ (List.mem_append_right _ e₃Q)
  have lQ := (W.chains _ qB).2 (w,e₃,legName (M.name (M.bigonQ d)),false)
    (by rw [C.stemQ]; exact List.mem_singleton_self _)
  simp only at lQ
  obtain ⟨we₃,oldW,-⟩ := lQ
  have oldE₃ : ∀ a ∈ macroWord s.1 e₃, a.1 ∈ T.oldLetters := by rw [we₃]; exact oldW
  set m' := T.tag3WriteChord M hostIn root legs fringe d e₁ u w e₃ IO Oold base s.1 with hm'
  set Y := chordNewYs M fringe base d with hY
  set len := (macroWord s.1 e₃).length with hlen
  have s'eq : T.tag3StateChord M hostIn root legs fringe d e₁ u w e₃ IO Oold s =
      (m',(s.wiring ++ contEvents e₃ len Y,(s.strands,(s.probes,m'.nestingOf)))) := rfl
  rw [s'eq]
  have Ynd : Y.Nodup := chordNewYs_nodup M fringe base d (by
    have := chordSeg_segNd T W b base below C
    exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp
      (List.nodup_cons.mp this).2).2).2).2).2)
  have Yhigh : ∀ y ∈ Y, base ≤ y := fun y hy => by
    obtain ⟨k,hk⟩ := chordNewYs_kind M fringe base d y hy
    rcases hk with rfl | rfl
    · exact le_trans (by omega) (chordFresh_ge base k 2)
    · exact le_trans (by omega) (chordFresh_ge base k 3)
  have e₃Y : e₃ ∉ Y := fun h => by have := Yhigh e₃ h; have := below e₃ he₃; omega
  obtain ⟨L₀,starts,fw,hist,empty⟩ := h.fresh (startsBelow_of_named shape.strands)
  set L₁ := replayRecord L₀ s.wiring with hL₁
  have hE₃ := hist e₃ he₃ oldE₃
  have hlenL : (L₁ e₃).length ≤ len := by
    rw [hlen,hE₃,Macro.leafWord,WordProgram.length_leafWord]
    rfl
  obtain ⟨rY,rOff⟩ := replay_contEvents e₃ len Y L₁ hlenL e₃Y Ynd (fun y hy => empty y (Yhigh y hy))
  refine ⟨L₀,starts,fw.of_prefix ⟨_, rfl⟩,fun e he hold => ?_⟩
  change replayRecord L₀ (s.wiring ++ contEvents e₃ len Y) e = m'.leafWord e
  rw [replayRecord_append,← hL₁]
  rcases ribbons e he with ⟨lt,em,hw⟩ | ⟨-,hy,hw⟩ | ⟨-,sh,hw⟩
  · have eY : e ∉ Y := fun h => by have := Yhigh e h; omega
    have hword : macroWord m' e = macroWord s.1 e := by
      rw [← Macro.map_fst_leafWord,hw,Macro.map_fst_leafWord]
    rw [rOff e eY,hw]
    exact hist e em (by rw [← hword]; exact hold)
  · rw [rY e hy,hw,hE₃]
  · exact absurd (hold _ (by rw [hw]; exact List.mem_singleton_self _)) (physLetter sh)

end SymPlGH.Record.Direct
