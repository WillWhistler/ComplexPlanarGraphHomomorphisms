module

public import SymPlGH.Even.Direct.White.WhiteBigonChordPrepared

/-!
# The move on a white bigon read as one chord takes the value to `q⁻¹` times the new value

Theorem 14.10 and Lemma 14.34. In a written state with a white
bigon read as one chord (`ChordAt`) and the interior natural for the passage of `A_L`, the move of tag 3
(`tag3WriteChord`) multiplies the value by `q`: `macroDenote m = q⁻¹ · macroDenote m'` (`tag3WriteChord_value_written`).
The hypotheses of the writer are read off the written state: the darts of the segment (`chordDarts_facts`), the slots
of the state (`shape_separation`) and the renaming of the move.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The host ribbon read by the corner of a black dart is a slot ribbon of the dart before it in its face. -/
theorem WrittenData.hostIn_slot {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {physical old : List MacroVertex} {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    ∃ o ∈ M.blackDarts, M.face o = i ∧ hostIn i ∈ shapePiece M root stem fringe (1,o) := by
  have col := W.coloured
  obtain ⟨ilt,ib⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨o,olt,ho⟩ := col.face_surj i ilt
  have ob : M.black o = true := by rw [← col.blackFace o olt,ho]; exact ib
  have oB : o ∈ M.blackDarts := (M.mem_blackDarts o).mpr ⟨olt,ob⟩
  refine ⟨o,oB,ho,?_⟩
  have path := W.paths o oB
  rw [ho] at path
  by_cases hf : fringe o = []
  · rw [hf] at path
    simp only [HostPath] at path
    rw [path]
    exact List.mem_cons_self
  · obtain ⟨g,hg,e⟩ := hostPath_last (fringe o) _ _ path hf
    rw [← e]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hg)


section Chord

variable {M : LiveMap} {m : Macro} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex}
  {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
  (W : WrittenData T M m hostIn legs physical old root stem fringe) {d : ℕ} (b : M.WhiteBigonAt d)

include W b in
/-- **The segment of the merged face ends at the host ribbon read by the deleted `Q`** (Theorem 14.10). -/
theorem chordSeg_finish (base x : ℕ) : segFinish x (chordSeg M fringe base d) = hostIn (M.bigonQ d) := by
  obtain ⟨q,qpos,Deq,lastF,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  unfold chordSeg
  rw [Deq,chordTerms_finish M hostIn fringe base q 0 (M.face (M.bigonQ d)) (fun i hi => ?_) qpos x,lastF]
  have mem : M.face^[i] (M.face (M.bigonQ d)) ∈ M.chordDarts d := by
    rw [Deq]; exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact W.paths _ (DB _ mem)

include W b in
/-- The surviving `P` is a corner of the shore L. -/
theorem chordSeg_head_shore (base : ℕ) : (liveTerm M base 0 (M.face (M.bigonQ d))).shore = false := by
  obtain ⟨-,⟨-,-,-,spS⟩,-,-⟩ := b.byShore W.coloured W.shored
  exact spS


include W b in
/-- **The renaming of the move in a written state** (Theorem 14.10): an involution exchanging the leg name of the corner
of every dart of the segment with its new name and fixing every other name; the leg name of the surviving `P` goes
to the name `chordFresh base 0 4`. -/
theorem chordRename_written (base : ℕ) (mod : base % 3 = 2) :
    Function.Injective (chordRename M fringe base d) ∧
      (∀ x, chordRename M fringe base d (chordRename M fringe base d x) = x) ∧
      (∀ p ∈ chordLegPairs M fringe base 0 (M.chordDarts d), chordRename M fringe base d p.1 = p.2) ∧
      (∀ e, (∀ o ∈ M.chordDarts d, e ≠ legName (M.name o)) → (∀ k, e ≠ chordFresh base k 4) →
        chordRename M fringe base d e = e) ∧
      chordRename M fringe base d (legName (M.name (M.face (M.bigonQ d)))) = chordFresh base 0 4 := by
  obtain ⟨-,-,-,-,Dnd,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨nd,-⟩ := W.slots_nodup T
  obtain ⟨inj,invol,pairs,fix⟩ := chordLegPairs_rename M fringe base nd W.ends mod (M.chordDarts d) Dnd DB
  refine ⟨inj,invol,pairs,fix,pairs (legName (M.name (M.face (M.bigonQ d))),chordFresh base 0 4) ?_⟩
  simp [LiveMap.chordDarts,chordLegPairs]

include W b in
/-- **The new names of the move are not ribbons of the prepared drawing** (Section 14): a name above the base
fixed by the renaming, and the leg name of the corner of a dart of the segment. -/
theorem chordPrepared_fresh (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ e, base ≤ e → chordRename M fringe base d e = e →
      e ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst) ∧
    ∀ o ∈ M.chordDarts d, legName (M.name o) ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst := by
  obtain ⟨-,invol,pairs,-,-⟩ := chordRename_written T W b base mod
  have names : (chordPrepared M fringe base d m).2.1.map Prod.fst =
      (m.2.1.map Prod.fst).map (chordRename M fringe base d) := by
    simp [chordPrepared,Macro.extendWords,Macro.rename,Function.comp_def]
  refine ⟨fun e he fixed mem => ?_,fun o ho mem => ?_⟩
  · rw [names] at mem
    obtain ⟨e',he',ee⟩ := List.mem_map.mp mem
    have : e' = e := by rw [← invol e',ee,fixed]
    have := below e' he'
    omega
  · rw [names] at mem
    obtain ⟨e',he',ee⟩ := List.mem_map.mp mem
    -- the pair of `o`
    have hp : ∃ k, (legName (M.name o),chordFresh base k 4) ∈ chordLegPairs M fringe base 0 (M.chordDarts d) := by
      have fst := chordLegPairs_fst M fringe base 0 (M.chordDarts d)
      have : legName (M.name o) ∈ (chordLegPairs M fringe base 0 (M.chordDarts d)).map Prod.fst := by
        rw [fst]; exact List.mem_map_of_mem ho
      obtain ⟨p,hp,e⟩ := List.mem_map.mp this
      obtain ⟨k,-,ek⟩ := chordLegPairs_snd M fringe base 0 (M.chordDarts d) p hp
      exact ⟨k,by rw [← e,← ek]; exact hp⟩
    obtain ⟨k,hk⟩ := hp
    have := pairs _ hk
    simp only at this
    have e'eq : e' = chordFresh base k 4 := by rw [← invol e',ee,this]
    have := below e' he'
    have := chordFresh_ge base k 4
    omega


include W in
/-- The COPY legs of a vertex of a written state are distinct. -/
theorem WrittenData.legs_nodup' {v : ℕ} (hv : v ∈ M.vertexReps) : (legs v).Nodup :=
  (W.copyLegs v hv).nodup_iff.mpr
    (W.legs_nodup_of (M.blackDarts_nodup.filter _) fun _ ho => (List.mem_filter.mp ho).1)

include W b in
/-- **The COPY legs of the two vertices of the bigon after the renaming** (Theorem 14.10): distinct,
the root of the deleted
`P` and the new name of the leg of the surviving `P` at `x`, the root of the deleted `Q` and the leg of the surviving
`Q` at `y`. -/
theorem chordLegs_written (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    let σ := chordRename M fringe base d
    ((legs (M.vertex (M.bigonP d))).map σ).Nodup ∧ root (M.bigonP d) ∈ (legs (M.vertex (M.bigonP d))).map σ ∧
      chordFresh base 0 4 ∈ (legs (M.vertex (M.bigonP d))).map σ ∧
      ((legs (M.vertex (M.bigonQ d))).map σ).Nodup ∧ root (M.bigonQ d) ∈ (legs (M.vertex (M.bigonQ d))).map σ ∧
      legName (M.name (M.face (M.bigonP d))) ∈ (legs (M.vertex (M.bigonQ d))).map σ := by
  intro σ
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,pSB⟩,-,-,⟨vPS,vQS,-⟩⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,Dnd,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨inj,-,-,fix,headσ⟩ := chordRename_written T W b base mod
  obtain ⟨nd,-⟩ := W.slots_nodup T
  have vx := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp pB).1
  have vy := col.vertex_mem_reps _ ((M.mem_blackDarts _).mp qB).1
  -- a slot-0 name of a dart outside the segment is fixed by the renaming
  have fix0 : ∀ i ∈ M.blackDarts, i ∉ M.chordDarts d → ∀ e ∈ shapePiece M root stem fringe (0,i),
      σ e = e := by
    intro i hi iD e he
    refine fix e (fun o ho h => ?_) (fun k h => ?_)
    · subst h
      exact slot_ne M fringe nd hi (DB o ho) (k := 0) (k' := 0) (by omega) (by omega)
        (by simp; exact fun h => iD (h ▸ ho)) he (legName_slot M fringe W.ends (DB o ho))
    · have := below e (W.slot_names T hi 0 (by omega) e he)
      have := chordFresh_ge base k 4
      omega
  -- the roots of the bare surviving corners are their leg names
  have rootS : ∀ i, stem i = [] → i ∈ M.blackDarts → root i = legName (M.name i) := fun i hs hi => by
    have := W.ends i hi
    rw [hs] at this
    exact this
  refine ⟨(W.legs_nodup' T vx).map inj,List.mem_map.mpr ⟨_,W.root_mem pB,fix0 _ pB pD _ (root_slot M fringe _)⟩,
    List.mem_map.mpr ⟨legName (M.name (M.face (M.bigonQ d))),?_,headσ⟩,(W.legs_nodup' T vy).map inj,
    List.mem_map.mpr ⟨_,W.root_mem qB,fix0 _ qB qD _ (root_slot M fringe _)⟩,
    List.mem_map.mpr ⟨legName (M.name (M.face (M.bigonP d))),?_,
      fix0 _ qSB qS _ (legName_slot M fringe W.ends qSB)⟩⟩
  · rw [vPS,← rootS _ C.bareP pSB]; exact W.root_mem pSB
  · rw [vQS,← rootS _ C.bareQ qSB]; exact W.root_mem qSB


include W b in
/-- **The names of the segment and of the chord are distinct** (Section 14): the two names `a'`, `c'` of the
proof, the outer ribbon `e₃` and the inner ribbon `w` of the deleted `Q` stem, the host ribbon `a` read by the deleted
`P`, and the names of the corners of the segment. -/
theorem chordSeg_segNd (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    ((base + 3) :: e₃ :: hostIn (M.bigonP d) :: w :: base :: (chordSeg M fringe base d).flatMap SegTerm.names).Nodup := by
  have col := W.coloured
  obtain ⟨⟨pB,qB,-,-⟩,-,-,-⟩ := b.byShore col W.shored
  obtain ⟨q,-,Deq,lastF,Dnd,DB,pD,qD,-⟩ := chordDarts_facts col W.shored b
  obtain ⟨nd,sep⟩ := W.slots_nodup T
  have belowS : ∀ o ∈ M.blackDarts, ∀ k < 3, ∀ e ∈ shapePiece M root stem fringe (k,o), e < base :=
    fun o ho k hk e he => below e (W.slot_names T ho k hk e he)
  have names := chordTerms_names_nodup M fringe base nd belowS W.ends 0 (M.chordDarts d) Dnd DB
  -- every name of the segment is new or a slot name of a dart of the segment
  have split : ∀ e ∈ (chordSeg M fringe base d).flatMap SegTerm.names,
      base + 6 ≤ e ∨ ∃ o ∈ M.chordDarts d, ∃ k < 3, e ∈ shapePiece M root stem fringe (k,o) := by
    intro e he
    obtain ⟨t,ht,het⟩ := List.mem_flatMap.mp he
    rcases chordTerms_mem M fringe base 0 _ t ht with ⟨o,ho,k,-,rfl⟩ | ⟨o,ho,f,hf,k,-,rfl⟩
    · rw [liveTerm_names] at het
      simp only [List.mem_cons,List.not_mem_nil,or_false] at het
      rcases het with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (chordFresh_ge base k 4)
      · exact Or.inr ⟨o,ho,0,by omega,legName_slot M fringe W.ends (DB o ho)⟩
      · exact Or.inl (chordFresh_ge base k 1)
      · exact Or.inl (chordFresh_ge base k 2)
      · exact Or.inl (chordFresh_ge base k 3)
      · exact Or.inr ⟨o,ho,1,by omega,hostName_slot M fringe o⟩
    · rw [fringeTerm_names] at het
      simp only [List.mem_cons,List.not_mem_nil,or_false] at het
      rcases het with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨o,ho,2,by omega,chainEnd_slot M fringe hf⟩
      · exact Or.inl (chordFresh_ge base k 0)
      · exact Or.inl (chordFresh_ge base k 1)
      · exact Or.inl (chordFresh_ge base k 2)
      · exact Or.inl (chordFresh_ge base k 3)
      · exact Or.inr ⟨o,ho,1,by omega,hostOut_slot M fringe hf⟩
  have slotBelow : ∀ e, (∃ o ∈ M.chordDarts d, ∃ k < 3, e ∈ shapePiece M root stem fringe (k,o)) → e < base := by
    rintro e ⟨o,ho,k,hk,he⟩
    exact belowS o (DB o ho) k hk e he
  -- the `Y` ribbons of the deleted `Q` stem are old ribbons, no slot names
  have ysOld : ∀ e ∈ [w,e₃], e ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) := by
    intro e he hs
    refine sep e hs (List.mem_flatMap.mpr ⟨M.bigonQ d,qB,?_⟩)
    simp only [shapeOld,chainYs,C.stemQ]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp
  have slotIn : ∀ e o, o ∈ M.chordDarts d → ∀ k < 3, e ∈ shapePiece M root stem fringe (k,o) →
      e ∈ (shapeSlots M).flatMap (shapePiece M root stem fringe) := fun e o ho k hk he =>
    List.mem_flatMap.mpr ⟨(k,o),mem_shapeSlots M k o hk (DB o ho),he⟩
  have ysBelow : ∀ e ∈ [w,e₃], e < base := by
    intro e he
    have mem : e ∈ chainYs (stem (M.bigonQ d)) := by
      simp only [chainYs,C.stemQ]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl <;> simp
    exact below e (W.stemNames qB e (List.mem_append_right _ mem))
  have we₃ : w ≠ e₃ := by
    have := W.stemYs _ qB
    rw [C.stemQ] at this
    simpa using this
  -- the host ribbon read by the deleted `P` is a slot ribbon of a dart outside the segment
  obtain ⟨o',o'B,fo',ha⟩ := W.hostIn_slot T pB
  have o'D : o' ∉ M.chordDarts d := by
    intro h
    rw [Deq] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_range] at hi
    rw [← Function.iterate_succ_apply' M.face] at fo'
    change M.face^[i + 1] (M.face (M.bigonQ d)) = M.bigonP d at fo'
    by_cases hlast : i + 1 = q
    · rw [hlast,lastF] at fo'
      obtain ⟨-,-,nd4,-⟩ := b.byShore col W.shored
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd4
      exact nd4.1.1 fo'.symm
    · exact pD (by rw [Deq,← fo']; exact List.mem_map.mpr ⟨i+1,List.mem_range.mpr (by omega),rfl⟩)
  have aBelow : hostIn (M.bigonP d) < base := below _ (W.slot_names T o'B 1 (by omega) _ ha)
  have aNot : ∀ e ∈ (chordSeg M fringe base d).flatMap SegTerm.names, e ≠ hostIn (M.bigonP d) := by
    intro e he h
    subst h
    rcases split _ he with h | ⟨o,ho,k,hk,hok⟩
    · omega
    · exact slot_ne M fringe nd (DB o ho) o'B hk (k' := 1) (by omega)
        (by simp; exact fun _ h => o'D (h ▸ ho)) hok ha
  have ysNot : ∀ y ∈ [w,e₃], ∀ e ∈ (chordSeg M fringe base d).flatMap SegTerm.names, e ≠ y := by
    intro y hy e he h
    subst h
    rcases split _ he with h | ⟨o,ho,k,hk,hok⟩
    · have := ysBelow e hy; omega
    · exact ysOld e hy (slotIn e o ho k hk hok)
  have aY : ∀ y ∈ [w,e₃], hostIn (M.bigonP d) ≠ y := by
    intro y hy h
    exact ysOld y hy (h ▸ List.mem_flatMap.mpr ⟨(1,o'),mem_shapeSlots M 1 o' (by omega) o'B,ha⟩)
  have wB := ysBelow w (by simp)
  have e₃B := ysBelow e₃ (by simp)
  refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,
    List.nodup_cons.mpr ⟨?_,names⟩⟩⟩⟩⟩
  · simp only [List.mem_cons,not_or]
    refine ⟨by omega,by omega,by omega,by omega,fun h => ?_⟩
    rcases split _ h with h' | h'
    · omega
    · have := slotBelow _ h'; omega
  · simp only [List.mem_cons,not_or]
    refine ⟨fun h => aY e₃ (by simp) h.symm,fun h => we₃ h.symm,by omega,fun h => ysNot e₃ (by simp) e₃ h rfl⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨aY w (by simp),by omega,fun h => aNot _ h rfl⟩
  · simp only [List.mem_cons,not_or]
    exact ⟨by omega,fun h => ysNot w (by simp) w h rfl⟩
  · intro h
    rcases split _ h with h' | h'
    · omega
    · have := slotBelow _ h'; omega


include W b in
/-- A ribbon of the drawing that is not a slot ribbon of the stem of a dart of the segment, or is a slot ribbon of a
dart outside it, keeps its name. -/
theorem chordRename_fixes (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) →
      chordRename M fringe base d e = e) ∧
    ∀ i ∈ M.blackDarts, ∀ k < 3, ∀ e ∈ shapePiece M root stem fringe (k,i),
      (k = 0 → i ∉ M.chordDarts d) → chordRename M fringe base d e = e := by
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨-,-,-,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨nd,-⟩ := W.slots_nodup T
  refine ⟨fun e he hs => fix e (fun o ho h => hs ?_) (fun k h => ?_),fun i hi k hk e he hki => fix e (fun o ho h => ?_)
    (fun k' h => ?_)⟩
  · rw [h]; exact List.mem_flatMap.mpr ⟨(0,o),mem_shapeSlots M 0 o (by omega) (DB o ho),
      legName_slot M fringe W.ends (DB o ho)⟩
  · have := below e he; have := chordFresh_ge base k 4; omega
  · subst h
    by_cases k0 : k = 0
    · subst k0
      exact slot_ne M fringe nd hi (DB o ho) (k := 0) (k' := 0) (by omega) (by omega)
        (by simp; exact fun h => hki rfl (h ▸ ho)) he (legName_slot M fringe W.ends (DB o ho))
    · exact slot_ne M fringe nd hi (DB o ho) (k := k) (k' := 0) hk (by omega) (by simp [k0]) he
        (legName_slot M fringe W.ends (DB o ho))
  · have := below e (W.slot_names T hi k hk e he); have := chordFresh_ge base k' 4; omega


include W b in
/-- **The names of the unfolding are new in the prepared drawing** (Section 14). -/
theorem chordSeg_fresh (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2) :
    (∀ t ∈ chordSeg M fringe base d, t.ℓ ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.x ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.yo ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
      t.y ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst) ∧
    base ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst ∧
    base + 3 ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst := by
  obtain ⟨-,-,-,fix,-⟩ := chordRename_written T W b base mod
  obtain ⟨-,-,-,-,-,DB,-,-,-⟩ := chordDarts_facts W.coloured W.shored b
  obtain ⟨freshFixed,freshLeg⟩ := chordPrepared_fresh T W b base below mod
  -- a new name of another kind than a renamed leg is fixed
  have newFixed : ∀ k s, s < 4 → chordRename M fringe base d (chordFresh base k s) = chordFresh base k s := by
    intro k s hs
    refine fix _ (fun o _ h => ?_) (fun k' h => ?_)
    · have := chordFresh_mod base mod k s
      rw [h] at this
      unfold legName at this
      omega
    · exact absurd (chordFresh_inj (by omega) (by omega) h).2 (by omega)
  have newOut : ∀ k s, s < 4 → chordFresh base k s ∉ (chordPrepared M fringe base d m).2.1.map Prod.fst :=
    fun k s hs => freshFixed _ (by have := chordFresh_ge base k s; omega) (newFixed k s hs)
  have baseFixed : ∀ e, base ≤ e → e < base + 6 → chordRename M fringe base d e = e := by
    intro e h₁ h₂
    refine fix e (fun o ho h => ?_) (fun k h => ?_)
    · have := below _ (W.names_of_black T (DB o ho)).1
      omega
    · have := chordFresh_ge base k 4
      omega
  refine ⟨fun t ht => ?_,freshFixed base le_rfl (baseFixed base le_rfl (by omega)),
    freshFixed (base + 3) (by omega) (baseFixed (base + 3) (by omega) (by omega))⟩
  rcases chordTerms_mem M fringe base 0 _ t ht with ⟨o,ho,k,-,rfl⟩ | ⟨o,ho,f,hf,k,-,rfl⟩
  · exact ⟨freshLeg o ho,newOut k 1 (by omega),newOut k 2 (by omega),newOut k 3 (by omega)⟩
  · exact ⟨newOut k 0 (by omega),newOut k 1 (by omega),newOut k 2 (by omega),newOut k 3 (by omega)⟩


include W b in
/-- **The words of the prepared drawing at the names of the chord** (Theorem 14.10): the strand letters on the legs and
roots, the host letter on the host ribbons, `U` on the two `Y` ribbons of the deleted `P` stem and `W` on those of
the deleted `Q` stem, the strand letter of its shore on the leg read by every corner of the segment and the host
letter on its host ribbon. -/
theorem chordPrepared_words (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold) :
    let n := chordNamesOf M hostIn root d e₁ u w e₃ base
    let m₀ := chordPrepared M fringe base d m
    macroWord m₀ n.rx = [(T.L.strand false,false)] ∧ macroWord m₀ n.lx₁ = [(T.L.strand false,false)] ∧
      macroWord m₀ n.ry = [(T.L.strand true,false)] ∧ macroWord m₀ n.ly₂ = [(T.L.strand true,false)] ∧
      macroWord m₀ n.u = macroWord m u ∧ macroWord m₀ n.e₁ = macroWord m u ∧
      macroWord m₀ n.w = macroWord m w ∧ macroWord m₀ n.e₃ = macroWord m w ∧
      macroWord m₀ n.h₁ = [(T.L.host,false)] ∧ macroWord m₀ n.h₂ = [(T.L.host,false)] ∧
      macroWord m₀ n.a = [(T.L.host,false)] ∧ macroWord m₀ n.b = [(T.L.host,false)] ∧
      macroWord m₀ n.ly₁ = [(T.L.strand true,false)] ∧
      (∀ t ∈ chordSeg M fringe base d, macroWord m₀ t.r = [(T.L.strand t.shore,false)] ∧
        macroWord m₀ t.out = [(T.L.host,false)]) ∧
      (∀ a ∈ macroWord m u, a.1 ∈ T.oldLetters) ∧ (∀ a ∈ macroWord m w, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m w) := by
  intro n m₀
  have col := W.coloured
  obtain ⟨⟨pB,qB,qSB,-⟩,⟨spD,sqD,sqS,-⟩,-,-⟩ := b.byShore col W.shored
  obtain ⟨-,-,-,-,-,DB,pD,qD,qS⟩ := chordDarts_facts col W.shored b
  obtain ⟨inj,invol,pairs,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,fixSlot⟩ := chordRename_fixes T W b base below mod
  obtain ⟨-,sep⟩ := W.slots_nodup T
  have word : ∀ e, macroWord m₀ e = macroWord m (chordRename M fringe base d e) :=
    macroWord_chordPrepared M fringe base d m W.wf inj invol
  -- the `Y` ribbons of the deleted stems are no slot names
  have y_old : ∀ i ∈ M.blackDarts, ∀ e ∈ chainYs (stem i), e ∈ m.2.1.map Prod.fst ∧
      e ∉ (shapeSlots M).flatMap (shapePiece M root stem fringe) := fun i hi e he =>
    ⟨W.stemNames hi e (List.mem_append_right _ he),fun hs => sep e hs (List.mem_flatMap.mpr ⟨i,hi,
      List.mem_append_left _ he⟩)⟩
  have yFix : ∀ i ∈ M.blackDarts, ∀ e ∈ chainYs (stem i), chordRename M fringe base d e = e := fun i hi e he =>
    fixOld e (y_old i hi e he).1 (y_old i hi e he).2
  have chP := W.chains _ pB
  have chQ := W.chains _ qB
  rw [C.stemP] at chP
  rw [C.stemQ] at chQ
  obtain ⟨legsP,linkProgram⟩ := chP
  obtain ⟨legsQ,linkQ⟩ := chQ
  have lProgram := linkProgram _ List.mem_cons_self
  have lQ := linkQ _ List.mem_cons_self
  simp only at lProgram lQ
  have yP : ∀ e ∈ [e₁,u], chordRename M fringe base d e = e := fun e he =>
    yFix _ pB e (by rw [C.stemP]; simpa [chainYs] using he)
  have yQ : ∀ e ∈ [w,e₃], chordRename M fringe base d e = e := fun e he =>
    yFix _ qB e (by rw [C.stemQ]; simpa [chainYs] using he)
  have hostW := hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord
  obtain ⟨o',o'B,-,ha⟩ := W.hostIn_slot T pB
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun t ht => ?_,by rw [lProgram.1]; exact lProgram.2.1,lQ.2.1,lQ.2.2⟩
  · show macroWord m₀ (root (M.bigonP d)) = _
    rw [word,fixSlot _ pB 0 (by omega) _ (root_slot M fringe _) (fun _ => pD),
      legsP _ (ReplayTable.head_mem_linkLegs _ _),spD]
  · show macroWord m₀ (legName (M.name (M.bigonP d))) = _
    rw [word,fixSlot _ pB 0 (by omega) _ (legName_slot M fringe W.ends pB) (fun _ => pD),W.legWord T pB,spD]
  · show macroWord m₀ (root (M.bigonQ d)) = _
    rw [word,fixSlot _ qB 0 (by omega) _ (root_slot M fringe _) (fun _ => qD),
      legsQ _ (ReplayTable.head_mem_linkLegs _ _),sqD]
  · show macroWord m₀ (legName (M.name (M.bigonQ d))) = _
    rw [word,fixSlot _ qB 0 (by omega) _ (legName_slot M fringe W.ends qB) (fun _ => qD),W.legWord T qB,sqD]
  · show macroWord m₀ u = _
    rw [word,yP u (by simp)]
  · show macroWord m₀ e₁ = _
    rw [word,yP e₁ (by simp),lProgram.1]
  · show macroWord m₀ w = _
    rw [word,yQ w (by simp)]
  · show macroWord m₀ e₃ = _
    rw [word,yQ e₃ (by simp),lQ.1]
  · show macroWord m₀ (hostName (M.name (M.bigonP d))) = _
    rw [word,fixSlot _ pB 1 (by omega) _ (hostName_slot M fringe _) (by omega),W.hostWord _ pB]
  · show macroWord m₀ (hostName (M.name (M.bigonQ d))) = _
    rw [word,fixSlot _ qB 1 (by omega) _ (hostName_slot M fringe _) (by omega),W.hostWord _ qB]
  · show macroWord m₀ (hostIn (M.bigonP d)) = _
    rw [word,fixSlot _ o'B 1 (by omega) _ ha (by omega),hostW _ pB]
  · show macroWord m₀ (hostName (M.name (M.face (M.bigonP d)))) = _
    rw [word,fixSlot _ qSB 1 (by omega) _ (hostName_slot M fringe _) (by omega),W.hostWord _ qSB]
  · show macroWord m₀ (legName (M.name (M.face (M.bigonP d)))) = _
    rw [word,fixSlot _ qSB 0 (by omega) _ (legName_slot M fringe W.ends qSB) (fun _ => qS),W.legWord T qSB,sqS]
  · rcases chordTerms_mem M fringe base 0 _ t ht with ⟨o,ho,k,-,rfl⟩ | ⟨o,ho,f,hf,k,-,rfl⟩
    · have oB := DB o ho
      have hp := liveTerm_pair M fringe base mod 0 (M.chordDarts d) k o ht
      have back : chordRename M fringe base d (chordFresh base k 4) = legName (M.name o) := by
        have pr : chordRename M fringe base d (legName (M.name o)) = chordFresh base k 4 := pairs _ hp
        rw [← pr,invol]
      refine ⟨?_,?_⟩
      · show macroWord m₀ (chordFresh base k 4) = [(T.L.strand (M.shore o),false)]
        rw [word,back,W.legWord T oB]
      · show macroWord m₀ (hostName (M.name o)) = _
        rw [word,fixSlot _ oB 1 (by omega) _ (hostName_slot M fringe _) (by omega),W.hostWord _ oB]
    · have oB := DB o ho
      obtain ⟨-,-,chf,-,-⟩ := W.leaves o oB f hf
      refine ⟨?_,?_⟩
      · show macroWord m₀ (linkEnd f.leg f.links) = [(T.L.strand f.shore,false)]
        rw [word,fixSlot _ oB 2 (by omega) _ (chainEnd_slot M fringe hf) (by omega)]
        exact chf.1 _ (ReplayTable.linkEnd_mem _ _)
      · show macroWord m₀ f.hostOut = _
        rw [word,fixSlot _ oB 1 (by omega) _ (hostOut_slot M fringe hf) (by omega),W.hostOutWord o oB f hf]


include W b in
/-- **The interior keeps its naturality in the prepared drawing** (Theorem 14.10): the renaming
fixes the ports of the old
nodes and the appended word is read by none of them. -/
theorem chordPrepared_natural (base : ℕ) (below : ∀ x ∈ m.2.1.map Prod.fst, x < base) (mod : base % 3 = 2)
    {e₁ u w e₃ : ℕ} {IO : List ℕ} {Oold : List MacroVertex} (C : ChordAt M old stem fringe d e₁ u w e₃ IO Oold)
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) (macroWord m w) (macroWord m u)
      (fun n' w' => regionValue T.alphabet m.1 (macroWord m) IO Oold
        (Function.update (Function.update c u n') w w'))) :
    ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass false) (macroWord m w) (macroWord m u)
      (fun n' w' => regionValue T.alphabet (chordPrepared M fringe base d m).1
        (macroWord (chordPrepared M fringe base d m)) IO Oold (Function.update (Function.update c u n') w w')) := by
  obtain ⟨inj,invol,-,-,-⟩ := chordRename_written T W b base mod
  obtain ⟨fixOld,-⟩ := chordRename_fixes T W b base below mod
  have word : ∀ e, macroWord (chordPrepared M fringe base d m) e = macroWord m (chordRename M fringe base d e) :=
    macroWord_chordPrepared M fringe base d m W.wf inj invol
  have hn := W.nodes
  have inNodes : ∀ v ∈ Oold, v ∈ m.2.2 := fun v hv =>
    hn.symm.subset (List.mem_append_right _ (C.interior.subset hv))
  have portFix : ∀ v ∈ Oold, ∀ p ∈ v.2, chordRename M fringe base d p.1 = p.1 := fun v hv p hp =>
    fixOld p.1 (W.wf.ports v (inNodes v hv) p hp) (W.old_ports_apart T v (C.interior.subset hv) p hp)
  have same : ∀ e, e ∈ IO ∨ e ∈ portList Oold → macroWord m e = macroWord (chordPrepared M fringe base d m) e := by
    intro e he
    have hp : e ∈ portList Oold := by
      rcases he with he | he
      · exact C.ports.symm.subset (List.mem_append_left _ he)
      · exact he
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hpv
    rw [word,portFix v hv p hp']
  intro c
  have e : (fun n' w' => regionValue T.alphabet (chordPrepared M fringe base d m).1
      (macroWord (chordPrepared M fringe base d m)) IO Oold (Function.update (Function.update c u n') w w')) =
      fun n' w' => regionValue T.alphabet m.1 (macroWord m) IO Oold (Function.update (Function.update c u n') w w') := by
    funext n' w'
    have ws : (chordPrepared M fringe base d m).1 = m.1 ++ [.empty] := rfl
    rw [ws,regionValue_ws_append T.alphabet m.1 [.empty] _ IO Oold _ (fun v hv recipe hr =>
      W.wf.recipes v (inNodes v hv) recipe hr)]
    exact regionValue_congr_word T.alphabet m.1 (macroWord m) _ IO Oold (fun e he => (same e he).symm) _
  rw [e]
  exact natural c

end Chord

end SymPlGH.Record.Direct
