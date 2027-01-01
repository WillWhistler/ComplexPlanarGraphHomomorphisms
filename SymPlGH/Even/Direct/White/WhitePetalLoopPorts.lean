module

public import SymPlGH.Even.Direct.White.WhitePetalLoopFaces
public import SymPlGH.Even.Direct.White.WhitePetalLoopOpposite
public import SymPlGH.Even.Direct.White.WhitePetalNextLeaves

/-!
# The petal meets the physical material of the bundled front only at the outer ribbon of the loop

See Lemma 14.11. In the bundled front of the move of
a white petal, every port of a physical node lies on a ribbon of a physical letter (a leg or a host ribbon) or on a
ribbon read on a face other than the petal, except the outer ribbon `u` of the loop strip
(`tag4Loop_physSide`): the strips and the fringe leaves after the move lie on the faces of the darts that survive the
cut (`tag4Face_stems`, `tag4Face_leaves`), none of which is the petal (`tag4_notPetal`), the inner ribbon of the loop
strip lies on the face before `a`, and the corners, the COPY nodes and the legs of the strips read physical letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- **No face of a surviving dart is the petal** (Lemma 14.11): the face after a black dart other than `pair d` and
`rot d`, and the face before one other than `rot d` and `face (rot d)`, are not the face of `d`. -/
theorem tag4_notPetal {M : LiveMap} (col : M.Coloured)
    (sh : ∀ i < M.count, M.shore (M.rot i) = M.shore i ∧ M.shore (M.pair i) = !M.shore i) {d : ℕ}
    (w : M.WhitePetalAt d) {o : ℕ} (oB : o ∈ M.blackDarts) (oa : o ≠ M.pair d) (odv : o ≠ M.rot d) :
    ¬M.SameFace d (M.pair o) ∧ (o ≠ M.face (M.rot d) → ¬M.SameFace d (M.rotBefore o)) := by
  obtain ⟨-,-,-,-,-,-,-,bEq,rotA,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have olt := ((M.mem_blackDarts o).mp oB).1
  have dlt := w.lt
  refine ⟨fun h => ?_,fun ob h => ?_⟩
  · rcases w.sameFace_petal col sh h with e | e
    · exact oa (by rw [← col.pairPair o olt,e])
    · have rdlt := col.rotLt d dlt
      exact odv (by rw [← col.pairPair o olt,e,col.pairPair _ rdlt])
  · obtain ⟨-,rr⟩ := col.rot_rotBefore o olt
    rcases w.sameFace_petal col sh h with e | e
    · exact odv (by rw [← rr,e])
    · exact ob (by rw [← rr,e,← rotA,bEq])

/-- In a host path, the host ribbon read by a leaf is the start or the ribbon written by an earlier leaf, and so is the
finish. -/
theorem HostPath.mem_hosts : ∀ {start finish : ℕ} {fs : List FringeLeaf}, HostPath start fs finish →
    finish ∈ start :: fs.map FringeLeaf.hostOut ∧ ∀ f ∈ fs, f.hostIn ∈ start :: fs.map FringeLeaf.hostOut
  | start, finish, [], h => ⟨by rw [show finish = start from h]; exact List.mem_cons_self,
      fun f hf => absurd hf List.not_mem_nil⟩
  | start, finish, f :: fs, h => by
      obtain ⟨e,h'⟩ := h
      obtain ⟨fin,ins⟩ := HostPath.mem_hosts h'
      refine ⟨?_,fun g hg => ?_⟩
      · rcases List.mem_cons.mp fin with e' | e'
        · rw [e']; exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e')
      · rcases List.mem_cons.mp hg with rfl | hg
        · rw [e]; exact List.mem_cons_self
        · rcases List.mem_cons.mp (ins g hg) with e' | e'
          · rw [e']; exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e')

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The physical nodes of the bundled front meet the petal only at the outer ribbon of the loop** (Lemma 14.11):
a port of a physical node on a ribbon of old letters read on the petal is the outer ribbon `u` of the loop strip. -/
theorem tag4Loop_physSide (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (oldNP : ∀ v ∈ old, T.physNode v = false) :
    ∀ v ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.2, T.physNode v = true → ∀ p ∈ v.2,
      (∀ a ∈ macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) p.1, a.1 ∈ T.oldLetters) →
      M.SameFace d (tag4Face M hostIn legs root stem fringe d base rf ds p.1) → p.1 = sweepName base 4 1 := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨alt,dvlt,blt,ab,dvb,bb,-,bEq,rotA,-,-,-,vdv,vb,va,sb,-⟩ := w.facts col sh
  have aB : M.pair d ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨alt,ab⟩
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  set mL := T.tag4WriteLoop M hostIn legs root stem fringe d base m with hmL
  set G := tag4Face M hostIn legs root stem fringe d base rf ds with hG
  obtain ⟨-,w₁,wla,w₂,wai,wbo,-,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,vV⟩ := tag4Face_values col hostIn stem fringe rf cB
  have hF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord mL e = macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order nb e
      he).2.2
  have legB : macroWord mL (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [← W.ends _ bB]; exact w₂
  have CW := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
    step mL hF legB
  have LV := T.leaves4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁ order
    step mL hF [] (fun f hf => absurd hf List.not_mem_nil)
  have HW := T.host_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase step mL hF
    wbo
  have HO := T.host_out_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order step mL hF [] (fun f hf => absurd hf List.not_mem_nil)
  have PA := T.paths4 R Pone M M' m hostIn legs physical old root stem fringe W d base w hub hbase step []
    (tag4LoopIn M hostIn stem fringe d) rfl
  have EN := T.ends4 M M' m hostIn legs physical old root stem fringe W d base w step
  have CL := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
  -- ribbons of the strand or host letter carry a letter that is not old
  have nS : ∀ (e : ℕ) (t : Bool), macroWord mL e = [(T.L.strand t,false)] →
      ¬∀ a ∈ macroWord mL e, a.1 ∈ T.oldLetters := fun e t h hh =>
    T.strand_notOld t (hh _ (by rw [h]; exact List.mem_singleton_self _))
  have nH : ∀ e : ℕ, macroWord mL e = [(T.L.host,false)] → ¬∀ a ∈ macroWord mL e, a.1 ∈ T.oldLetters :=
    fun e h hh => T.host_not_old (hh _ (by rw [h]; exact List.mem_singleton_self _))
  -- the strips of the stems and the fringe leaves after the move lie off the petal
  have offPetal : ∀ k ∈ M'.blackDarts, ∀ x, (M.SameFace (M.pair (srcA M d k)) (G x) ∨
      (srcA M d k ≠ M.face (M.rot d) ∧ M.SameFace (M.rotBefore (srcA M d k)) (G x))) → ¬M.SameFace d (G x) := by
    intro k hk x hx hd
    obtain ⟨-,oB,oa,odv⟩ := whitePetal_survivor col sh w step hk
    have olt := ((M.mem_blackDarts _).mp oB).1
    obtain ⟨n₁,n₂⟩ := tag4_notPetal col sh w oB oa odv
    rcases hx with h | ⟨ob,h⟩
    · exact n₁ (hd.trans (h.symm col (col.pairLt _ olt)))
    · exact n₂ ob (hd.trans (h.symm col (col.rot_rotBefore _ olt).1))
  -- a port of a stem strip after the move
  have stemPort : ∀ k ∈ M'.blackDarts, ∀ v ∈ linkNodes (T.strip (M'.shore k)) (root4 M legs root stem d base k)
      (stem4 M legs root stem d base k), ∀ p ∈ v.2, (∀ a ∈ macroWord mL p.1, a.1 ∈ T.oldLetters) →
      ¬M.SameFace d (G p.1) := by
    intro k hk v hv p hp hold
    obtain ⟨-,oB,-,-⟩ := whitePetal_survivor col sh w step hk
    rcases linkNodes_ports _ _ _ v hv p hp with h | h
    · exact absurd hold (nS _ _ ((CW k hk).1 _ h))
    · obtain ⟨l,hl,hpl⟩ := List.mem_flatMap.mp h
      have ob : srcA M d k ≠ M.face (M.rot d) := fun e => by
        rw [stem4_b M legs root stem d base k e] at hl; exact absurd hl List.not_mem_nil
      obtain ⟨f₁,f₂⟩ := tag4Face_stems W hbase F cB dsMem vb oB l hl
      refine offPetal k hk p.1 ?_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hpl
      cases hfl : l.2.2.2 <;> simp only [hfl,Bool.false_eq_true,↓reduceIte] at f₁ f₂ <;>
        rcases hpl with e | e <;> rw [e]
      · exact Or.inl f₁
      · exact Or.inr ⟨ob,f₂⟩
      · exact Or.inr ⟨ob,f₂⟩
      · exact Or.inl f₁
  -- a port of a node of a fringe leaf after the move
  have leafPort : ∀ k ∈ M'.blackDarts, ∀ f ∈ fringe4 M hostIn stem fringe d base [] k, ∀ v ∈ FringeLeaf.nodes T f,
      ∀ p ∈ v.2, (∀ a ∈ macroWord mL p.1, a.1 ∈ T.oldLetters) → ¬M.SameFace d (G p.1) := by
    intro k hk f hf v hv p hp hold
    obtain ⟨-,oB,-,-⟩ := whitePetal_survivor col sh w step hk
    obtain ⟨-,-,cwf,-,-⟩ := LV k hk f hf
    obtain ⟨fi,fl⟩ := tag4Face_leaves W hbase F cB oB f hf
    simp only [FringeLeaf.nodes,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · simp only [decoderNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact offPetal k hk _ (Or.inl fi)
      · exact absurd hold (nS _ _ (cwf.1 _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self)))
    · rcases linkNodes_ports _ _ _ v hv p hp with h | h
      · exact absurd hold (nS _ _ (cwf.1 _ h))
      · obtain ⟨l,hl,hpl⟩ := List.mem_flatMap.mp h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hpl
        rcases hpl with e | e <;> rw [e]
        · exact offPetal k hk _ (Or.inl (fl l hl).1)
        · exact offPetal k hk _ (Or.inl (fl l hl).2)
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact absurd hold (nS _ _ (cwf.1 _ (linkEnd_mem _ _)))
      · obtain ⟨-,ins⟩ := HostPath.mem_hosts (PA k hk)
        rcases List.mem_cons.mp (ins f hf) with e | e
        · exact absurd hold (nH _ (by rw [e]; exact HW k hk))
        · obtain ⟨g,hg,e'⟩ := List.mem_map.mp e
          exact absurd hold (nH _ (by rw [← e']; exact HO k hk g hg))
      · exact absurd hold (nH _ (HO k hk f hf))
  -- a port of a COPY node after the move
  have copyPort : ∀ v₀ ∈ M'.vertexReps, ∀ x ∈ legs4 M legs root stem d base v₀,
      ¬∀ a ∈ macroWord mL x, a.1 ∈ T.oldLetters := by
    intro v₀ hv₀ x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ((CL v₀ hv₀).subset hx)
    have kB : k ∈ M'.blackDarts := (List.mem_filter.mp hk).1
    exact nS _ _ ((CW k kB).1 _ (by rw [linkLegs_eq_cons_tail]; exact List.mem_cons_self))
  -- a port of a corner after the move
  have cornerPort : ∀ k ∈ M'.blackDarts, ∀ x ∈ [legName (M'.name k),
      hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d) k,hostName (M'.name k)],
      ¬∀ a ∈ macroWord mL x, a.1 ∈ T.oldLetters := by
    intro k hk x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [← EN k hk]; exact nS _ _ ((CW k hk).1 _ (linkEnd_mem _ _))
    · obtain ⟨klt,kb⟩ := (M'.mem_blackDarts k).mp hk
      obtain ⟨p,plt,hp⟩ := col'.face_surj k klt
      have pB : p ∈ M'.blackDarts := (M'.mem_blackDarts p).mpr ⟨plt,by rw [← col'.blackFace p plt,hp,kb]⟩
      obtain ⟨fin,-⟩ := HostPath.mem_hosts (PA p pB)
      rw [hp] at fin
      rcases List.mem_cons.mp fin with e | e
      · rw [e]; exact nH _ (HW p pB)
      · obtain ⟨g,hg,e'⟩ := List.mem_map.mp e
        rw [← e']; exact nH _ (HO p pB g hg)
    · exact nH _ (HW k hk)
  -- the physical nodes of the bundled drawing
  intro v hv hph p hp hold hpet
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outer := T.tag4LoopOuter_perm M hostIn legs root stem fringe old d base m
  rw [T.tag4Rest_fix M m hostIn legs physical old root stem fringe W d w] at outer
  have hv' := (region.trans (List.Perm.append_left _ outer)).subset hv
  -- the corners and COPY nodes after the move
  have inCorners : ∀ u ∈ (M.blackDarts.filter fun i => decide (i ∉ [M.rot d,M.pair d,M.face (M.rot d)])).map
      (M.cornerOf T.L hostIn), u ∈ M'.corners T.L (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) :=
    fun u hu => (T.corners4_perm M M' col sh hostIn d w hub step _).symm.subset (List.mem_append_left _ hu)
  have inCopies : ∀ u ∈ (M.vertexReps.filter fun v => decide (v ∉ [M.vertex (M.rot d),M.vertex (M.pair d)])).map
      (fun v => copyNode T.L (legs v)), u ∈ M'.copies T.L (legs4 M legs root stem d base) :=
    fun u hu => (T.copies4_perm M M' col col' sh legs root stem d base w hub step).symm.subset
      (List.mem_append_left _ hu)
  have hubCopy : copyNode T.L (legName (M.name (M.face (M.rot d))) :: tag4OtherLegs M legs root stem d base) ∈
      M'.copies T.L (legs4 M legs root stem d base) :=
    (T.copies4_perm M M' col col' sh legs root stem d base w hub step).symm.subset
      (List.mem_append_right _ (List.mem_singleton_self _))
  have viaCorner : ∀ u ∈ M'.corners T.L (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)), ∀ q ∈ u.2,
      ¬∀ a ∈ macroWord mL q.1, a.1 ∈ T.oldLetters := by
    intro u hu q hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hu
    simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact cornerPort k hk _ (by simp)
    · exact cornerPort k hk _ (by simp)
    · exact cornerPort k hk _ (by simp)
  have viaCopy : ∀ u ∈ M'.copies T.L (legs4 M legs root stem d base), ∀ q ∈ u.2,
      ¬∀ a ∈ macroWord mL q.1, a.1 ∈ T.oldLetters := by
    intro u hu q hq
    obtain ⟨v₀,hv₀,rfl⟩ := List.mem_map.mp hu
    simp only [copyNode,List.mem_map] at hq
    obtain ⟨x,hx,rfl⟩ := hq
    exact copyPort v₀ hv₀ x hx
  have viaPhys4 : ∀ u ∈ T.physical4 M M' hostIn legs root stem fringe d base [], ∀ q ∈ u.2,
      (∀ a ∈ macroWord mL q.1, a.1 ∈ T.oldLetters) → ¬M.SameFace d (G q.1) := by
    intro u hu q hq hq'
    obtain ⟨k,hk,hu⟩ := List.mem_flatMap.mp hu
    rcases List.mem_append.mp hu with hu | hu
    · exact stemPort k hk u hu q hq hq'
    · obtain ⟨f,hf,hu⟩ := List.mem_flatMap.mp hu
      exact leafPort k hk f hf u hu q hq hq'
  have P4 := T.physical4_perm M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order step []
  rcases List.mem_append.mp hv' with hv' | hv'
  · -- the region of the hub
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl | rfl | rfl
    · simp only [copyNode,List.mem_map,List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,
        or_false] at hp
      obtain ⟨x,hx,rfl⟩ := hp
      rcases hx with rfl | rfl | hx | rfl
      · exact absurd hold (nS _ _ w₁)
      · exact absurd hold (nS _ _ w₂)
      · refine absurd hold (viaCopy _ hubCopy (x,false) ?_)
        simp [copyNode,hx]
      · exact absurd hold (nS _ _ wla)
    · simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact absurd hold (nS _ _ w₂)
      · exact absurd hold (nH _ wai)
      · exact absurd hold (nH _ wbo)
    · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact absurd hold (nS _ _ wla)
      · exfalso
        rw [hG,vV] at hpet
        rcases LiveMap.WhitePetalAt.sameFace_petal col sh w hpet with e | e
        · obtain ⟨-,rr⟩ := col.rot_rotBefore _ alt
          exact va (by rw [← rr,e,vdv])
        · obtain ⟨-,rr⟩ := col.rot_rotBefore _ alt
          exact hub (by rw [bEq,rotA,← e,rr])
      · exact absurd hold (nS _ _ w₁)
      · rfl
  · rcases List.mem_append.mp hv' with hv' | hv'
    · -- the material away from the move and the physical nodes of the loop passage
      rcases List.mem_append.mp hv' with hv' | hv'
      · unfold petalRestPhys at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · exact absurd hpet (viaPhys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hv')))) p hp hold)
        · rcases List.mem_append.mp hv' with hv' | hv'
          · rcases List.mem_append.mp hv' with hv' | hv'
            · exact absurd hold (viaCorner v (inCorners v hv') p hp)
            · exact absurd hold (viaCopy v (inCopies v hv') p hp)
          · exact absurd hpet (viaPhys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_right _ hv')))
              p hp hold)
      · unfold tag4LoopPhysical petalLoopPhysical at hv'
        rcases List.mem_append.mp hv' with hv' | hv'
        · refine absurd hpet (viaPhys4 v (P4.symm.subset (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ ?_)))) p hp hold)
          rw [List.append_nil]
          unfold shifted4
          split_ifs at hv' ⊢
          · exact absurd hv' List.not_mem_nil
          · exact hv'
        · exact absurd hpet (viaPhys4 v (P4.symm.subset (List.mem_append_right _ hv')) p hp hold)
    · -- the old nodes and the junctions are not physical
      exfalso
      rcases List.mem_append.mp hv' with hv' | hv'
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv'
        have := oldNP u hu
        simp only [physNode,renameNode] at hph this
        rw [hph] at this
        cases this
      · have key : ∀ x ∈ T.tag4Junctions M hostIn legs root stem fringe d base m, T.physNode x = false := by
          intro x hx
          unfold tag4Junctions petalJunctions at hx
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx <;> (try split_ifs at hx) <;>
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hx <;>
            rcases hx with rfl | rfl <;> simp [physNode,bundleNode,unbundleNode]
        rw [key v hv'] at hph
        cases hph

end ReplayTable

end SymPlGH.Record.Direct
