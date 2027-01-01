module

public import SymPlGH.Even.Direct.Seed.SeedShapeNodes

/-!
# The ribbons of the seed drawing

Lemmas 14.3 and 14.23: the seed drawing is a closed network (distinct ribbon names,
every ribbon at exactly two ports, addresses and recipes inside the word program,
`SeedPlan.macro_wellFormed`); its ribbons carry old letters or one physical letter
(`SeedPlan.seed_letters`); a ribbon of old letters has ends with opposite flags
(`SeedPlan.seed_opposite`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source

variable {K' : Type} [Field K'] [StarRing K'] (T : ReplayTable K')
  {Fld : Type} [Field Fld] {ι : Fld →+* K'} {block : ℕ → ℕ → Fld} {field : Bool → ℕ → ℕ → Fld}
  (E : EntranceCoupons T ι block field) (nm : ℕ → ℕ → ℕ)

/-- Being within `n` passes to larger bounds. -/
theorem Expr.within_mono {n n' : ℕ} (h : n ≤ n') : ∀ e : Expr, e.Within n → e.Within n' :=
  fun _ w => Expr.Within.mono h w

/-- The addresses of a recipe within `n` are below `n`. -/
theorem Expr.addresses_lt {n : ℕ} : ∀ e : Expr, e.Within n → ∀ w ∈ e.addresses, w < n
  | .coupon _ _ _, h, w, hw => by
      simp only [Expr.addresses,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact h.1
      · exact h.2
  | .identity _, h, w, hw => by simp only [Expr.addresses,List.mem_singleton] at hw; exact hw ▸ h
  | .cup _, h, w, hw => by simp only [Expr.addresses,List.mem_singleton] at hw; exact hw ▸ h
  | .cap _, h, w, hw => by simp only [Expr.addresses,List.mem_singleton] at hw; exact hw ▸ h
  | .comp f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact Expr.addresses_lt f h.1 w hw
      · exact Expr.addresses_lt g h.2 w hw
  | .tensor f g, h, w, hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact Expr.addresses_lt f h.1 w hw
      · exact Expr.addresses_lt g h.2 w hw

/-- The fixed words are at most the seed program. -/
theorem fixed_le_seed : E.fixedWords.length ≤ (seedProgram T E).length := by
  simp [seedProgram]

/-- The words of the ribbons of a seed vertex are words of the seed. -/
theorem gadgetRibbons_words (v : SeedVertex) (state : v.state < E.fieldCount v.shore) :
    ∀ p ∈ gadgetRibbons T E nm v, p.2 ∈ seedWordList T E := by
  intro p hp
  simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hp)
  · exact strand_mem_seedWordList T E _
  · exact host_mem_seedWordList T E
  · exact host_mem_seedWordList T E
  · exact strand_mem_seedWordList T E _
  · exact zword_mem_seedWordList T E _ _ state
  · exact strand_mem_seedWordList T E _
  · exact tailRibbons_words T E nm _ _ _ _ (gradeOf_pos _ _) (gradeOf_le _ _ E.N_pos) p hp

variable (S : SeedPlan)

/-- The ribbon names of the seed drawing are the names of its ribbon words. -/
theorem SeedPlan.ribbonNames_eq : (S.macro T E nm).ribbonNames = (S.ribbonWords T E nm).map Prod.fst := by
  simp [Macro.ribbonNames,SeedPlan.macro,List.map_map,Function.comp_def]

/-- The ribbon names of the seed drawing have no repeats. -/
theorem SeedPlan.ribbons_nodup (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup) :
    ((S.ribbonWords T E nm).map Prod.fst).Nodup :=
  (S.ribbonNames_perm T E nm).nodup_iff.mpr (List.nodup_append.mpr ⟨S.shared_nodup nm inj darts,
    S.internals_nodup nm inj darts,fun _ ha _ hb e => S.shared_not_internal nm inj darts ha (e ▸ hb)⟩)

/-- The word of a ribbon of the seed is the word it is written with. -/
theorem SeedPlan.word_of_mem (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) {p : ℕ × Word} (hp : p ∈ S.ribbonWords T E nm) :
    macroWord (S.macro T E nm) p.1 = p.2 := by
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
  exact macroWord_seed T E nm S (S.ribbons_nodup T E nm inj darts) hp (gadgetRibbons_words T E nm v (states v hv) p hpv)

/-- The port names of the seed drawing are the ends of its ribbons. -/
theorem SeedPlan.portNames_perm (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing) :
    ((S.nodes T E nm).flatMap fun v => v.2.map Prod.fst).Perm ((S.ribbons nm).flatMap fun r => [r,r]) := by
  have perm := (S.labels_perm_ends nm darts nx cyc pairing).map Prod.fst
  have names := S.labels_names T E nm
  have e1 : (S.nodes T E nm).flatMap (fun v => v.2.map Prod.fst) = (S.labels nm).flatten.map Prod.fst := by
    rw [List.map_flatten,names,List.flatMap]
  have e2 : ((S.ribbons nm).flatMap ends).map Prod.fst = (S.ribbons nm).flatMap fun r => [r,r] := by
    rw [List.map_flatMap]
    rfl
  rw [e1,← e2]
  exact perm

/-- **The seed drawing is a closed network** (for Lemma 14.13). -/
theorem SeedPlan.macro_wellFormed (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (nx : ℕ → ℕ) (cyc : S.Cycles nm nx) (pairing : S.Pairing)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) : (S.macro T E nm).WellFormed := by
  have ribNd := S.ribbons_nodup T E nm inj darts
  have rperm := S.ribbonNames_perm T E nm
  have pperm := S.portNames_perm T E nm darts nx cyc pairing
  refine ⟨by rw [S.ribbonNames_eq T E nm]; exact ribNd,fun v hv port hport => ?_,fun e he => ?_,fun r hr => ?_,
    fun v hv recipe hrec => ?_⟩
  · rw [S.ribbonNames_eq T E nm]
    have : port.1 ∈ (S.nodes T E nm).flatMap fun v => v.2.map Prod.fst :=
      List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hport⟩
    obtain ⟨r,hr,hmem⟩ := List.mem_flatMap.mp (pperm.subset this)
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hmem
    exact rperm.symm.subset (hmem ▸ hr)
  · rw [S.ribbonNames_eq T E nm] at he
    have heR := rperm.subset he
    have ndR : (S.ribbons nm).Nodup := rperm.nodup_iff.mp ribNd
    change ((S.nodes T E nm).flatMap fun v => v.2.map Prod.fst).count e = 2
    rw [pperm.count_eq]
    have : ∀ l : List ℕ, l.Nodup → (l.flatMap fun r => [r,r]).count e = 2 * l.count e := by
      intro l _
      induction l with
      | nil => simp
      | cons a l ih =>
          simp only [List.flatMap_cons,List.count_append,List.count_cons,List.count_nil]
          rw [ih (List.nodup_cons.mp ‹_›).2]
          split_ifs <;> omega
    rw [this _ ndR,List.count_eq_one_of_mem ndR heR]
  · simp only [SeedPlan.macro,List.mem_map] at hr
    obtain ⟨p,hp,rfl⟩ := hr
    obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
    have hw := gadgetRibbons_words T E nm v (states v hv) p hpv
    exact spellAddr_lt E.fixedWords (seedWordList T E) _ (List.idxOf_lt_length_of_mem hw)
  · refine Expr.within_mono (fixed_le_seed T E) recipe ?_
    simp only [SeedPlan.macro] at hv
    simp only [SeedPlan.nodes,SeedPlan.gadgets,SeedPlan.others,SeedPlan.edgeNodes,List.mem_append,
      List.mem_flatMap,List.mem_map] at hv
    rcases hv with ⟨w,_,hw⟩ | ⟨w,_,hw⟩ | ⟨e,_,rfl⟩
    · simp only [gadgetNodes,List.mem_cons] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | hw
      · simp [cornerNode] at hrec
      · simp [cornerNode] at hrec
      · simp [decoderNode] at hrec
      · simp only [vstateNode,Sum.inr.injEq] at hrec
        exact hrec ▸ E.vnodeWithin _ _
      · simp [copyNode] at hrec
      · have : ∀ g d (ds : List ℕ), ∀ u ∈ tailNodes T E w.shore nm g d ds, ∀ r, u.1 = .inr r →
            r.Within E.fixedWords.length := by
          intro g d ds
          induction ds generalizing g d with
          | nil => simp [tailNodes]
          | cons e rest ih =>
              intro u hu r hr
              simp only [tailNodes,List.mem_cons] at hu
              rcases hu with rfl | rfl | hu
              · simp only [junctionNode,Sum.inr.injEq] at hr
                exact hr ▸ E.jnWithin _ _
              · simp [stripNode] at hr
              · exact ih _ _ u hu r hr
        exact this _ _ _ _ hw _ hrec
    · obtain ⟨d,_,rfl⟩ := hw
      simp [SeedPlan.otherCorner,cornerNode] at hrec
    · simp only [SeedPlan.edgeNode,Sum.inr.injEq] at hrec
      exact hrec ▸ E.edgeWithin

/-- The ends of the tail ribbons: with the ports of the tail nodes, the piece entering at `d` read
flagged, and the dropped letters read as stored, every tail ribbon has both flags. -/
theorem tail_opposite (s : Bool) (Pset : List (ℕ × Bool)) : ∀ (g d : ℕ) (ds : List ℕ),
    (∀ q ∈ (tailNodes T E s nm g d ds).flatMap Prod.snd, q ∈ Pset) → (nm 0 d,true) ∈ Pset →
    (∀ c ∈ d :: ds, (S.dropOf nm c,false) ∈ Pset) →
    (∀ c ∈ d :: ds, S.dropOf nm c = if c = (ds.getLast?).getD d then nm 0 c else nm 1 c) → (d :: ds).Nodup →
    ∀ p ∈ tailRibbons T E nm s g d ds, (p.1,false) ∈ Pset ∧ (p.1,true) ∈ Pset
  | g, d, [], _, top, drops, drop, _, p, hp => by
      simp only [tailRibbons,List.mem_singleton] at hp
      subst hp
      refine ⟨?_,top⟩
      have := drops d List.mem_cons_self
      rw [drop d List.mem_cons_self] at this
      simpa using this
  | g, d, e :: rest, nodesIn, top, drops, drop, nd, p, hp => by
      have jn : ∀ q ∈ (junctionNode (E.jn s g) (nm 0 d) (nm 1 d) (nm 2 e)).2, q ∈ Pset := fun q hq =>
        nodesIn q (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hq⟩)
      have st : ∀ q ∈ (stripNode (T.strip s) (nm 3 e) (nm 2 e) (nm 0 e) (nm 4 e)).2, q ∈ Pset := fun q hq =>
        nodesIn q (List.mem_flatMap.mpr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hq⟩)
      simp only [junctionNode,stripNode,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at jn st
      have lastMem : (rest.getLast?).getD e ∈ e :: rest := by
        cases h : rest.getLast? with
        | none => exact List.mem_cons_self
        | some a => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)
      have same := getLast?_cons_getD e d rest
      have dNe : d ≠ (rest.getLast?).getD e := fun h => (List.nodup_cons.mp nd).1 (h ▸ lastMem)
      simp only [tailRibbons,List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact ⟨jn.1,top⟩
      · refine ⟨?_,jn.2.1⟩
        have := drops d List.mem_cons_self
        rw [drop d List.mem_cons_self,same] at this
        simpa [dNe] using this
      · exact ⟨st.2.1,jn.2.2⟩
      · refine tail_opposite s Pset _ e rest (fun q hq => nodesIn q ?_) st.2.2.2 (fun c hc => drops c
          (List.mem_cons_of_mem _ hc)) (fun c hc => by rw [drop c (List.mem_cons_of_mem _ hc),same])
          (List.nodup_cons.mp nd).2 p hp
        simp only [tailNodes,List.flatMap_cons,List.mem_append]
        exact Or.inr (Or.inr hq)

/-- **The ribbons of old letters of the seed have ends with opposite flags.** -/
theorem SeedPlan.seed_opposite (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (pairing : S.Pairing) (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ e ∈ (S.macro T E nm).ribbonNames, (∀ a ∈ macroWord (S.macro T E nm) e, a.1 ∈ T.oldLetters) →
      (e,false) ∈ (S.macro T E nm).2.2.flatMap Prod.snd ∧ (e,true) ∈ (S.macro T E nm).2.2.flatMap Prod.snd := by
  intro e he old
  set Pset := (S.nodes T E nm).flatMap Prod.snd
  have nodePorts : ∀ u ∈ S.nodes T E nm, ∀ q ∈ u.2, q ∈ Pset := fun u hu q hq => List.mem_flatMap.mpr ⟨u,hu,hq⟩
  rw [S.ribbonNames_eq T E nm] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have word := S.word_of_mem T E nm inj darts states hp
  rw [word] at old
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
  have gad : ∀ u ∈ gadgetNodes T E nm v.shore v.state v.first v.rest (S.hin v.first), u ∈ S.nodes T E nm := fun u hu =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨v,hv,hu⟩)
  have gTail : ∀ u ∈ tailNodes T E v.shore nm (gradeOf E.N (v.rest.length + 1)) v.first v.rest,
      u ∈ S.nodes T E nm := fun u hu => gad u (by
        simp only [gadgetNodes,List.mem_cons]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))
  have gDec : decoderNode (E.dec v.shore v.state) (nm 6 v.first) (nm 5 v.first) ∈ S.nodes T E nm :=
    gad _ (by simp [gadgetNodes])
  have gVs : vstateNode (E.vnode v.shore v.state) (nm 0 v.first) (nm 6 v.first) ∈ S.nodes T E nm :=
    gad _ (by simp [gadgetNodes])
  have phys : ∀ (s : Bool), (T.L.strand s) ∉ T.oldLetters := fun s => by
    cases s
    · exact T.physicalLetters.1
    · exact T.physicalLetters.2.1
  have drops : ∀ c ∈ v.darts, (S.dropOf nm c,false) ∈ Pset := by
    intro c hc
    have mem := pairing.perm.symm.subset (List.mem_flatMap.mpr ⟨v,hv,hc⟩)
    obtain ⟨ed,hed,hc'⟩ := List.mem_flatMap.mp mem
    have node : SeedPlan.edgeNode T E (S.dropOf nm ed.1,S.dropOf nm ed.2) ∈ S.nodes T E nm :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨ed,hed,rfl⟩))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hc'
    rcases hc' with rfl | rfl
    · exact nodePorts _ node _ (by simp [SeedPlan.edgeNode])
    · exact nodePorts _ node _ (by simp [SeedPlan.edgeNode])
  simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hpv
  rcases hpv with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hpv)
  · exact absurd (old _ List.mem_cons_self) (phys _)
  · exact absurd (old _ List.mem_cons_self) T.physicalLetters.2.2
  · exact absurd (old _ List.mem_cons_self) T.physicalLetters.2.2
  · exact absurd (old _ List.mem_cons_self) (phys _)
  · exact ⟨nodePorts _ gDec _ (by simp [decoderNode]),nodePorts _ gVs _ (by simp [vstateNode])⟩
  · exact absurd (old _ List.mem_cons_self) (phys _)
  · refine tail_opposite T E nm S v.shore Pset _ v.first v.rest (fun q hq => ?_) ?_ drops
      (fun c hc => S.dropOf_dart darts v hv c hc) ((List.nodup_flatMap.mp darts).1 v hv) p hpv
    · obtain ⟨u,hu,hq⟩ := List.mem_flatMap.mp hq
      exact nodePorts u (gTail u hu) q hq
    · exact nodePorts _ gVs _ (by simp [vstateNode])

/-- **The ribbons of the seed carry old letters or physical letters.** -/
theorem SeedPlan.seed_letters (inj : NamesInj nm) (darts : (S.verts.flatMap SeedVertex.darts).Nodup)
    (states : ∀ v ∈ S.verts, v.state < E.fieldCount v.shore) :
    ∀ e ∈ (S.macro T E nm).ribbonNames, ∀ a ∈ macroWord (S.macro T E nm) e,
      a.1 ∈ T.oldLetters ∨ T.L.IsPhysicalLetter a := by
  intro e he a ha
  rw [S.ribbonNames_eq T E nm] at he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  rw [S.word_of_mem T E nm inj darts states hp] at ha
  obtain ⟨v,hv,hpv⟩ := List.mem_flatMap.mp hp
  have strand : ∀ s : Bool, a ∈ [(T.L.strand s,false)] → T.L.IsPhysicalLetter a := fun s h => by
    simp only [List.mem_singleton] at h
    subst h
    cases s
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have host : a ∈ [(T.L.host,false)] → T.L.IsPhysicalLetter a := fun h => by
    simp only [List.mem_singleton] at h
    subst h
    exact Or.inr (Or.inr rfl)
  have w := gadgetRibbons_words T E nm v (states v hv) p hpv
  simp only [gadgetRibbons,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hpv
  rcases hpv with ((((⟨d,_,rfl⟩ | ⟨d,_,rfl⟩) | (rfl | rfl | rfl)) | ⟨d,_,rfl⟩) | hpv)
  · exact Or.inr (strand _ ha)
  · exact Or.inr (host ha)
  · exact Or.inr (host ha)
  · exact Or.inr (strand _ ha)
  · exact Or.inl (E.zOld _ _ a ha)
  · exact Or.inr (strand _ ha)
  · have : ∀ g d (ds : List ℕ), ∀ p ∈ tailRibbons T E nm v.shore g d ds, ∃ j, p.2 = E.str v.shore j := by
      intro g d ds
      induction ds generalizing g d with
      | nil => simp [tailRibbons]
      | cons e rest ih =>
          intro p hp
          simp only [tailRibbons,List.mem_cons] at hp
          rcases hp with rfl | rfl | rfl | hp
          · exact ⟨_,rfl⟩
          · exact ⟨_,rfl⟩
          · exact ⟨_,rfl⟩
          · exact ih _ _ p hp
    obtain ⟨j,hj⟩ := this _ _ _ p hpv
    rw [hj] at ha
    exact Or.inl (E.strOld _ _ a ha)

end SymPlGH.Record.Direct
