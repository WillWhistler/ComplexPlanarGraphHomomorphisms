module

public import SymPlGH.Even.Direct.FuseConnPlaces
public import SymPlGH.Even.Direct.White.WhitePetalFuseSpec
public import SymPlGH.Even.Direct.RetireStepLabels

/-!
# The fused owner joins what the disk joined

Lemma 14.23.a and Lemma 14.23 (Lemma 14.23: the strands run through the owners; the
fusion of a disk replaces its nodes by one owner).

Two boundary slots joined through the disk are joined by the fused node (`fusedNode_nfConn`): the nodes at the start
join what the owners of the disk join, the elimination keeps the joins through the disk, the juxtaposition and the
rotation keep the joins of the nodes. A chain of passages of old letters through the nodes of the disk reads, slot by
slot, a chain of joins through the disk: a passage of an owner is a join of its node at the start, and the two slots of
a letter of an internal ribbon are joined across the ribbon (`slotChain_of_passes`). So the fusion writer joins, by
passages of the fused owner, two letters of its ports whose letters were joined by passages through the disk
(`fuseWrite_localJoins`), when no node of the disk is a strip or a host passage and the transport continues the letters
it copies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction) {listOne : ℕ → Bool}
  {tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ}

variable (m : Macro) (O : List MacroVertex) (IO : List ℕ) (Bd : List (ℕ × Bool))

/-- **Two boundary slots joined through the disk are joined by the fused node** (Section 14). -/
theorem fusedNode_nfConn (wf : m.WellFormed) {Z : List MacroVertex} (hn : m.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode m.1 (macroWord m) v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO) (bdNd : (Bd.map Prod.fst).Nodup)
    (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ m.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord m e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord m e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd)
    (htr : T.TransportContinues listOne tsrc) {a b : (ℕ × Bool) × ℕ}
    (ha : a ∈ fuseRowSlots (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) Bd)
    (hb : b ∈ fuseRowSlots (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) Bd)
    (hab : Relation.EqvGen (ElimJoin (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc
      (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) (X.fuseStart m O IO Bd) IO []) a b) :
    NFConn (m.1 ++ X.fuseMoreOf m O IO Bd) listOne tsrc (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))
      (X.fusedNode m O IO Bd) a b := by
  obtain ⟨fits, pf, rowsOK⟩ := X.fuseWrite_reads m O IO Bd wf hn in_names oldBased
  obtain ⟨kinds', inEs⟩ := X.fuseWrite_nodes m O IO Bd wf hn kinds ports
  have h0 := X.fuseNet_init (S := fun _ => True) fits pf kinds' rowsOK ports nd bd_out bdNd inEs
    (fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩)
  have plane' : PlanarRows ((X.fuseStart m O IO Bd).map Prod.fst ++ [(Bd.map Direct.mate).reverse]) := by
    rw [X.fuseStart_fst]; exact plane
  have joined' : RowsJoined ((X.fuseStart m O IO Bd).map Prod.fst) Bd := by
    rw [X.fuseStart_fst]; exact joined
  obtain ⟨hE, -, -⟩ := FuseNet.eliminateAll fits pf IO.length (X.fuseStart m O IO Bd) IO rfl h0 plane' joined'
  obtain ⟨rowPerm, V, hRep, -⟩ := FuseNet.close fits pf hE
  obtain ⟨Rs', hE', hJ'⟩ := elimJoins_eliminate (listOne := listOne) (tsrc := tsrc) fits pf htr IO.length
    (X.fuseStart m O IO Bd) IO h0 (elimJoins_start h0.nodup_ports IO)
  -- no internal ribbon is left
  have hRs : Rs' = [] := by
    have e := hE.ports.length_eq.symm.trans hE'.ports.length_eq
    rw [List.length_append, List.length_append] at e
    have : (bothEnds Rs').length = 0 := by
      have h₀ : (bothEnds ([] : List ℕ)).length = 0 := rfl
      omega
    cases Rs' with
    | nil => rfl
    | cons e Rs' => simp [bothEnds] at this
  subst hRs
  have bdPerm : ((X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
      (X.fuseStart m O IO Bd)).flatMap Prod.fst).Perm Bd := by
    simpa [bothEnds] using hE.ports
  have cur : ∀ {c}, c ∈ fuseRowSlots (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd))) Bd →
      c ∈ fuseRowSlots (macroWord (m.extendWords (X.fuseMoreOf m O IO Bd)))
        ((X.eliminateNF (X.fuseF m O IO Bd) (m.1 ++ X.fuseMoreOf m O IO Bd) (X.fusePA m O IO Bd) IO.length
          (X.fuseStart m O IO Bd)).flatMap Prod.fst) := fun hc =>
    mem_fuseRowSlots.mpr ⟨bdPerm.symm.subset (mem_fuseRowSlots.mp hc).1, (mem_fuseRowSlots.mp hc).2⟩
  obtain ⟨w, hw, haw⟩ := mem_fuseRowSlots_flatMap.mp (cur ha)
  obtain ⟨-, hc⟩ := hJ' w hw a haw b (cur hb) hab
  have hcl := X.nfConn_closeNF (F := X.fuseF m O IO Bd) listOne tsrc pf _ (fun x hx => hE.row_es hx) (fun x hx => by
    obtain ⟨V', G, hN, -⟩ := hE.rep hx
    exact hN.1.2.1) w hw hc
  have closedEs : ∀ q ∈ (X.fusedClosed m O IO Bd).1, q.1 ∈ IO ++ Bd.map Prod.fst := fun q hq =>
    List.mem_append_right _ (List.mem_map_of_mem (rowPerm.subset hq))
  exact X.nfConn_rotKNF listOne tsrc fits pf htr _ (X.fusedClosed m O IO Bd) closedEs hRep hcl

/-! ## Chains of passages through the disk -/

/-- **A slot of a port of the disk reading the place `z`.** -/
def DiskSlot (word : ℕ → Word) (O : List MacroVertex) (c : (ℕ × Bool) × ℕ) (z : ℕ × ℕ) : Prop :=
  c ∈ fuseRowSlots word (O.flatMap Prod.snd) ∧ fuseSlotPlace word c = z

variable {m O IO Bd}

omit [Field K] [StarRing K] in
/-- **Two slots of the disk reading one place are joined through the disk**: they are equal or read one letter of an
internal ribbon at its two ends. -/
theorem diskSlot_same (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (bdNd : (Bd.map Prod.fst).Nodup)
    {ws : WordProgram} {word : ℕ → Word} {nodes₀ : List (List (ℕ × Bool) × NFPay K)} {c c' : (ℕ × Bool) × ℕ}
    {z : ℕ × ℕ} (hc : DiskSlot word O c z) (hc' : DiskSlot word O c' z) :
    Relation.EqvGen (ElimJoin ws listOne tsrc word nodes₀ IO []) c c' := by
  obtain ⟨hcm, hcz⟩ := hc
  obtain ⟨hcm', hcz'⟩ := hc'
  rcases fuseSlotPlace_inj (mem_fuseRowSlots.mp hcm).2 (mem_fuseRowSlots.mp hcm').2 (hcz.trans hcz'.symm) with
    rfl | hre
  · exact Relation.EqvGen.refl _
  · refine Relation.EqvGen.rel _ _ (Or.inr ⟨c.1.1, ?_, List.not_mem_nil, hre⟩)
    obtain ⟨-, h₂, h₃, -, -⟩ := hre
    have p₁ := ports.subset (mem_fuseRowSlots.mp hcm).1
    have p₂ := ports.subset (mem_fuseRowSlots.mp hcm').1
    by_contra hI
    have q₁ : c.1 ∈ Bd := (List.mem_append.mp p₁).resolve_left fun h => hI (mem_bothEnds.mp h)
    have q₂ : c'.1 ∈ Bd := (List.mem_append.mp p₂).resolve_left fun h => hI (h₂ ▸ mem_bothEnds.mp h)
    have e := List.inj_on_of_nodup_map bdNd q₁ q₂ h₂.symm
    rw [e] at h₃
    cases hb : c'.1.2 <;> simp [hb] at h₃

/-- **A passage through a node of the disk is a join through the disk of two slots reading its letters** (Section 14):
the node is an owner, no strip and no host passage, and its strand is a join of its node at the start of the
fusion. -/
theorem diskSlot_passesAt {st : MacroState} (wf : st.1.WellFormed) {Z : List MacroVertex}
    (hn : st.1.2.2.Perm (O ++ Z))
    (kinds' : ∀ v ∈ O, X.FuseNode (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd)
      (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) v)
    (recNodes : ∀ v ∈ O, T.RecordNode st.1 v) {v : MacroVertex} (hv : v ∈ O) {z z' : ℕ × ℕ}
    (h : PassesAt T listOne tsrc st v z z') :
    ∃ c c', DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c z ∧
      DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c' z' ∧
      ElimJoin (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc
        (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) (X.fuseStart st.1 O IO Bd) IO [] c c' := by
  have inO : v ∈ st.1.2.2 := hn.symm.subset (List.mem_append_left _ hv)
  rcases h with ⟨recipe, hrec, j, j', hj, hj', hc⟩ | ⟨yIn, yOut, k, hsh, -, -, -⟩
  · -- the words of the ports of the node
    have hlen : ∀ q ∈ v.2, (macroWord st.1 q.1).length =
        (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd)) q.1).length := fun q hq => by
      rw [macroWord_extendWords st.1 wf _ q.1 (wf.ports v inO q hq)]
    have slotOf : ∀ {jj : ℕ} {zz : ℕ × ℕ}, (v.2.flatMap (portPlaces st))[jj]? = some zz →
        ∃ c, (fuseRowSlots (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) v.2)[jj]? = some c ∧
          DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c zz := by
      intro jj zz hjj
      rw [getElem?_flatMap_portPlaces, Option.map_eq_some_iff] at hjj
      obtain ⟨c, hcj, hcz⟩ := hjj
      have hcm : c ∈ fuseRowSlots (macroWord st.1) v.2 := List.mem_of_getElem? hcj
      rw [fuseRowSlots_congr hlen] at hcj hcm
      refine ⟨c, hcj, mem_fuseRowSlots.mpr ⟨List.mem_flatMap.mpr ⟨v, hv, (mem_fuseRowSlots.mp hcm).1⟩,
        (mem_fuseRowSlots.mp hcm).2⟩, ?_⟩
      rw [← hcz]
      exact (fuseSlotPlace_congr (hlen _ (mem_fuseRowSlots.mp hcm).1)).symm
    obtain ⟨c, hcj, hc₁⟩ := slotOf hj
    obtain ⟨c', hcj', hc₂⟩ := slotOf hj'
    obtain ⟨i, hi, hOi⟩ := List.getElem_of_mem hv
    have hcw : recipe.Conn (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc (true, j) (true, j') :=
      (Expr.conn_congr recipe (fun w hw => (WordProgram.word_append _ _
        (Expr.addresses_lt recipe (wf.recipes v inO recipe hrec) w hw)).symm) _ _).mp hc
    refine ⟨c, c', hc₁, hc₂, Or.inl ⟨(v.2, initPay T (X.fuseF st.1 O IO Bd) (X.fusePA st.1 O IO Bd)
      (X.fuseRowAddr st.1 O IO Bd) i v), List.mem_mapIdx.mpr ⟨i, hi, by rw [hOi]⟩,
      X.nfConn_initPay _ _ _ i (kinds' v hv) hrec hcj hcj' hcw⟩⟩
  · exfalso
    rcases recNodes v hv with ⟨l, hl, e⟩ | ⟨r, e, -⟩
    · rcases hsh with ⟨s, legIn, legOut, rfl⟩ | ⟨g, -, -, rfl⟩
      · simp only [stripNode, Sum.inl.injEq] at e
        exact (T.stripDistinct.2 s).2.2.2 (e ▸ hl)
      · simp only [hostPassNode, Sum.inl.injEq] at e
        exact T.hostPassApart.1 (e ▸ hl)
    · rcases hsh with ⟨s, legIn, legOut, rfl⟩ | ⟨g, -, -, rfl⟩
      · simp [stripNode] at e
      · simp [hostPassNode] at e

/-- **A chain of passages of old letters through the disk reads a chain of joins through the disk** (Section 14): every
letter on the chain is read by a slot of the disk, and any two slots reading its ends are joined through the disk. -/
theorem slotChain_of_passes {st : MacroState} (wf : st.1.WellFormed) {Z : List MacroVertex}
    (hn : st.1.2.2.Perm (O ++ Z))
    (kinds' : ∀ v ∈ O, X.FuseNode (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd)
      (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) v)
    (recNodes : ∀ v ∈ O, T.RecordNode st.1 v) (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd))
    (bdNd : (Bd.map Prod.fst).Nodup) {x y : ℕ × ℕ}
    (h : Relation.EqvGen (fun a b => OldPlace T st a ∧ OldPlace T st b ∧ ∃ v ∈ O, PassesAt T listOne tsrc st v a b)
      x y) :
    ((∃ c, DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c x) ↔
        ∃ c, DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c y) ∧
      ∀ c c', DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c x →
        DiskSlot (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) O c' y →
        Relation.EqvGen (ElimJoin (st.1.1 ++ X.fuseMoreOf st.1 O IO Bd) listOne tsrc
          (macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd))) (X.fuseStart st.1 O IO Bd) IO []) c c' := by
  induction h with
  | rel x y hxy =>
      obtain ⟨-, -, v, hv, hp⟩ := hxy
      obtain ⟨d, d', hd, hd', hj⟩ := X.diskSlot_passesAt wf hn kinds' recNodes hv hp
      refine ⟨⟨fun _ => ⟨d', hd'⟩, fun _ => ⟨d, hd⟩⟩, fun c c' hc hc' => ?_⟩
      exact Relation.EqvGen.trans _ _ _ (diskSlot_same ports bdNd hc hd)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hj) (diskSlot_same ports bdNd hd' hc'))
  | refl x => exact ⟨Iff.rfl, fun c c' hc hc' => diskSlot_same ports bdNd hc hc'⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun c c' hc hc' => Relation.EqvGen.symm _ _ (ih.2 c' c hc' hc)⟩
  | trans x y z _ _ ih₁ ih₂ =>
      refine ⟨ih₁.1.trans ih₂.1, fun c c' hc hc' => ?_⟩
      obtain ⟨d, hd⟩ := ih₁.1.mp ⟨c, hc⟩
      exact Relation.EqvGen.trans _ _ _ (ih₁.2 c d hc hd) (ih₂.2 d c' hd hc')

/-! ## The joins of the fused owner -/

/-- **The fusion writer joins what the disk joined** (for Lemma 14.13): two old letters of the ports of the fused
owner whose letters are joined by passages of old letters through the nodes of the disk are joined by a passage of the
fused owner, when no node of the disk is a strip or a host passage and the transport continues the letters it
copies. -/
theorem fuseWrite_localJoins (htr : T.TransportContinues listOne tsrc) (st : MacroState) (O Z : List MacroVertex)
    (IO : List ℕ) (Bd : List (ℕ × Bool)) (wf : st.1.WellFormed) (hn : st.1.2.2.Perm (O ++ Z))
    (kinds : ∀ v ∈ O, X.FuseNode st.1.1 (macroWord st.1) v) (recNodes : ∀ v ∈ O, T.RecordNode st.1 v)
    (ports : (O.flatMap Prod.snd).Perm (bothEnds IO ++ Bd)) (nd : IO.Nodup) (bd_out : ∀ q ∈ Bd, q.1 ∉ IO)
    (bdNd : (Bd.map Prod.fst).Nodup) (in_names : ∀ e ∈ IO ++ Bd.map Prod.fst, e ∈ st.1.2.1.map Prod.fst)
    (oldBased : ∀ e ∈ IO ++ Bd.map Prod.fst, (∀ a ∈ macroWord st.1 e, a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord st.1 e))
    (plane : PlanarRows (O.map Prod.snd ++ [(Bd.map Direct.mate).reverse])) (joined : RowsJoined (O.map Prod.snd) Bd) :
    LocalJoins T listOne tsrc st (st.afterMove (X.fuseWrite st.1 O IO Bd) []) [] O [X.fusedOwner st.1 O IO Bd] [] := by
  obtain ⟨-, -, -, -, rowEq, -, -, -, prog, names', words', -⟩ :=
    X.fuseWrite_spec st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased plane joined
  obtain ⟨kinds', -⟩ := X.fuseWrite_nodes st.1 O IO Bd wf hn kinds ports
  set word := macroWord (st.1.extendWords (X.fuseMoreOf st.1 O IO Bd)) with hword
  set s' := st.afterMove (X.fuseWrite st.1 O IO Bd) [] with hs'
  -- the boundary ribbons keep their words
  have bdName : ∀ q ∈ Bd, q.1 ∈ st.1.2.1.map Prod.fst := fun q hq =>
    in_names q.1 (List.mem_append_right _ (List.mem_map_of_mem hq))
  have wordS' : ∀ q ∈ Bd, macroWord s'.1 q.1 = word q.1 := fun q hq => by
    rw [hword, macroWord_extendWords st.1 wf _ q.1 (bdName q hq)]
    exact words' q.1 (bdName q hq) (bd_out q hq)
  have slotsS' : fuseRowSlots (macroWord s'.1) Bd = fuseRowSlots word Bd :=
    fuseRowSlots_congr fun q hq => by rw [wordS' q hq]
  -- a letter of the region is read by a boundary slot of the disk
  have regionSlot : ∀ {x}, RegionLetter T s' [X.fusedOwner st.1 O IO Bd] [] x →
      ∃ c, c ∈ fuseRowSlots word Bd ∧ DiskSlot word O c x ∧ OldPlace T s' x := by
    intro x hx
    obtain ⟨hxD, hxOld, hxR⟩ := hx
    obtain ⟨q, hq, hqx⟩ : ∃ q ∈ Bd, q.1 = x.1 := by
      rcases hxR with hf | ⟨v, hv, q, hq, e⟩
      · simp at hf
      · obtain rfl := List.mem_singleton.mp hv
        exact ⟨q, by rw [← rowEq]; exact hq, e⟩
    obtain ⟨e', he', hj⟩ := List.mem_flatMap.mp hxD
    obtain ⟨jj, hjr, hjx⟩ := List.mem_map.mp hj
    have hxlt : x.2 < (word q.1).length := by
      rw [← wordS' q hq, hqx, ← hjx]
      exact List.mem_range.mp hjr
    obtain ⟨k, hk, hkx⟩ := exists_fuseSlotPlace (word := word) q hqx.symm hxlt
    have hqO : q ∈ O.flatMap Prod.snd := ports.symm.subset (List.mem_append_right _ hq)
    exact ⟨(q, k), mem_fuseRowSlots.mpr ⟨hq, hk⟩, ⟨mem_fuseRowSlots.mpr ⟨hqO, hk⟩, hkx⟩, hxOld⟩
  intro x y hx hy zx zy hzx hzy hch
  rw [moveOrigin_nil hzx, moveOrigin_nil hzy] at hch
  obtain ⟨c, hcB, hcx, hxOld⟩ := regionSlot hx
  obtain ⟨c', hcB', hcy, hyOld⟩ := regionSlot hy
  have hslots := (X.slotChain_of_passes wf hn kinds' recNodes ports bdNd hch).2 c c' hcx hcy
  obtain ⟨j, j', hj, hj', hc⟩ := X.fusedNode_nfConn st.1 O IO Bd wf hn kinds ports nd bd_out bdNd in_names oldBased
    plane joined htr hcB hcB' hslots
  refine Relation.EqvGen.rel _ _ ⟨hxOld, hyOld, X.fusedOwner st.1 O IO Bd, List.mem_singleton_self _, Or.inl
    ⟨X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2, rfl, j, j', ?_, ?_, ?_⟩⟩
  · show ((X.fusedNode st.1 O IO Bd).1.flatMap (portPlaces s'))[j]? = some x
    rw [getElem?_flatMap_portPlaces, rowEq, slotsS', ← rowEq, hj, Option.map_some, ← hcx.2]
    exact congrArg some (fuseSlotPlace_congr (by rw [wordS' _ (mem_fuseRowSlots.mp hcB).1]))
  · show ((X.fusedNode st.1 O IO Bd).1.flatMap (portPlaces s'))[j']? = some y
    rw [getElem?_flatMap_portPlaces, rowEq, slotsS', ← rowEq, hj', Option.map_some, ← hcy.2]
    exact congrArg some (fuseSlotPlace_congr (by rw [wordS' _ (mem_fuseRowSlots.mp hcB').1]))
  · show (X.ownerRecipe (X.fuseF st.1 O IO Bd) (X.fusedNode st.1 O IO Bd).2).Conn s'.1.1 listOne tsrc (true, j)
      (true, j')
    rw [show s'.1.1 = st.1.1 ++ X.fuseMoreOf st.1 O IO Bd from prog]
    exact Expr.conn_comp_of_second _ listOne tsrc hc

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
