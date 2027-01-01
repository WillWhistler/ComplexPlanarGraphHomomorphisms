module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivMoved
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupPortCovers
public import SymPlGH.Paper.Section14RecordPlusRunsCupSubGeneric
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFresh
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivNewPorts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSide
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivData
public import SymPlGH.Paper.Section14RecordPlusRunsTgtCoverNodes
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Subdiv

/-!
# The subdivision with pieces keeps the runs of the diagram (Lemma 14.8)

When the moved interval has a piece, the subdivision of the view of the rotated record is a subdivision by cups and a
crossing of the re-rooted view (`Record.CupSub`) whose placed cups are those of a chain on the ports of the pieces
(`cupDatas_eq_cupSeq`), with the occurrence data (`Record.CupOcc`) and the chain data (`Record.CupChain`) of such a
subdivision (`m2RotView_cupChain`). So the subdivision keeps the runs of the diagram (`m2RotView_runs_pieces`), and
the placed cups have no occurrence of a shared leaf.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The placed cups of the subdivision are a chain on the ports of the pieces.** -/
theorem cupDatas_eq_cupSeq (ws : WordProgram) (s : List Item × List Item) (pn : List ℕ) :
    Cat.cupDatas ws s pn pn.length = cupSeq (Cat.ports ws s.1) (Cat.ports ws (fwdItems pn)) (Cat.ports ws s.2)
      (Cat.ports ws (fwdItems pn)).length := by
  have hW : Cat.ports ws (fwdItems pn) = pn.map fun p => (Cat.flatAddr ws p, false) := by
    rw [ports_fwdItems_piecePorts]; rfl
  have hl : (Cat.ports ws (fwdItems pn)).length = pn.length := by rw [hW]; simp
  rw [hl]
  unfold PlusCatalogue.cupDatas cupSeq
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < pn.length := List.mem_range.mp hi
  unfold PlusCatalogue.cupData
  rw [hW]
  have h1 : Cat.ports ws (s.1 ++ fwdItems (pn.take i)) =
      Cat.ports ws s.1 ++ (pn.map fun p => (Cat.flatAddr ws p, false)).take i := by
    rw [PlusCatalogue.ports, List.flatMap_append, ← PlusCatalogue.ports, ← PlusCatalogue.ports,
      ports_fwdItems_piecePorts]
    unfold piecePorts
    rw [List.map_take]
  have h2 : (Cat.flatAddr ws (pn.getD i 0), false) = (pn.map fun p => (Cat.flatAddr ws p, false)).getD i (0, false) := by
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by simpa using hi')]
    simp
  have h3 : Cat.ports ws (dualRevItems (pn.take i) ++ s.2) =
      dualPorts ((pn.map fun p => (Cat.flatAddr ws p, false)).take i) ++ Cat.ports ws s.2 := by
    unfold PlusCatalogue.ports
    rw [List.flatMap_append]
    congr 1
    simp only [dualRevItems, dualPorts]
    rw [← List.map_take, ← List.map_reverse]
    generalize (pn.take i).reverse = l
    induction l with
    | nil => rfl
    | cons a l ih => simp [PlusCatalogue.itemPorts] at ih ⊢; exact ih
  rw [h1, h2, h3]

section View

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The cut of the face of `ra` and the letters of the readings of the subdivision**, when the moved interval has
a piece. -/
theorem m2RotView_cutSlots {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) {rs : Record} (hs : m2Subdiv (r.m2RotView ops d) d = some rs)
    (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ []) :
    ∃ fa fW A₀ B₀, ∃ F : M2SlotFacts (r.m2RotView ops d) d fa fW A₀ B₀, ∃ u : ℕ, ∃ Pre Rest : List RItem,
      Record.faceReading ((r.m2RotView ops d).faces[fa]'F.hfa) = Pre ++ Rest ∧
      itemLetters (r.m2RotView ops d).program Pre = (r.m2RotView ops d).m2Pos d ∧
      (∀ g < (r.m2RotView ops d).faces.length, g ≠ fa → g ≠ fW →
        Record.readingSlots Cat rs g = Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) g) ∧
      (fW ≠ fa → Record.readingSlots Cat rs fW = replL u (farSlots (2 * (r.m2RotView ops d).keyBound)
        ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length)
        (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fW)) ∧
      Record.readingSlots Cat rs fa = insL (slotsOf Cat (r.m2RotView ops d) Pre).length
        ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d)) ++
          nearSlots (2 * (r.m2RotView ops d).keyBound)
            ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length)
        (if fa = fW then replL u (farSlots (2 * (r.m2RotView ops d).keyBound)
          ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length)
          (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fa)
        else Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fa) ∧
      ((Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fW).drop u).take
          ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length =
        (intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d)) ∧
      u + ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length ≤
        (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fW).length ∧
      (slotsOf Cat (r.m2RotView ops d) Pre).length ≤
        (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fa).length ∧
      (fa = fW → (slotsOf Cat (r.m2RotView ops d) Pre).length ≤ u ∨
        u + ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length ≤
          (slotsOf Cat (r.m2RotView ops d) Pre).length) := by
  obtain ⟨fa, fW, A₀, B₀, F, cutS, cutA⟩ := m2RotView_slotFacts_cut ops hM hC hK
  have hIv := m2RotView_runInvCore ops hC
  set v := r.m2RotView ops d with hv
  have hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n :=
    fun n hn => m2Subdiv_itemLen Cat hs hn
  have hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length :=
    fun g hg i it hit => itemNode_lt_core hIv (mem_allItems (List.getElem_mem hg)
      (mem_dart_of_faceItems (F.nodupLen g hg).2 hit) (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit)
  have hNm : ∀ it ∈ intervalItems (v.m2Fz d), it.node < v.program.length := by
    intro it hit
    rw [← F.movedW] at hit
    rcases List.mem_append.mp hit with h | h
    · exact hN _ F.hfW _ it h
    · exact hN _ F.hfW _ it (List.mem_of_mem_take h)
  have hY := m2Subdiv_itemLen_Y Cat hs hIv.backward hps (m2Pieces_below (d := d) hIv)
  have hsO := fun g hg h1 h2 => F.slots_other hs hps hIL hN (g := g) hg h1 h2
  by_cases heq : fa = fW
  · subst heq
    obtain ⟨u, Aidx, hA1, hW2, hW3, hA2, hap, hA3⟩ := F.slots_same hs hps hIL hN hNm hY rfl
    have hraV : v.m2Ra d ∈ A₀ ++ v.graph.R (v.graph.L (v.m2z d)) :: v.m2z d ::
        v.graph.L (v.graph.R (v.m2z d)) :: B₀ := by
      have h : v.m2Ra d ∈ (v.faces[fa]'F.hfa).1.filter (v.graph.m2Keep (v.m2z d)) :=
        List.mem_filter.mpr ⟨F.raIn, F.raKeep⟩
      rw [F.filterW] at h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; simp
        · simp [h]
    have hread := flatMap_cut_at F.nodupW hraV (faceItems (v.faces[fa]'F.hfa))
      (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← F.readW] at hread
    have hAidx := hA3.trans (length_prefix_m2Old v d _ _ _ _)
    exact ⟨fa, fa, A₀, B₀, F, u, _, _, hread, cutS rfl, hsO, fun h => absurd rfl h,
      by rw [if_pos rfl, ← hAidx]; exact hA1, hW2, hW3, by rw [← hAidx]; exact hA2,
      fun _ => by rw [← hAidx]; exact hap⟩
  · obtain ⟨u, Aidx, hW1, hW2, hW3, hA1, hA2, hA3⟩ := F.slots_apart hs hps hIL hN hNm hY heq
    have hread := flatMap_cut_at (F.nodupLen fa F.hfa).1 F.raIn (faceItems (v.faces[fa]'F.hfa))
      (v.stretchItems (v.graph.R (v.m2Ra d))).length
    rw [← faceReading_darts' _ (F.nodupLen fa F.hfa).1 (F.nodupLen fa F.hfa).2] at hread
    have hAidx := hA3.trans (length_prefix_m2Old v d _ _ _ _)
    exact ⟨fa, fW, A₀, B₀, F, u, _, _, hread, cutA heq, hsO, fun _ => hW1,
      by rw [if_neg heq, ← hAidx]; exact hA1, hW2, hW3, by rw [← hAidx]; exact hA2, fun h => absurd h heq⟩

/-- **The subdivision with pieces is a subdivision by cups and a crossing, with its occurrence and chain data.** -/
theorem m2RotView_cupChain {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hl : Cat.WordsListed (r.m2RotView ops d).program) (hold : Cat.OldWords (r.m2RotView ops d).program)
    {r₁ rs : Record} (hcore : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁)
    (hcov : Record.Covered Cat K (r.m2RotView ops d)) (hCI : (r.m2RotView ops d).ContentItems K)
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hfc : FaceCover Cat K (r.m2RotView ops d))
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ []) :
    ∃ fa fW u : ℕ, ∃ hfa : fa < (r.m2RotView ops d).faces.length, ∃ tgt s,
      (r.m2RotView ops d).m2Ra d ∈ ((r.m2RotView ops d).faces[fa]).1 ∧
      (r.m2RotView ops d).exprLegs K ((r.m2RotView ops d).faces[fa]).2.2 = some ([], tgt) ∧
      splitItems (r.m2RotView ops d).program ((r.m2RotView ops d).m2Pos d) tgt = some s ∧
      Record.CupSub Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u
        ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length
        (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2 (Cat.pLen rs.program (Cat.ports rs.program s.1))
        (Cat.traceR rs.program (Cat.plusProgram rs.program)
          (renameP (extRen Cat (r.m2RotView ops d) rs) (Record.tagF Cat K ((r.m2RotView ops d).m2Relab d) fa))
          (Cat.cupDatas rs.program s ((r.m2RotView ops d).m2Pn d) ((r.m2RotView ops d).m2Pn d).length).reverse)
        (Cat.cupFwdR rs.program (Cat.plusProgram rs.program)
          (renameP (extRen Cat (r.m2RotView ops d) rs) (Record.tagF Cat K ((r.m2RotView ops d).m2Relab d) fa))
          (Cat.cupDatas rs.program s ((r.m2RotView ops d).m2Pn d) ((r.m2RotView ops d).m2Pn d).length).reverse) ∧
      Record.CupChain Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u
        ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length
        (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2 (Cat.pLen rs.program (Cat.ports rs.program s.1))
        (renameP (extRen Cat (r.m2RotView ops d) rs) (Record.tagF Cat K ((r.m2RotView ops d).m2Relab d) fa))
        (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems ((r.m2RotView ops d).m2Pn d)))
        (Cat.ports rs.program s.2) ∧
      Record.CupOcc Cat K ((r.m2RotView ops d).m2Relab d) rs fa fW u
        ((intervalItems ((r.m2RotView ops d).m2Fz d)).flatMap (slotG Cat (r.m2RotView ops d))).length
        (2 * (r.m2RotView ops d).keyBound) ((r.m2RotView ops d).m2Wy d).2 (Cat.pLen rs.program (Cat.ports rs.program s.1))
        (Cat.traceR rs.program (Cat.plusProgram rs.program)
          (renameP (extRen Cat (r.m2RotView ops d) rs) (Record.tagF Cat K ((r.m2RotView ops d).m2Relab d) fa))
          (Cat.cupDatas rs.program s ((r.m2RotView ops d).m2Pn d) ((r.m2RotView ops d).m2Pn d).length).reverse)
        (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems ((r.m2RotView ops d).m2Pn d)))
        (dualPorts (Cat.ports rs.program (fwdItems ((r.m2RotView ops d).m2Pn d)))) (Cat.ports rs.program s.2) ∧
      Cat.pLen rs.program (Cat.ports rs.program s.1 ++ Cat.ports rs.program s.2) =
        (Record.readingSlots Cat ((r.m2RotView ops d).m2Relab d) fa).length := by
  have hM₀ := hM
  obtain ⟨fa, fW, A₀, B₀, F, u, Pre, Rest, hread, hpos, hsO, hsW, hsA, hmov, huL, hAle, hapart⟩ :=
    m2RotView_cutSlots (Cat := Cat) ops hM hC hK hs hps
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have hB := hIv.backward
  have hB' : Backward rs.program := by rw [m2Subdiv_program_core hs hcore]; exact hC₁.backward
  have hBnf : Backward (v.m2Nf d).2.1.1 := by rw [← m2Subdiv_program hs]; exact hB'
  have hR0 := m2Subdiv_ren (Cat := Cat) hs hCat hB
  have hR : ProgRename (Cat.plusProgram (v.m2Relab d).program) (Cat.plusProgram rs.program) (extRen Cat v rs) := hR0
  have hE := m2Subdiv_flatExt (Cat := Cat) hs hCat hB
  have hPE := progExt_of_extends Cat hCat hB (m2Subdiv_extends hs)
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hlenR : (v.m2Relab d).faces.length = v.faces.length := m2Relab_faces_length
  have hrsl : rs.faces.length = v.faces.length := m2Subdiv_faces_length hs
  have hqlt : ∀ q < v.program.length, q < rs.program.length := fun q hq => by rw [hm]; simp; omega
  have hqlen : ∀ q < v.program.length, Cat.qLen rs.program (Cat.flatAddr rs.program q) =
      Record.itemLen Cat (v.m2Relab d) q := fun q hq =>
    (itemLen_eq_qLen (Cat := Cat) (hqlt q hq)).symm.trans (m2Subdiv_itemLen Cat hs hq)
  have hflat : ∀ q < v.program.length, extRen Cat v rs (Cat.flatAddr v.program q) = Cat.flatAddr rs.program q :=
    fun q hq => extRen_flat hE hq
  have hraNot : ∀ g (hg : g < v.faces.length), g ≠ fa → v.m2Ra d ∉ (v.faces[g]).1 :=
    fun g hg hne h => hne (face_idx_unique F.disjoint hg F.hfa h F.raIn)
  -- the trees
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  rw [if_neg hps] at hperm
  have hcross : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔
      (κ = 2 * v.keyBound ∧ p = (v.m2Wy d).2) ∨ (κ, p) ∈ Record.crossingItems (v.m2Relab d) := by
    intro κ p
    unfold Record.crossingItems
    rw [hperm.mem_iff]
    simp
  have hcrossRel : ∀ κ p, (κ, p) ∈ Record.crossingItems (v.m2Relab d) → κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p h
    obtain ⟨⟨κ₀, h₀⟩, hlt⟩ := Fv.cross_rel h
    exact ⟨by omega, crossNode_lt_core hIv h₀⟩
  have hreads : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) :=
    fun κ p e => (R.m2Subdiv_view_readouts hu hI hS hs).mem_iff
  have hreadRel : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems (v.m2Relab d) →
      κ ≠ 2 * v.keyBound ∧ p < v.program.length := by
    intro κ p e h
    have h' := Fv.read_rel.mp h
    have hk := Fv.readKeys _ h'
    exact ⟨by simp only at hk; omega, readNode_lt_core hIv h'⟩
  have hfreshS : ∀ g < v.faces.length, ∀ t ∈ Record.readingSlots Cat (v.m2Relab d) g, t.1 ≠ 2 * v.keyBound := by
    intro g hg t ht
    rw [readingSlots_eq_flatMap, m2Relab_faceReading_map hg] at ht
    obtain ⟨it, hit, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
    obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 h₀
    have hfr := (m2RotView_fresh ops hM₀).1 _ (List.getElem_mem hg) i it₀ hi
    unfold slotG at ht
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp ht
    exact hfr
  -- the content of `fa`
  obtain ⟨tgt, s, hlegs, hsplit, htagA, hX, hA⟩ := m2Subdiv_top_data hs hcore hC₁ hIv hcov hCI hCW hl hold hCat hK
    hps F.hfa F.raIn hread hpos
  have hexprs : rs.exprs = v.exprs ++ (cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d)
      v.exprs.length ++ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d)
        (v.exprs.length + (v.m2Pn d).length)) := by
    rw [m2Subdiv_exprs hs, List.append_assoc]
  have hes : ∀ e ∈ cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d) v.exprs.length ++
      cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2Form d).map (v.m2Pos d) (v.exprs.length + (v.m2Pn d).length),
      e.NoLegs := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
    · obtain ⟨p, a', i', rfl⟩ := cupChain_placeCup _ _ _ _ _ e he; trivial
  have htgtLen : ∀ f < (v.m2Relab d).faces.length,
      (runTgt (Cat.plusProgram (v.m2Relab d).program) (Record.tagF Cat K (v.m2Relab d) f) 0).length =
        (Record.readingSlots Cat (v.m2Relab d) f).length := fun f hf => by
    have hf' : f < v.faces.length := by rwa [hlenR] at hf
    rw [length_readingSlots_m2Relab v d hf', tagF_m2Relab]
    exact length_runTgt_tagF hIv hcov hl hold hCW hf'
  have H := Record.cupSub_of_chain (r := v.m2Relab d) hR hK hB hIv.exprsBelow hm hexprs hes
    (by rw [hrsl, hlenR]) (by rw [hlenR]; exact F.hfa) (by rw [hlenR]; exact F.hfW)
    (fun f hf hne => m2Subdiv_tagF_old hs hCat hK hIv hcov (by rwa [hlenR] at hf)
      (hraNot f (by rwa [hlenR] at hf) hne))
    s (v.m2Pn d) htagA hX rfl (m2Subdiv_pLen_pieces hs hcore hIv hps) htgtLen
    (fun f hf hne hneW => hsO f (by rwa [hlenR] at hf) hne hneW) hsW (by rw [hA, hmov]; exact hsA) huL
    (by rw [hA]; exact hAle) (fun h => by rw [hA]; exact hapart h) hcross hcrossRel hreads hreadRel
    (m2Subdiv_itemLen_Y Cat hs hB hps (m2Pieces_below (d := d) hIv))
    (fun f hf t ht => hfreshS f (by rwa [hlenR] at hf) t ht)
  -- the chain data
  have hcd := cupDatas_eq_cupSeq (Cat := Cat) rs.program s (v.m2Pn d)
  have htagS : Record.tagF Cat K rs fa = Cat.chainE rs.program
      (renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) fa))
      (cupSeq (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems (v.m2Pn d))) (Cat.ports rs.program s.2)
        (Cat.ports rs.program (fwdItems (v.m2Pn d))).length) := by rw [htagA, hcd]
  have hsplit' := splitItems_parts v.program _ tgt s hsplit
  have hon := itemsOn_of_wellTyped hIv.typed _ _ hlegs
  have hInP : ∀ it ∈ s.1 ++ s.2, it.InProgram v.program := fun it hit => hon it (by
    simp only [List.nil_append]; rw [← hsplit'.1]; exact hit)
  have hports : Cat.ports rs.program s.1 ++ Cat.ports rs.program s.2 =
      (Cat.ports v.program tgt).map (renamePort (extRen Cat v rs)) := by
    rw [← hsplit'.1]
    refine Eq.trans ?_ (PlusCatalogue.ports_ren hPE (s.1 ++ s.2) hInP)
    unfold PlusCatalogue.ports; rw [List.flatMap_append]; rfl
  have hcF : Record.faceContent v fa = (v.faces[fa]'F.hfa).2.2 := faceContent_getElem F.hfa
  have hfcR := faceCover_m2Relab Fv hfc fa (by rw [hlenR]; exact F.hfa) tgt
    (by rw [m2Relab_faceContent, hcF]; exact hlegs)
  have hmovS : Record.movedS Cat (v.m2Relab d) fW u
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length = (intervalItems (v.m2Fz d)).flatMap (slotG Cat v) :=
    hmov
  have hshV : ∀ q < v.program.length, (Record.SharedLeaf K rs q ↔ Record.SharedLeaf K (v.m2Relab d) q) := by
    intro q hq
    have hGI : Record.GrowInv K v :=
      ⟨hIv.backward, hIv.typed, hIv.exprsBelow, hIv.exprBackward, hIv.treesBelow, hIv.itemsOfTrees, hCI⟩
    have E : Record.ExtOK Cat K v (Record.m2SubProg v rs) := ⟨hCat, hNew, hK, hGI, hcov, m2SubProg_grow hs⟩
    rw [m2RotView_sharedLeaf ops hM₀ hC hK hs q, E.shared hq,
      (runIso_reroot (Cat := Cat) (K := K) (m2Relab_rerootItems Fv)).shared q]
  have C : Record.CupChain Cat K (v.m2Relab d) rs fa fW u
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length (2 * v.keyBound) (v.m2Wy d).2
      (Cat.pLen rs.program (Cat.ports rs.program s.1))
      (renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) fa))
      (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems (v.m2Pn d))) (Cat.ports rs.program s.2) :=
    { lenLe := by show v.program.length ≤ rs.program.length; rw [hm]; simp
      itemLen := fun q hq => m2Subdiv_itemLen Cat hs hq
      letterEq := fun q hq B p => m2Subdiv_letterEq hs hCat hB hq B p
      blockO := fun f hf hne q hq B => m2Subdiv_occ_other hs hCat hB hq hK hIv hcov (by rwa [hlenR] at hf)
        (hraNot f (by rwa [hlenR] at hf) hne) B
      stepO := fun f hf hne q hq B B' h => (m2Subdiv_step_other hs hCat hB hq hK hIv hcov (by rwa [hlenR] at hf)
        (hraNot f (by rwa [hlenR] at hf) hne) B B').mpr h
      tagA := htagS
      blockA := fun q hq B => m2Subdiv_occ_ren hs hCat hB hq _ B
      stepA := fun q hq B B' h => (m2Subdiv_step_ren hs hCat hB hq _ B B').mpr h
      tgtX := by unfold tgtL Record.tgtF; rw [runTgt_progRename hR]
      tgtCov := fun q hq => by
        have h := Record.tgtCover_nodeTagged (Cat := Cat) (K := K) hl hold hIv.typed hcov hq _ hlegs
        have h' := tgtCover_ren hR0 h
        rw [← hports, hflat q hq] at h'
        rw [tagF_m2Relab]
        unfold Record.tagF
        rw [hcF]
        exact h'
      lenW₁ := rfl
      lenWc := m2Subdiv_pLen_pieces hs hcore hIv hps
      coverA := fun q hq => by
        rw [hports]
        exact slotOcc_portCoverB (Cat := Cat) (K := K) (ws' := rs.program) hR hq (hflat q hq) hfcR
      coverC := fun q hq => by rw [hmovS]; exact m2Subdiv_coverC hs hF hCat hIv hB' hps Fv F.relabId hq _
      movedCup := fun q hq hpos κ c sd m hso hm' => F.movedCup hs hF hCat hIv hB' hps Fv hmov hq hpos m hso hm'
      hY := by rw [m2Subdiv_program hs]; exact m2_hY hF hIv hBnf hps
      dualFar := (R.m2Subdiv_sideDual_K0 hu hI hS hs hps).1
      dualNear := (R.m2Subdiv_sideDual_K0 hu hI hS hs hps).2
      ycatL := fun q hq L₀ w R₀ kd' hW hk => by
        rw [m2Subdiv_program hs] at hq hW hk ⊢
        exact m2_ycatL hF hIv hBnf hps hq hW hk
      ycatR := fun q hq kd hk => by
        rw [m2Subdiv_program hs] at hk ⊢
        exact m2_ycatR hF hIv hBnf hps hq hk
      sideB := fun q hq κ c kd hκ => R.m2Subdiv_sideOcc hu hI hS hs hps hCat hIv hq hκ c kd
      keyed := m2Relab_keyed hIv.keyed
      movedWhole := F.movedWhole hIv.keyed hmov
      shared := hshV
      newO := fun f hf hne q hnew hq _ B => m2Subdiv_new_other hs hCat hNew hB hnew hq hK hIv hcov
        (by rwa [hlenR] at hf) (hraNot f (by rwa [hlenR] at hf) hne) B
      newX := fun q hnew hq _ B => m2Subdiv_new_ren hs hCat hNew hB hnew hq _ B
      newW := fun q hnew hq w hw => by
        refine portOccs_ports_new hF hB' hq hnew (rfl : v.program.length = v.program.length) hInP w ?_
        unfold PlusCatalogue.ports at hw ⊢; rw [List.flatMap_append]; exact hw
      newSide := fun q hnew hq κ c kd h => by
        by_contra hκ
        refine sideOcc_new hF hB' rfl hq hnew (fun p' hp' => ?_) h
        rcases hp' with hp' | ⟨e, hp'⟩
        · rcases (hcross κ p').mp hp' with ⟨rfl, -⟩ | h'
          · exact absurd rfl hκ
          · exact (hcrossRel κ p' h').2
        · exact (hreadRel κ p' e ((hreads κ p' e).mp hp')).2
      newY := fun q hnew hq kd hk kd' hk' => by
        rw [m2Subdiv_program hs] at hq hk hk'
        exact m2_newY hF hIv hBnf hps hnew hq hk hk' }
  -- the occurrence data
  have hlinkM : Record.SlotLinked Cat K (v.m2Relab d)
      (Record.movedS Cat (v.m2Relab d) fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length)
      (Record.movedT Cat K (v.m2Relab d) fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length) := by
    unfold Record.movedT
    rw [List.map_take, List.map_drop]
    exact slotLinked_drop_take (slotLinked_reading H.hfW (H.tgtLen fW H.hfW)) u _
  have hcC : ∀ q < v.program.length, Record.PortCover Cat K (v.m2Relab d) rs.program q
      (Cat.ports rs.program (fwdItems (v.m2Pn d)))
      (Record.movedT Cat K (v.m2Relab d) fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length) :=
    fun q hq => portCover_of_portCoverB (r := v.m2Relab d) hq (C.coverC q hq) hlinkM
  have hcF : ∀ q < v.program.length, Record.PortCover Cat K (v.m2Relab d) rs.program q
      [(Cat.flatAddr rs.program (v.m2Wy d).2, false)]
      (Record.movedT Cat K (v.m2Relab d) fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length) :=
    fun q hq => portCover_cat (hqlen q hq) (C.ycatR q hq) (hcC q hq)
  have O : Record.CupOcc Cat K (v.m2Relab d) rs fa fW u
      ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length (2 * v.keyBound) (v.m2Wy d).2
      (Cat.pLen rs.program (Cat.ports rs.program s.1))
      (Cat.traceR rs.program (Cat.plusProgram rs.program)
        (renameP (extRen Cat v rs) (Record.tagF Cat K (v.m2Relab d) fa))
        (Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length).reverse)
      (Cat.ports rs.program s.1) (Cat.ports rs.program (fwdItems (v.m2Pn d)))
      (dualPorts (Cat.ports rs.program (fwdItems (v.m2Pn d)))) (Cat.ports rs.program s.2) :=
    { lenLe := C.lenLe
      itemLen := C.itemLen
      letterEq := C.letterEq
      occO := fun f hf hne q hq B h => (C.blockO f hf hne q hq B).mp h
      fresh := fun q hq hpos => m2Subdiv_fresh hs hCat hB htagS hq (by rw [hqlen q hq]; exact hpos)
      lenW₁ := rfl
      lenWc := C.lenWc
      lenWd := by rw [pLen_dualPorts]; exact C.lenWc
      coverA := fun q hq => portCover_of_portCoverB (r := v.m2Relab d) hq (C.coverA q hq) (slotLinked_reading H.hfa (H.tgtLen fa H.hfa))
      coverC := hcC
      coverD := fun q hq => portCover_dual (hqlen q hq) (hcC q hq) (by rw [H.length_movedT, C.lenWc])
      coverF := fun _ q hq => by rw [C.dualFar]; exact hcF q hq
      coverN := fun hY q hq => by
        rw [C.dualNear]
        have hL : (Record.movedT Cat K (v.m2Relab d) fW u ((intervalItems (v.m2Fz d)).flatMap (slotG Cat v)).length).length =
            Cat.pLen rs.program [(Cat.flatAddr rs.program (v.m2Wy d).2, false)] := by
          rw [H.length_movedT, ← H.lenY hY, itemLen_eq_qLen C.hY]
          simp [PlusCatalogue.pLen, plen_eq]
        exact portCover_dual (hqlen q hq) (hcF q hq) hL
      sideO := fun q hq κ c kd hκ h => (C.sideB q hq κ c kd hκ).mp h }
  have hlenA : Cat.pLen rs.program (Cat.ports rs.program s.1 ++ Cat.ports rs.program s.2) =
      (Record.readingSlots Cat (v.m2Relab d) fa).length := by
    rw [← htgtLen fa (by rw [hlenR]; exact F.hfa), hX]
    unfold PlusCatalogue.ports; rw [List.flatMap_append]
  exact ⟨fa, fW, u, F.hfa, tgt, s, F.raIn, hlegs, hsplit, H, C, O, hlenA⟩

end View

end SymPlGH.Paper.Section14Record
