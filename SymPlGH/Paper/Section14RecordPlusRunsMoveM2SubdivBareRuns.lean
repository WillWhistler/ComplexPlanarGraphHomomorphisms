module

public import SymPlGH.Paper.Section14RecordPlusRunsSameDiagramM
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivWrap
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivSide
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendStage

/-!
# The runs of the subdivision when the interval has no piece (Lemma 14.8)

When the moved interval has no piece, the subdivision adds no cups and no crossing: it is the re-rooting of the view
with the program of the subdivision (`Record.m2SubProg`), up to the order of its trees, the numbers of its darts and
the merging of the items of `R (L z)` into those of `L b`. So the two records have the same diagram
(`Record.SameDiagramM`), and the subdivision keeps the runs of the diagram (`m2RotView_runs_bare`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The record with the program of the subdivision. -/
def Record.m2SubProg (v rs : Record) : Record := { v with program := rs.program }

section Grow

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

theorem m2SubProg_grow : Record.ProgGrow v (Record.m2SubProg v rs) :=
  ⟨(m2Subdiv_program_ext (rs := rs) hs : ∃ more, rs.program = v.program ++ more), rfl, rfl, rfl, rfl, rfl⟩

theorem m2SubProg_extends : v.Extends (Record.m2SubProg v rs) :=
  ⟨(m2Subdiv_program_ext (rs := rs) hs : ∃ more, rs.program = v.program ++ more), ⟨[], by simp [Record.m2SubProg]⟩⟩

theorem m2SubProg_sameShape : M2SameShape v (Record.m2SubProg v rs) :=
  ⟨rfl, rfl, rfl, (m2Subdiv_program_ext (rs := rs) hs : ∃ more, rs.program = v.program ++ more), rfl⟩

end Grow

theorem mem_allItems_reading (r : Record) (it : RItem) :
    it ∈ r.allItems ↔ ∃ g < r.faces.length, it ∈ Record.faceReading (r.faces.getD g ([], [], 0)) := by
  unfold Record.allItems Record.faceReading
  constructor
  · intro h
    obtain ⟨f, hf, hit⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hf
    refine ⟨g, hg, ?_⟩
    rw [List.getD_eq_getElem _ _ hg]
    obtain ⟨l, hl, hl'⟩ := List.mem_flatten.mp hit
    exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mpr hl, hl'⟩
  · rintro ⟨g, hg, hit⟩
    rw [List.getD_eq_getElem _ _ hg] at hit
    obtain ⟨l, hl, hl'⟩ := List.mem_flatten.mp hit
    exact List.mem_flatMap.mpr ⟨_, List.getElem_mem hg, List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hl'⟩⟩

section View

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **When the interval has no piece, the subdivision of the view keeps the runs of the diagram.** -/
theorem m2RotView_runs_bare {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hCI : (r.m2RotView ops d).ContentItems K) (hP : PlusInv Cat K (r.m2RotView ops d)) {rs : Record}
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []) :
    PlusRunInvW Cat K rs := by
  obtain ⟨fa, fW, A₀, B₀, F, -, -⟩ := m2RotView_slotFacts_cut ops hM hC hK
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have hpn : v.m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
  have hIL : ∀ n < v.program.length, Record.itemLen Cat rs n = Record.itemLen Cat v n :=
    fun n hn => m2Subdiv_itemLen Cat hs hn
  have hN : ∀ g (hg : g < v.faces.length), ∀ i, ∀ it ∈ faceItems (v.faces[g]) i, it.node < v.program.length :=
    fun g hg i it hit => itemNode_lt_core hIv (mem_allItems (List.getElem_mem hg)
      (mem_dart_of_faceItems (F.nodupLen g hg).2 hit) (F.nodupLen g hg).1 (F.nodupLen g hg).2 hit)
  -- the re-rooting with the grown program
  set vG := Record.m2SubProg v rs with hvG
  have hGI : Record.GrowInv K v :=
    ⟨hIv.backward, hIv.typed, hIv.exprsBelow, hIv.exprBackward, hIv.treesBelow, hIv.itemsOfTrees, hCI⟩
  have hPG := plusInv_extend Cat K hCat hNew hK hGI (m2SubProg_grow hs) hP
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have FG : M2RelabFacts vG d := (m2SubProg_sameShape hs).m2RelabFacts Fv
  have hPR := plusInv_m2Relab Cat K FG hPG
  have hrel : vG.m2Relab d = { v.m2Relab d with program := rs.program } := rfl
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hexprs0 : rs.exprs = v.exprs := by rw [m2Subdiv_exprs hs, hpn]; simp [cupChain]
  have hlen : rs.faces.length = v.faces.length := m2Subdiv_faces_length hs
  have hlenR : (v.m2Relab d).faces.length = v.faces.length := m2Relab_faces_length
  -- the contents
  have hcont : ∀ f, Record.faceContent rs f = Record.faceContent (vG.m2Relab d) f := by
    intro f
    rw [hrel]
    show Record.faceContent rs f = Record.faceContent (v.m2Relab d) f
    rw [m2Relab_faceContent]
    by_cases hf : f < v.faces.length
    · rw [m2Subdiv_faceContent hs hf, faceContent_getElem hf, hpn]; split_ifs <;> rfl
    · unfold Record.faceContent
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have htagEq : Record.nodeTagged Cat K rs = Record.nodeTagged Cat K (vG.m2Relab d) :=
    nodeTagged_congr (r := vG.m2Relab d) rfl (by rw [hexprs0]; rfl)
  -- the readings
  have hread : ∀ g, Record.faceReading (rs.faces.getD g ([], [], 0)) =
      Record.faceReading ((v.m2Relab d).faces.getD g ([], [], 0)) := by
    intro g
    by_cases hg : g < v.faces.length
    · exact F.reading_bare hs hps hg
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  have hslots : ∀ g, Record.readingSlots Cat rs g = Record.readingSlots Cat (vG.m2Relab d) g := by
    intro g
    by_cases hg : g < v.faces.length
    · rw [F.slots_bare hs hps hIL hN hg, hrel]
      symm
      refine readingSlots_extend Cat (r := v.m2Relab d) (r' := { v.m2Relab d with program := rs.program }) (f := g) (f' := g)
        ⟨more, hm⟩ rfl fun it hit => ?_
      rw [m2Relab_faceReading_map hg] at hit
      obtain ⟨it₀, h₀, rfl⟩ := List.mem_map.mp hit
      obtain ⟨i, -, hi⟩ := mem_faceReading_items (F.nodupLen g hg).1 (F.nodupLen g hg).2 h₀
      rw [relabel_node]; exact hN g hg i it₀ hi
    · unfold Record.readingSlots
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [hrel]; simp only; omega)]
      rfl
  -- the trees
  have hperm := R.m2Subdiv_view_crossings hu hI hS hs
  rw [if_pos hps, List.nil_append] at hperm
  have hcr : ∀ κ p, (κ, p) ∈ Record.crossingItems rs ↔ (κ, p) ∈ Record.crossingItems (vG.m2Relab d) :=
    fun κ p => hperm.mem_iff
  have hrd : ∀ κ p e, (κ, p, e) ∈ Record.readoutItems rs ↔ (κ, p, e) ∈ Record.readoutItems (vG.m2Relab d) :=
    fun κ p e => (R.m2Subdiv_view_readouts hu hI hS hs).mem_iff
  have hpi := R.m2Subdiv_view_crossingsKI hu hI hS hs
  rw [if_pos hps, List.nil_append] at hpi
  have hnd' := Fv.invs_keys_nodup
  have hnd : ((Record.crossingInvs rs).map Prod.fst).Nodup := by
    unfold Record.crossingInvs at hnd' ⊢
    exact (hpi.map Prod.fst).nodup_iff.mpr hnd'
  have hsd : Record.sideDual rs = Record.sideDual (vG.m2Relab d) := by
    funext κ c
    have hl : (Record.crossingInvs rs).lookup κ = (Record.crossingInvs (v.m2Relab d)).lookup κ :=
      lookup_eq_of_mem_iff hnd hnd' fun b => by unfold Record.crossingInvs; exact hpi.mem_iff
    unfold Record.sideDual
    rw [hl]
    rfl
  -- the legs at the markers
  obtain ⟨ml₁, rs₁, ma₁⟩ := markers_noLegs (Cat := Cat) (K := K) (s := rs) (es := []) hK hIv.backward hIv.exprsBelow hm
    (by rw [hexprs0, List.append_nil]) (fun e he => absurd he List.not_mem_nil)
  obtain ⟨ml₂, rs₂, ma₂⟩ := markers_noLegs (Cat := Cat) (K := K) (s := vG.m2Relab d) (es := []) hK hIv.backward
    hIv.exprsBelow hm (by rw [List.append_nil]; rfl) (fun e he => absurd he List.not_mem_nil)
  -- the shared leaves
  have hitems : ∀ p, p ∈ Record.itemNodes (vG.m2Relab d) → p ∈ Record.itemNodes rs := by
    intro p hp
    unfold Record.itemNodes at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · refine List.mem_append_left _ (List.mem_append_left _ ?_)
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hp
        refine List.mem_map.mpr ⟨it, ?_, rfl⟩
        obtain ⟨g, hg, hg'⟩ := (mem_allItems_reading _ it).mp hit
        refine (mem_allItems_reading rs it).mpr ⟨g, by rw [hlen, ← hlenR]; rw [hrel] at hg; exact hg, ?_⟩
        rw [hread g]
        rw [hrel] at hg'
        exact hg'
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
        exact List.mem_map.mpr ⟨c, (hcr c.1 c.2).mpr hc, rfl⟩
    · refine List.mem_append_right _ ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map.mpr ⟨c, (hrd c.1 c.2.1 c.2.2).mpr hc, rfl⟩
  have hshared : ∀ q, Record.SharedLeaf K rs q → Record.SharedLeaf K (vG.m2Relab d) q := by
    rintro q ⟨⟨c, o, h1, h2, h3⟩, h4⟩
    refine ⟨⟨c, o, h1, h2, fun p hp => ?_⟩, fun p hp => h4 p (hitems p hp)⟩
    have : p ∈ rs.exprs.flatMap ENode.portRoots := by rw [hexprs0]; exact hp
    exact h3 p this
  have SD : Record.SameDiagramM Cat K (vG.m2Relab d) rs :=
    { program := rfl
      len := by rw [hlen, hrel]; simp only; exact hlenR.symm
      tag := fun f => by rw [htagEq, hcont]
      slots := hslots
      crossings := hcr
      readouts := hrd
      sideDualEq := hsd
      leaf := fun f _ e _ => by rw [ml₁, ml₂]
      starts := fun f _ e _ => by rw [rs₁, rs₂]
      aux := fun f _ e _ => by rw [ma₁, ma₂]
      shared := hshared }
  exact SD.plusRunInvWM hPR.runs

end View

end SymPlGH.Paper.Section14Record
