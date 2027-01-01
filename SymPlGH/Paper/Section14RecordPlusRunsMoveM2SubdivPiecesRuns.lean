module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivPieces

/-!
# The runs of the subdivision with pieces (Lemma 14.8)

The subdivision with pieces is a subdivision by cups and a crossing with its occurrence and chain data
(`m2RotView_cupChain`), so it keeps the runs of the diagram (`m2RotView_runs_pieces`, by
`Record.CupChain.plusRunInvW`). The ports of its placed cups are covered by old occurrences (`Record.CupOcc`), so a
shared leaf, which has no old occurrence, has no occurrence in them (`m2RotView_cups_noShared`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem mem_dualPorts_take {l : List (ℕ × Bool)} {k : ℕ} {w : ℕ × Bool} (h : w ∈ dualPorts (l.take k)) :
    w ∈ dualPorts l := by
  unfold dualPorts at h ⊢
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  exact List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_of_mem_take (List.mem_reverse.mp ha)))

section View

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **When the interval has a piece, the subdivision of the view keeps the runs of the diagram.** -/
theorem m2RotView_runs_pieces {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record} {nm : Naming}
    {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hl : Cat.WordsListed (r.m2RotView ops d).program) (hold : Cat.OldWords (r.m2RotView ops d).program)
    {r₁ rs : Record} (hcore : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁)
    (hcov : Record.Covered Cat K (r.m2RotView ops d)) (hCI : (r.m2RotView ops d).ContentItems K)
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hfc : FaceCover Cat K (r.m2RotView ops d)) (hP : PlusInv Cat K (r.m2RotView ops d))
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) (hps : intervalPieces ((r.m2RotView ops d).m2Fz d) ≠ []) :
    PlusRunInvW Cat K rs := by
  have hM₀ := hM
  obtain ⟨fa, fW, u, hfa, tgt, s, -, -, -, H, C, O, -⟩ :=
    m2RotView_cupChain ops hM hC hK hF hCat hNew hl hold hcore hC₁ hcov hCI hCW hfc hs hps
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM₀
  have hS := m2RotView_sameShape ops r d
  have Fv : M2RelabFacts (r.m2RotView ops d) d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hr := (plusInv_m2Relab Cat K Fv hP).runs
  exact Record.CupChain.plusRunInvW H C O hr (fun q h => m2Subdiv_oldLeaf hs h) (fun q hq => m2Subdiv_oldNode hs hq)

/-- **The placed cups of the subdivision have no occurrence of a shared leaf.** -/
theorem m2RotView_cups_noShared {Dt : Type} [Fintype Dt] [DecidableEq Dt] {st : OState Dt} {r : Record}
    {nm : Naming} {d : ℕ} (hM : M2Facts Kt K letters decs PM r nm d st) (hC : RunInvCore K (m2RotStage ops r d))
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hl : Cat.WordsListed (r.m2RotView ops d).program) (hold : Cat.OldWords (r.m2RotView ops d).program)
    {r₁ rs : Record} (hcore : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁)
    (hcov : Record.Covered Cat K (r.m2RotView ops d)) (hCI : (r.m2RotView ops d).ContentItems K)
    (hCW : ∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord)
    (hfc : FaceCover Cat K (r.m2RotView ops d)) (hP : PlusInv Cat K (r.m2RotView ops d))
    (hs : m2Subdiv (r.m2RotView ops d) d = some rs) {fa : ℕ} (hfa : fa < (r.m2RotView ops d).faces.length)
    (hraIn : (r.m2RotView ops d).m2Ra d ∈ ((r.m2RotView ops d).faces[fa]).1) :
    ∀ tgt s, (r.m2RotView ops d).exprLegs K ((r.m2RotView ops d).faces[fa]).2.2 = some ([], tgt) →
      splitItems (r.m2RotView ops d).program ((r.m2RotView ops d).m2Pos d) tgt = some s →
      ∀ x ∈ Cat.cupDatas rs.program s ((r.m2RotView ops d).m2Pn d) ((r.m2RotView ops d).m2Pn d).length, ∀ q,
        Record.SharedLeaf K (Record.m2SubProg (r.m2RotView ops d) rs) q → ∀ p y,
        ¬ OccLetter (Cat.plusProgram rs.program) (Cat.cupStepM rs.program x.1 x.2.1 x.2.2)
          (Cat.flatAddr rs.program q) p y := by
  intro tgt s hlegs hsplit x hx q hsh p y hy
  by_cases hps : intervalPieces ((r.m2RotView ops d).m2Fz d) = []
  · have hpn : (r.m2RotView ops d).m2Pn d = [] := by unfold Record.m2Pn; rw [hps]; rfl
    rw [hpn] at hx
    simp [PlusCatalogue.cupDatas] at hx
  have hM₀ := hM
  obtain ⟨fa', fW, u, hfa', tgt', s', hra', hlegs', hsplit', H, C, O, -⟩ :=
    m2RotView_cupChain ops hM hC hK hF hCat hNew hl hold hcore hC₁ hcov hCI hCW hfc hs hps
  have hIv := m2RotView_runInvCore ops hC
  obtain ⟨hD, hu, -, hI, -, -, ⟨R⟩⟩ := hM₀
  have hS := m2RotView_sameShape ops r d
  set v := r.m2RotView ops d with hv
  have e : fa' = fa := face_idx_unique hIv.facesNodup.1 hfa' hfa hra' hraIn
  subst e
  rw [hlegs] at hlegs'
  obtain rfl : tgt = tgt' := by simp only [Option.some.injEq, Prod.mk.injEq] at hlegs'; exact hlegs'.2
  rw [hsplit] at hsplit'
  obtain rfl : s = s' := Option.some.inj hsplit'
  have Fv : M2RelabFacts v d := hS.m2RelabFacts (R.m2RelabFacts hu hI.toCore)
  have hr := (plusInv_m2Relab Cat K Fv hP).runs
  -- the shared leaf is an old leaf, shared in the re-rooted view
  obtain ⟨⟨c, o, hlet, -, -⟩, -⟩ := id hsh
  have hq : q < v.program.length := m2Subdiv_oldLeaf hs ⟨c, o, hlet⟩
  have hGI : Record.GrowInv K v :=
    ⟨hIv.backward, hIv.typed, hIv.exprsBelow, hIv.exprBackward, hIv.treesBelow, hIv.itemsOfTrees, hCI⟩
  have E : Record.ExtOK Cat K v (Record.m2SubProg v rs) := ⟨hCat, hNew, hK, hGI, hcov, m2SubProg_grow hs⟩
  have hshR : Record.SharedLeaf K (v.m2Relab d) q :=
    ((runIso_reroot (Cat := Cat) (K := K) (m2Relab_rerootItems Fv)).shared q).mpr ((E.shared hq).mp hsh)
  have hno := hr.sharedNoOcc q hq hshR
  -- the port of the occurrence
  obtain ⟨more, hm⟩ := m2Subdiv_program_ext hs
  have hq' : q < rs.program.length := by rw [hm]; simp; omega
  have hp : p < Record.itemLen Cat (v.m2Relab d) q := by
    have := hy.1
    rw [← itemLen_eq_qLen (Cat := Cat) hq', m2Subdiv_itemLen Cat hs hq] at this
    exact this
  obtain ⟨w, hw, kd, hkd⟩ := occLetter_cupStepM_port hq' hy
  rw [cupDatas_eq_cupSeq] at hx
  unfold cupSeq at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
  have hk' := List.mem_range.mp hk
  simp only [List.mem_append, List.mem_cons] at hw
  rcases hw with (hw | hw) | hw | hw | hw
  · exact portCover_noOcc (O.coverA q hq) hno hp (List.mem_append_left _ hw) hkd
  · exact portCover_noOcc (O.coverC q hq) hno hp (List.mem_of_mem_take hw) hkd
  · subst hw
    exact portCover_noOcc (O.coverC q hq) hno hp (by rw [List.getD_eq_getElem _ _ hk']; exact List.getElem_mem hk')
      hkd
  · exact portCover_noOcc (O.coverD q hq) hno hp (mem_dualPorts_take hw) hkd
  · exact portCover_noOcc (O.coverA q hq) hno hp (List.mem_append_right _ hw) hkd

end View

end SymPlGH.Paper.Section14Record
