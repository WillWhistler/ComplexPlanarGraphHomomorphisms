module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Move
public import SymPlGH.Paper.Section14RecordMoveM2DenotesReadouts
public import SymPlGH.Paper.Section14RecordPlusReadoutsSplit

/-!
# The contraction keeps the readout leaves split (Lemma 14.8, Lemma 14.23)

The three stages of the contraction (`m2Op`) keep `Record.ReadoutsSplit`:

* the rotation (`m2RotStage`) keeps the trees and extends the program (`M2RotAgree`);
* the contraction with its cups (`m2Core`): every readout leaf of the merged tree is a readout leaf of the trees of
  the two neighbours, or the readout leaf at the root of the tree of `x` with one more absorbed crossing, by the string
  of the pieces, on the node `|ws| + 2` of the absorption (`M2Run.nf_readoutLeaves`, `readoutShape_absorb`); the
  other trees are old trees, over the extended program (`m2Core_readoutsSplit`);
* the closing (`m2CloseStage`) keeps the trees and appends one node to the program.

So the contraction is a move keeping the split readout leaves (`m2Op_moveSpecReadouts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The closing stage keeps the readout leaves split**: it keeps the trees and appends a node to the program. -/
theorem m2CloseStage_readoutsSplit (dead : Bool) (top pos y : ℕ) {r : Record} (h : r.ReadoutsSplit) :
    (m2CloseStage dead top pos y r).ReadoutsSplit := by
  unfold m2CloseStage
  split
  · exact Record.readoutsSplit_append h rfl ⟨[.dual y], rfl⟩
  · exact h

section Core

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r r₁ r₂ : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- **The contraction with its cups keeps the readout leaves split**: on a record agreeing with a record of the run
where the contraction applies, every readout leaf after it is an old readout leaf, over the extended program, or the
readout leaf at the root of the tree of `x` absorbing the crossing by the string of the pieces, split on the node of
the absorption with one more absorbed crossing. -/
theorem m2Core_readoutsSplit (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (R : M2Run Kt K letters decs PM r nm d st) (hA : M2RotAgree r r₁) (hI₁ : RunInvCore K r₁)
    (hR₁ : r₁.ReadoutsSplit) (h : m2Core r₁ d = some r₂) : r₂.ReadoutsSplit := by
  obtain ⟨hx₀, hx₀', hz₀⟩ := R.record_facts hu
  obtain ⟨hx, hx', hz'⟩ := hA.vertex_facts d hx₀ hx₀' hz₀
  obtain ⟨more, hm⟩ := m2Core_program_ext hI₁ h hx hx' hz' Kt
  have hold : ∀ t ∈ r₁.rtrees, ∀ o ∈ t.readoutLeaves, ReadoutOK r₂.program o := by
    intro t ht o ho
    rw [hm]
    exact readoutOK_append more (hR₁ t ht o ho)
  intro t ht o ho
  change t ∈ r₂.rtrees at ht
  simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, g, hg, rfl⟩
  · rw [m2Core_vertexTrees_d h, List.mem_cons] at hw
    rcases hw with rfl | hw
    · -- the merged tree
      simp only at ho
      rcases R.nf_readoutLeaves hu hI hA o ho with ho' | ho' | ⟨kr, k, z, dd, hp, htx, rfl, hprog, -⟩
      · exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx))) o ho'
      · exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx'))) o ho'
      · -- the absorbed readout leaf
        have hkr : (kr, k, z, dd) ∈ (r₁.treeAt (r₁.graph.m2ra (r₁.m2z d))).2.readoutLeaves :=
          rerootAt_readoutLeaves r₁ _ _ _ (by rw [htx]; simp [RTree.readoutLeaves])
        have htr : (r₁.treeAt (r₁.graph.m2ra (r₁.m2z d))).2 ∈ r₁.rtrees :=
          List.mem_append_left _ (List.mem_map_of_mem (treeAt_mem_d hx))
        have hz := hR₁ _ htr _ hkr
        simp only at hz
        obtain ⟨⟨m₁, hm₁⟩, -, hwy⟩ := m2dWrite_facts (d := d) hI₁ hz'
        have hY := (hwy hp).1
        have hzl : z < (r₁.m2dWy d).1.length := by rw [hm₁, List.length_append]; omega
        have hsh : ReadoutShape (r₁.m2dWy d).1 dd z := by
          rw [hm₁]; exact readoutShape_append _ _ _ _ hz.1 hz.2
        have hprog' : r₂.program = (r₁.m2dWy d).1 ++ absorbNodes (r₁.m2dWy d).1 (r₁.m2dWy d).2 z false := by
          rw [m2Core_program_d h, hprog]
        simp only
        rw [hprog']
        exact ⟨by simp [absorbNodes], readoutShape_absorb _ hY hzl false hsh⟩
    · -- a kept vertex tree
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact hold _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_mem_filter hw'))) o ho
  · rw [m2Core_stretches_d h] at hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    simp only [List.mem_append] at hg
    rcases hg with hg | hg
    · exact hold _ (stretch_mem_rtrees_d hg) o ho
    · split at hg
      · exact hold _ (interval_mem_d hz' hg) o ho
      · simp at hg

end Core

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the readout leaves split** (Lemma 14.8 with Lemma 14.23): the rotation and the closing
keep the trees and extend the program, and the contraction with its cups keeps them split
(`m2Core_readoutsSplit`). -/
theorem m2Op_moveSpecReadouts
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hK : K.DetachedLocal) :
    MoveSpecReadouts Cat K D Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA _ _ hR r' hop
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, hon, hfs, -⟩ := hH
  obtain ⟨R⟩ := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have hAg := m2RotStage_agree ops r d
  have hC₁ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hR₁ : (m2RotStage ops r d).ReadoutsSplit := Record.readoutsSplit_append hR hAg.trees hAg.program
  unfold m2Op at hop
  dsimp only at hop
  obtain ⟨r₂, hcore, rfl⟩ := Option.map_eq_some_iff.mp hop
  exact m2CloseStage_readoutsSplit _ _ _ _ (m2Core_readoutsSplit hu hrun R hAg hC₁ hR₁ hcore)

end Move

end SymPlGH.Paper.Section14Record
