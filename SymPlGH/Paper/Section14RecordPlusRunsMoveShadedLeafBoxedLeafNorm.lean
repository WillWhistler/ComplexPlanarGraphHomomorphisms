module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsNormPorts

/-!
# The runs of the shaded doubled leaf: the box of the leaf and the normal form of its tree (proof of Lemma 14.23)

The closed tree of the leaf in normal form (`Record.slLeafTree`) is the normal form of the closed tree of the leaf
before it (`Record.slTu₀`) from a state whose program refers backwards, on which that tree is fine, which is at least
as long as the program before the normal forms and which the program of the normal forms extends
(`Record.slLeaf_norm`). So the nodes of the regrouping of the box along the contour of `slTu₀` carry the occurrences
of a node before the normal forms to the duals of the items of the tree in normal form and back (`Record.slBox_hM`,
`Record.slBox_hM'`), and every such node reads letters (`Record.slBox_hQl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ)

/-- **The closed tree of the leaf in normal form is the normal form of the closed tree before it** (see the head of the
file). -/
theorem slLeaf_norm {r : Record} (hI : RunInv K r) (d : ℕ) :
    ∃ s : WordProgram × ℕ, Backward s.1 ∧ (r.slTu₀ d).Fine s.1 s.2 ∧ ((r.slTu₀ d).norm s).1 = r.slLeafTree d ∧
      (∃ more, r.slProgram d = ((r.slTu₀ d).norm s).2.1.1 ++ more) ∧ (r.sbParts d).sLL.2.length ≤ s.1.length := by
  cases hs : r.graph.slSide d
  · refine ⟨((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length), (Record.sb_sLL_spec hI d).2.1,
      ?_, ?_, ?_, le_refl _⟩
    · rw [Record.slTu₀_side_false r d hs]; exact Record.sl_pre_x hI d
    · rw [Record.slTu₀_side_false r d hs]; unfold Record.slLeafTree; rw [hs]; rfl
    · rw [Record.slTu₀_side_false r d hs]
      obtain ⟨b, eb⟩ := (Record.sl_norm_y hI d shadedKit₀ false).grow
      exact ⟨b, eb⟩
  · refine ⟨(r.slParts d).nx.2.1, (Record.sl_norm_x hI d shadedKit₀ false).backward, ?_, ?_, ⟨[], ?_⟩, ?_⟩
    · rw [Record.slTu₀_side_true r d hs]; exact Record.sl_pre_y hI d
    · rw [Record.slTu₀_side_true r d hs]; unfold Record.slLeafTree; rw [hs]; rfl
    · rw [Record.slTu₀_side_true r d hs, List.append_nil]; rfl
    · obtain ⟨a, ea⟩ := (Record.sl_norm_x hI d shadedKit₀ false).grow
      show _ ≤ (r.slParts d).nx.2.1.1.length
      rw [ea]; simp

/-- **The record after the move extends the program of the regrouping of the box along the contour of `slTu₀`**,
for a closed tree of the leaf in normal form with legs. -/
theorem slBox_regroup_prog (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ}
    (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hu : (r.slLeafTree d).isEmptyEquality = false) :
    ∃ more, r'.program = (slRegroupNodes (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N
      (r.slRf₂ ops d).1).1.program (r.slTu₀ d).clearStubs.contour.reverse).2 ++ more := by
  have hR := slBoxR_ext_out ops scale test hop hN
  have e : slBoxOf ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 =
      slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1 := by
    unfold slBoxOf; rw [if_neg (by simp [hu])]
  have hB : r.slBoxR ops scale d N = slRegroupOut (r.slV d) (some (r.slCfine d)) (slCupChain
      (r.slRf₂ ops d).1.program (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
      (slRegroup (r.slTu₀ d).clearStubs.contour.reverse (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N
        (r.slRf₂ ops d).1))) := by unfold slBoxR; rw [e]
  have h1 := slExt_trans (slCupChain_ext (r.slRf₂ ops d).1.program
    (slStubCups (r.slRf₂ ops d).1.program (r.slTu₀ d) (r.slStubs d))
    (slRegroup (r.slTu₀ d).clearStubs.contour.reverse
      (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1)))
    (slRegroupOut_ext (r.slV d) (some (r.slCfine d)) _)
  rw [← hB] at h1
  obtain ⟨⟨m, hm⟩, -⟩ := slExt_trans h1 hR
  exact ⟨m, by rw [hm, slRegroup_program]⟩

/-- **The nodes of the regrouping carry the occurrences of a node before the normal forms to the duals of the items
of the tree in normal form.** -/
theorem slBox_hM {Pd : PlusData} {Cat : PlusCatalogue Pd} (hF : Cat.FlatCat) (Kt' : OpenKit) (sd : Bool)
    (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ} (hI : RunInv K r)
    (hB' : Backward r'.program) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hu : (r.slLeafTree d).isEmptyEquality = false) :
    ∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slLeafTree d).items = some l →
      PortMap Cat r'.program (Cat.flatAddr r'.program q) (Cat.ports r'.program (dualItems l))
        ((slRegroupNodes (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.program
          (r.slTu₀ d).clearStubs.contour.reverse).1.map fun q' => (Cat.flatAddr r'.program q', false)) := by
  intro q hq l hl
  obtain ⟨s, hBs, hfine, hnorm, ⟨mP, hmP⟩, hle⟩ := slLeaf_norm hI d
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨⟨m₃, hm₃⟩, -⟩ := Record.slRf₂_extends_out ops test scale hop
  have hws : ∃ more, r'.program = ((r.slTu₀ d).norm s).2.1.1 ++ more :=
    ⟨mP ++ m₂ ++ m₃, by rw [hm₃, hm₂, hmP]; simp⟩
  have hs₀ : s.1.length ≤ (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.program.length := by
    have e := congrArg List.length hmP
    simp only [List.length_append] at e
    obtain ⟨⟨a, ea⟩, -, -, -⟩ := (RTree.norm_spec shadedKit₀ false (r.slTu₀ d) s hBs hfine.1 hfine.2.1 hfine.2.2).1
    have e2 := congrArg List.length ea
    simp only [List.length_append] at e2
    simp [slBoxStep, Record.pushExprs_program', hm₂]
    omega
  rw [← hnorm] at hl
  exact portMap_norm_regroup hF hB' Kt' sd (r.slTu₀ d) s hBs hfine.1 hfine.2.1 hfine.2.2 hws hl
    (slBox_regroup_prog ops scale test hop hN hu) hs₀ hq hle

/-- **The nodes of the regrouping carry the occurrences back.** -/
theorem slBox_hM' {Pd : PlusData} {Cat : PlusCatalogue Pd} (hF : Cat.FlatCat) (Kt' : OpenKit) (sd : Bool)
    (test : Bool × RTree × WordProgram → Option ℕ) {r r' : Record} {d N : ℕ} (hI : RunInv K r)
    (hB' : Backward r'.program) (hop : shadedLeafOpAt ops test scale r d = some r')
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hu : (r.slLeafTree d).isEmptyEquality = false) :
    ∀ q, q < (r.sbParts d).sLL.2.length → ∀ l, (r.slLeafTree d).items = some l →
      PortMap Cat r'.program (Cat.flatAddr r'.program q)
        ((slRegroupNodes (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.program
          (r.slTu₀ d).clearStubs.contour.reverse).1.map fun q' => (Cat.flatAddr r'.program q', false))
        (Cat.ports r'.program (dualItems l)) := by
  intro q hq l hl
  obtain ⟨s, hBs, hfine, hnorm, ⟨mP, hmP⟩, hle⟩ := slLeaf_norm hI d
  obtain ⟨m₂, hm₂⟩ := slRf₂_prog_ex ops r d
  obtain ⟨⟨m₃, hm₃⟩, -⟩ := Record.slRf₂_extends_out ops test scale hop
  have hws : ∃ more, r'.program = ((r.slTu₀ d).norm s).2.1.1 ++ more :=
    ⟨mP ++ m₂ ++ m₃, by rw [hm₃, hm₂, hmP]; simp⟩
  have hs₀ : s.1.length ≤ (slBoxStep ops scale (r.graph.slSide d) (r.slLeafTree d) N (r.slRf₂ ops d).1).1.program.length := by
    have e := congrArg List.length hmP
    simp only [List.length_append] at e
    obtain ⟨⟨a, ea⟩, -, -, -⟩ := (RTree.norm_spec shadedKit₀ false (r.slTu₀ d) s hBs hfine.1 hfine.2.1 hfine.2.2).1
    have e2 := congrArg List.length ea
    simp only [List.length_append] at e2
    simp [slBoxStep, Record.pushExprs_program', hm₂]
    omega
  rw [← hnorm] at hl
  exact portMap_norm_regroup_rev hF hB' Kt' sd (r.slTu₀ d) s hBs hfine.1 hfine.2.1 hfine.2.2 hws hl
    (slBox_regroup_prog ops scale test hop hN hu) hs₀ hq hle

/-- **Every node of the program before the normal forms reads letters**, when the catalogue gives every letter a
nonempty word. -/
theorem slBox_hQl {Pd : PlusData} {Cat : PlusCatalogue Pd} (hwl : ∀ a, Cat.wl a ≠ []) {r R : Record} {d : ℕ}
    (hI' : RunInv K R) (hle : (r.sbParts d).sLL.2.length ≤ R.program.length) :
    ∀ q, q < (r.sbParts d).sLL.2.length → 0 < Record.itemLen Cat R q := by
  intro q hq
  have hne := hI'.wordsNonempty q (by omega)
  unfold Record.itemLen PlusCatalogue.flatW
  obtain ⟨a, w, hw⟩ := List.exists_cons_of_ne_nil hne
  rw [hw, List.flatMap_cons, List.length_append]
  have := List.length_pos_of_ne_nil (hwl a)
  omega

end Record

end SymPlGH.Paper.Section14Record
