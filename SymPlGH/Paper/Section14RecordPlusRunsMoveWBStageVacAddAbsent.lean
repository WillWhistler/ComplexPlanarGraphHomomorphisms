module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddCreated
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitOccAbsent

/-!
# The new nodes of the vacuum step occur nowhere before the addition (Theorem 14.10, proof of Lemma 14.23)

The record after the first rotation (`Record.vacTrackY₁`) has the program and the expressions of the record after
the vacuum step, and the contents, the crossings and the readout leaves of the record before it, the content of the
face beyond rotated. So a node written by the vacuum step (the letter `M` at `pA`, its dual at `pAd`, the letter of
the right wire and every later node) occurs nowhere in it (`Record.vacAdd_absent`). The program of the record after
the step holds the letter `M` at `pA` and its dual at `pAd` (`Record.vacAdd_nodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

section Absent

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {i kb kz : ℕ} {ps : StripStack} (C : VacCtx K letters r i kb kz ps) {N : ℕ} {fm fm₂ : BVForm}

/-- **The letter `M` at `pA` and its dual at `pAd`** in the program after the vacuum step. -/
theorem Record.vacAdd_nodes (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm)
    (hL : fm.left = some N) :
    (r.vacFull ops i).program.getD r.program.length .empty = .letter (K.wire N).1 (K.wire N).2 ∧
      (r.vacFull ops i).program.getD (r.vacTrees i (K.wire N)).program.length .empty = .dual r.program.length ∧
      (r.vacTrees i (K.wire N)).program.length < (r.vacFull ops i).program.length ∧
      r.program.length < (r.vacTrees i (K.wire N)).program.length := by
  set rT := r.vacTrees i (K.wire N) with hrT
  obtain ⟨hp₂, -, -⟩ := vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm rT
  obtain ⟨⟨more, hmore⟩, -⟩ := vacFull_ext_disk ops hfm hL
  have hpT : r.program.length < rT.program.length := by
    rw [hrT, vacTrees_program, List.length_append]
    rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> simp [vacNodes]
  have hF : (r.vacFull ops i).program = rT.program ++ ([.dual r.program.length] ++
      (fm.right.toList.map fun b => WordNode.letter (K.wire b).1 (K.wire b).2) ++ more) := by
    rw [hmore, hp₂, List.append_assoc]
  have hv : (vacNodes r.program.length (K.wire N) (r.vacCross i)).getD 0 .empty =
      .letter (K.wire N).1 (K.wire N).2 := by
    rcases r.vacCross i with _ | ⟨κ, p, _ | _⟩ <;> rfl
  refine ⟨?_, ?_, ?_, hpT⟩
  · rw [hF, List.getD_append _ _ _ _ hpT, hrT, vacTrees_program, List.getD_append_right _ _ _ _ (le_refl _),
      Nat.sub_self, hv]
  · rw [hF, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by omega)]
    simp
  · rw [hF]; simp

include C in
/-- **The nodes of the vacuum step occur nowhere in the record after the first rotation.** -/
theorem Record.vacAdd_absent (hF : r.FormsSound K Kt) (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) {vac : Letter → ℕ → ℂ}
    (hvac : ∀ b, K.bank true (K.wire b) → ∀ a, (K.base b).f [a] [] = vac (K.wire b) a)
    (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hFC : Cat.FlatCat) (hFR : Cat.FlatReach)
    (hfm : r.formOfNode (r.faces.getD (r.vacFaceIdx i) ([], [], 0)).2.2 = some fm) (hL : fm.left = some N)
    (hfm₂ : r.formOfNode (r.faces.getD (r.vacFaceIdx (r.graph.vacKb i)) ([], [], 0)).2.2 = some fm₂)
    (F₂ : Record.WrapFacts Cat K (r.vacTrackY₁ ops i N fm fm₂)) {q : ℕ} (hq : r.program.length ≤ q)
    (hq' : q < (r.vacTrackY₁ ops i N fm fm₂).program.length) :
    (∀ p x, ¬ Record.WOcc Cat K (r.vacTrackY₁ ops i N fm fm₂) q p x) ∧
      ∀ B, ¬ Record.WBlockAt Cat K (r.vacTrackY₁ ops i N fm fm₂) q B := by
  have hS := C.stage
  set s₂ := r.vacTrackY₁ ops i N fm fm₂ with hs₂
  obtain ⟨-, hpF, heF, -, -, hbF, -, -, -, -, -, hEF, -⟩ :=
    vac_beyond_stage C hF hK hdim PL ops hrot M hbl hvac hfm hL hfm₂
  have hp : s₂.program = (r.vacFull ops i).program := Record.vacTrackY₁_program ops
  have he : s₂.exprs = (r.vacFull ops i).exprs := Record.vacTrackY₁_exprs ops
  have hext : r.Extends s₂ := by
    obtain ⟨⟨m1, h1⟩, ⟨m2, h2⟩⟩ := hEF
    exact ⟨⟨m1, by rw [hp]; exact h1⟩, ⟨m2, by rw [he]; exact h2⟩⟩
  have hg : WlpGood r := ⟨hS.backward, hS.exprsBelow⟩
  have hback : s₂.ExprsBackward := by
    unfold Record.ExprsBackward at hbF ⊢
    simp only [he]; exact hbF
  have hold : ∀ f < r.faces.length, Record.faceContent r f < r.exprs.length := by
    intro f hf
    rcases stageInv_faceContent_lt hS f with h | h
    · exact h
    · rw [h] at hf; simp at hf
  obtain ⟨hmem₂, hnode₂⟩ := vac_formOfNode_mem hfm₂
  have hfj := C.site.fj_lt
  refine Record.absent_of_prefix_rot hCat hNew hK hFC hFR hg hext F₂.backward hback F₂.covered hq hq'
    (fun f hf => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · rw [Record.vacTrackY₁_length] at hf
    have hc : Record.faceContent s₂ f = if f = r.vacFaceIdx (r.graph.vacKb i) then r.vacC₁ ops i N fm fm₂
        else Record.faceContent r f := by
      unfold Record.faceContent
      rw [hs₂, Record.vacTrackY₁_face ops hf hnode₂]
      split_ifs <;> rfl
    by_cases hfB : f = r.vacFaceIdx (r.graph.vacKb i)
    · rw [if_pos hfB] at hc
      have hcB : fm₂.node < r.exprs.length := by
        have := hold _ hfj; unfold Record.faceContent at this; rw [← hnode₂] at this; exact this
      unfold Record.vacC₁ at hc
      by_cases hY : (r.vacSplit i (K.wire N)).1 = []
      · rw [if_pos hY] at hc; left; rw [hc]; exact hcB
      · rw [if_neg hY] at hc
        right
        set rf := (r.vacDiskRec ops i N fm, fm₂) with hrf
        have heq := vacRotStep_eq ops r hY rf
        have hrotE : (vacRotStep ops r (r.vacSplit i (K.wire N)).1 rf).1.exprs[rf.1.exprs.length + 4]? =
            some (.rotate rf.2.node (itemsLetters' r (r.vacSplit i (K.wire N)).1)) := by
          rw [heq]; exact pushExprs_getElem? _ _ 4 _ rfl
        have hnodeE : (vacRotStep ops r (r.vacSplit i (K.wire N)).1 rf).2.node = rf.1.exprs.length + 4 := by
          rw [heq]; rfl
        have hfr := vacFull_eq ops hfm hL hfm₂
        have hext' : (vacRotStep ops r (r.vacSplit i (K.wire N)).1 rf).1.Extends (r.vacFull ops i) := by
          rw [hfr]; unfold vacBeyondStep
          exact (((vacExt_juxtStep ops N r.program.length _).vacTrans (vacExt_rotStep ops r _ _)).vacTrans
            (vacExt_setContent _ _ _)).vacTrans (vacExt_setForm _ _ _)
        obtain ⟨new, hnew⟩ := hext'.exprs
        have hle : r.exprs.length ≤ rf.1.exprs.length := by
          have h2 := (vacDiskStep_parts ops ops.unitTag r.program.length (r.vacFaceIdx i) fm
            (r.vacTrees i (K.wire N))).2.1
          show r.exprs.length ≤ (vacDiskStep _ _ _ _ _ _).exprs.length
          rw [h2, List.length_append]; exact Nat.le_add_right _ _
        refine ⟨fm₂.node, itemsLetters' r (r.vacSplit i (K.wire N)).1, hcB, ?_, ?_⟩
        · rw [hc, he, hnew, hnodeE, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hrotE).1, hrotE]
        · rw [hc, hnodeE]; show fm₂.node < _; omega
    · rw [if_neg hfB] at hc
      left; rw [hc]; exact hold f hf
  · rw [Record.vacTrackY₁_cross] at hx
    unfold Record.crossingItems at hx
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hx
    exact RTree.crossKN_below t (hS.treesBelow t ht) x hmem
  · rw [Record.vacTrackY₁_reads] at hx
    unfold Record.readoutItems at hx
    obtain ⟨t, ht, hmem⟩ := List.mem_flatMap.mp hx
    exact RTree.readKND_below t (hS.treesBelow t ht) x hmem

end Absent

end SymPlGH.Paper.Section14Record
