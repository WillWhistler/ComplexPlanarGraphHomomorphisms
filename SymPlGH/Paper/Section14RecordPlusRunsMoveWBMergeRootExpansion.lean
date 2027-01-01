module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpansion

/-!
# The expansion of the content of the merged face after the dead root is closed (Theorem 14.10, `The diagram`)

The merge with the dead root closed (`Record.mergeCloseRoot`) writes the content of the merged face in the five steps
of `Record.mgContent` and then, when the root crossing of the visit keeps no leaf below it, closes it at the letters
of `U` (`Record.rootCloseOp`). In a well-typed record after it, the expansion with markers of the content of the
merged face is that of the five steps (`Record.nodeTagged_mgContent`) closed once more (`PlusCatalogue.closeO`), the
closing present exactly at a dead root (`Record.nodeTagged_mergeCloseRoot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {Kt : OpenKit} {letters : List ℕ}
  {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem faces_map_content (fs : List (List ℕ × List (List RItem) × ℕ)) (g : List (List RItem) → List (List RItem))
    (f : ℕ) : ((fs.map fun x => (x.1, g x.2.1, x.2.2)).getD f ([], [], 0)).2.2 = (fs.getD f ([], [], 0)).2.2 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[f]? <;> rfl

/-- **The node of the root crossing of the visit is a node of the program**: its near item is read by the disk. -/
theorem Record.mgRoot_node_lt {r : Record} {i : ℕ} {vis : Bool} (hS : StageInv K letters r)
    (hsh : MergeContentShape r i vis) {ρ : ℕ × ℕ × Bool} (hρ : r.mgRoot i vis = some ρ) :
    ρ.2.1 < r.program.length := by
  have hroot : (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ rootItems (r.mgRoot i vis) := by rw [hρ]; simp [rootItems]
  have hmem : (⟨ρ.1, some false, ρ.2.1⟩ : RItem) ∈ Record.faceReading (r.mgFD i) := by
    have hSlen : (r.mgS i vis).length ≤ 1 := by unfold Record.mgS; split <;> simp
    rcases h : r.mgS i vis with _ | ⟨it, _ | ⟨b, t⟩⟩
    · rw [hsh.bare h]; exact hroot
    · obtain ⟨κ, p, -, -, post, hrd, hperm⟩ := hsh.far it h
      have hm := hperm.mem_iff.mpr hroot
      rw [hrd]
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      tauto
    · rw [h] at hSlen; simp at hSlen
  have hmemD : r.faces[r.faceIdx i]'hsh.fD_lt ∈ r.faces := List.getElem_mem _
  have hFD : r.faces[r.faceIdx i]'hsh.fD_lt = r.mgFD i := by
    simp only [Record.mgFD]; rw [List.getD_eq_getElem _ _ hsh.fD_lt]
  exact allItems_node_lt_mg hS _ (mem_allItems_of_reading_mg hmemD (by rw [hFD]; exact hmem))

/-- **The expansion of the content of the merged face after the merge with the dead root closed** (see the head of
the file): the merged face `mgFaceIdx` holds the content of the five steps, closed by `o₆` exactly at a dead root. -/
theorem Record.nodeTagged_mergeCloseRoot (ops : KitFormOps K Kt letters bank Gen) {r : Record} {i : ℕ} {vis : Bool}
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program) (hCat : Cat.FlatRename) (hK : K.DetachedLocal)
    (hS : StageInv K letters r) (hF : r.FormsSound K Kt) (hcov : r.Covered Cat K) (hsh : MergeContentShape r i vis)
    (hT : (r.mergeCloseRoot ops i vis).WellTyped K) :
    r.Extends (r.mergeCloseRoot ops i vis) ∧
    ∃ (o₁ o₂ o₅ : Option (List (ℕ × Bool) × List (ℕ × Bool)))
      (o₃ o₆ : Option (List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool))) (tB tD t₁ t₂ t₄ t₅ t₆ : List Item),
      (r.mergeCloseRoot ops i vis).exprLegs K (r.contentOf (r.faceIdx (r.graph.mgKz i))) = some ([], tB) ∧
      (r.mergeCloseRoot ops i vis).exprLegs K (r.contentOf (r.faceIdx i)) = some ([], tD) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgU i ++ r.mgS i vis).map r.itemPair)).length tB o₁ t₁ ∧
      (o₁ = none ↔ r.mgU i ++ r.mgS i vis = []) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgDiskPre i vis).map r.itemPair)).length tD o₂ t₂ ∧
      (o₂ = none ↔ r.mgDiskPre i vis = []) ∧
      CloseItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgV i vis ++ r.mgU i).map r.itemPair)).length (t₁ ++ t₂) o₃ t₄ ∧
      (o₃ = none ↔ r.mgS i vis = []) ∧
      RotItems Cat (r.mergeCloseRoot ops i vis).program
        (itemsString r.program ((r.mgV i vis).map r.itemPair)).length t₄ o₅ t₅ ∧
      (o₅ = none ↔ r.mgV i vis = []) ∧
      Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
          ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i))) =
        Cat.rotO (r.mergeCloseRoot ops i vis).program o₅ (Cat.closeO (r.mergeCloseRoot ops i vis).program o₃
          (.tensor (Cat.rotO (r.mergeCloseRoot ops i vis).program o₁
              (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis) (r.contentOf (r.faceIdx (r.graph.mgKz i)))))
            (Cat.rotO (r.mergeCloseRoot ops i vis).program o₂
              (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis) (r.contentOf (r.faceIdx i)))))) ∧
      CloseItems Cat (r.mergeCloseRoot ops i vis).program (itemsString r.program ((r.mgU i).map r.itemPair)).length
        t₅ o₆ t₆ ∧
      (o₆ = none ↔ ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0) ∧
      (r.mergeCloseRoot ops i vis).exprLegs K (Record.faceContent (r.mergeCloseRoot ops i vis) (r.mgFaceIdx i)) =
        some ([], t₆) ∧
      Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
          (Record.faceContent (r.mergeCloseRoot ops i vis) (r.mgFaceIdx i)) =
        Cat.closeO (r.mergeCloseRoot ops i vis).program o₆
          (Record.nodeTagged Cat K (r.mergeCloseRoot ops i vis)
            ((r.mgContent i vis ops).contentOf (r.faceIdx (r.graph.mgKz i)))) := by
  set fB := r.faceIdx (r.graph.mgKz i) with hfB
  set c' := (r.mgContent i vis ops).contentOf fB with hc'
  have hcM : Record.faceContent (r.mergeOp i vis ops) (r.mgFaceIdx i) = c' := by
    rw [faceContent_mergeOp ops r i vis, Record.skipIdx_mgFaceIdx r i hsh.fB_ne]; rfl
  have hextM : (r.mgContent i vis ops).Extends (r.mergeOp i vis ops) :=
    ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨[], by rw [List.append_nil]; rfl⟩⟩
  by_cases hdead : ∃ ρ, r.mgRoot i vis = some ρ ∧ ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves = 0
  · obtain ⟨ρ, hρ, hd⟩ := hdead
    rw [Record.mergeCloseRoot_dead r ops i vis hρ hd] at hT ⊢
    set M := r.mergeOp i vis ops with hM
    have hfM : (if r.faceIdx i < fB then fB - 1 else fB) = r.mgFaceIdx i := rfl
    rw [hfM] at hT ⊢
    set pos' := (itemsString r.program ((r.mgU i).map r.itemPair)).length with hpos'
    set v := rankBelow (ubKeep r.graph i) (r.graph.mgKz i) with hv
    set ρ' : ℕ × ℕ × Bool := (ρ.1, ρ.2.1, r.itemInv ⟨ρ.1, some true, ρ.2.1⟩) with hρ'
    set R := M.rootCloseOp (r.mgFaceIdx i) pos' v ρ' with hR
    set r₁ := M.mgClose (r.mgFaceIdx i) pos' ρ'.2.1 (!ρ'.2.2) with hr₁
    have hRp : R.program = r₁.program := rfl
    have hRe : R.exprs = r₁.exprs := rfl
    have hRf : ∀ f, Record.faceContent R f = r₁.contentOf f := fun f => faces_map_content _ _ f
    have hcont : M.contentOf (r.mgFaceIdx i) = c' := hcM
    have hfacesM : r.mgFaceIdx i < M.faces.length := by
      have h1 : M.faces.length + 1 = r.faces.length := faces_length_mergeOp ops r i vis hsh.fD_lt
      have h2 := hsh.fB_lt; have h3 := hsh.fD_lt; have h4 := hsh.fB_ne
      unfold Record.mgFaceIdx; split <;> omega
    have hext1R : r₁.Extends R := ⟨⟨[], by rw [List.append_nil]; rfl⟩, ⟨[], by rw [List.append_nil]; rfl⟩⟩
    have hextR : (r.mgContent i vis ops).Extends R :=
      hextM.trans_mg ((Record.mgClose_extends M _ _ _ _).trans_mg hext1R)
    obtain ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, hform, hlt,
      hP, hextC⟩ := Record.nodeTagged_mgContent_form Cat K ops hl hold hCat hK hS hF hcov hsh hextR hT
    obtain ⟨g, hg, -⟩ := Record.formOfNode_of_hasForm (s := M) (c := M.contentOf (r.mgFaceIdx i))
      (by rw [hcont]; exact hform)
    obtain ⟨c₆, h6⟩ := Record.mgClose_out M hfacesM hg (by rw [hcont]; exact hlt) pos' ρ'.2.1 (!ρ'.2.2)
    rw [hcont] at h6
    obtain ⟨p₀, hp₀, he₀⟩ := h6.node
    have hρlt : ρ'.2.1 < M.program.length := by
      obtain ⟨more, hm⟩ := hextC.program
      have := Record.mgRoot_node_lt K hS hsh hρ
      show ρ.2.1 < (r.mgContent i vis ops).program.length
      rw [hm, List.length_append]; omega
    obtain ⟨c₁, c₂, d₁, d₂, hs₁, hs₂, hw, hL6, hP6⟩ :=
      plusAt_close Cat K hT (j := c₆) (by rw [hRe]; exact he₀) h6.ltC hP h₁₁
    have hfc : Record.faceContent R (r.mgFaceIdx i) = c₆ := by rw [hRf]; exact h6.content
    refine ⟨((hextC.trans_mg hextR)), o₁, o₂, o₅, o₃,
      some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂), tB, tD, t₁, t₂, t₄, t₅,
      c₁ ++ d₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₂,
      ⟨p₀, c₁, c₂, d₁, d₂, by rw [hRp]; exact hp₀ hρlt, hs₁, hs₂, hw, rfl, rfl, rfl, rfl⟩, ?_, by rw [hfc]; exact hL6, ?_⟩
    · simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨ρ, hρ, by simp [hd]⟩
    · rw [hfc, nodeTagged_of_plusAt Cat K hP6, nodeTagged_of_plusAt Cat K hP]; rfl
  · have hlive : ∀ ρ, r.mgRoot i vis = some ρ → ((r.mgTreeX i).dropAt true (r.mgKzN i)).leaves ≠ 0 :=
      fun ρ hρ hd => hdead ⟨ρ, hρ, hd⟩
    rw [Record.mergeCloseRoot_live r ops i vis hlive] at hT ⊢
    obtain ⟨o₁, o₂, o₅, o₃, tB, tD, t₁, t₂, t₄, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, -, -,
      -, hextC⟩ := Record.nodeTagged_mgContent_form Cat K ops hl hold hCat hK hS hF hcov hsh hextM hT
    refine ⟨hextC.trans_mg hextM, o₁, o₂, o₅, o₃, none, tB, tD, t₁, t₂, t₄, t₅, t₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈,
      h₉, h₁₀, h₁₂, rfl, by simp only [true_iff]; exact hlive, by rw [hcM]; exact h₁₁, by rw [hcM]; rfl⟩
