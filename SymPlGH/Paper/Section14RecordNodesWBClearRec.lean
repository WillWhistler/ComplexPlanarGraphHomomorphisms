module

public import SymPlGH.Paper.Section14RecordNodesWBFlip
public import SymPlGH.Paper.Section14RecordNodesStagesWBClear
public import SymPlGH.Paper.Section14RecordNodesStagesWBPassFacts

/-!
# The clearing of the unshaded bigon writes every node for consecutive items (Lemma 14.39 (b))

The clearing at `i` (`Record.wbClearRec`) clears the vertices of `i` and of `F i`, passes the two deleted corners and
reads the crossing on the stem by the passage. Each step writes every node for consecutive items
(`Record.clearVertex_nodesConsecutive`, `Record.wbPassFirst_nodesConsecutive`, `Record.wbPassLast_nodesConsecutive`,
`Record.flipStem_nodesConsecutive`), and each record inside the clearing is reached by a row of steps
(`wbClearStages_run`); so the clearing does (`Record.wbClearRec_nodesConsecutive`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The clearing of the unshaded bigon at `i` writes every node for consecutive items**, when the records inside it
keep the invariants and the occurrences and its two passes have the items they regroup in a round. -/
theorem Record.wbClearRec_nodesConsecutive
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (i : ℕ) (hFC : Cat.FlatCat) (hS : StageInv K letters r) (hP : PlusInv Cat K r)
    (H : WBClearStagesHold Cat K letters ops r i)
    (hP₁ : (r.wbClearC₂ i).passFz (r.graph.Linv (r.graph.R i)) ≠ [] →
      ((r.wbClearC₂ i).faceGet ((r.wbClearC₂ i).diskIdx i)).1.head? =
        some ((r.wbClearC₂ i).passA (r.graph.Linv (r.graph.R i))) →
      WBPassFacts (r.wbClearC₂ i) (r.graph.Linv (r.graph.R i)))
    (hW₁ : (r.wbClearC₂ i).passFz (r.graph.Linv (r.graph.R i)) ≠ [] →
      ((r.wbClearC₂ i).faceGet ((r.wbClearC₂ i).diskIdx i)).1.head? ≠
        some ((r.wbClearC₂ i).passA (r.graph.Linv (r.graph.R i))) →
      WBWrapFacts Cat (K := K) (r.wbClearC₂ i) (r.graph.Linv (r.graph.R i)) ((r.wbClearC₂ i).diskIdx i))
    (hP₂ : (r.wbClearC₃ ops i).passFz (r.graph.Linv (r.graph.Linv i)) ≠ [] →
      ((r.wbClearC₃ ops i).faceGet ((r.wbClearC₃ ops i).diskIdx i)).1.head? =
        some ((r.wbClearC₃ ops i).passA (r.graph.Linv (r.graph.Linv i))) →
      WBPassFacts (r.wbClearC₃ ops i) (r.graph.Linv (r.graph.Linv i)))
    (hW₂ : (r.wbClearC₃ ops i).passFz (r.graph.Linv (r.graph.Linv i)) ≠ [] →
      ((r.wbClearC₃ ops i).faceGet ((r.wbClearC₃ ops i).diskIdx i)).1.head? ≠
        some ((r.wbClearC₃ ops i).passA (r.graph.Linv (r.graph.Linv i))) →
      WBWrapFacts Cat (K := K) (r.wbClearC₃ ops i) (r.graph.Linv (r.graph.Linv i)) ((r.wbClearC₃ ops i).diskIdx i))
    (hfi : (r.wbClearC₃ ops i).diskIdx i < (r.wbClearC₃ ops i).faces.length)
    (hlen : ((r.wbClearC₃ ops i).faceGet ((r.wbClearC₃ ops i).diskIdx i)).2.1.length =
      ((r.wbClearC₃ ops i).faceGet ((r.wbClearC₃ ops i).diskIdx i)).1.length) :
    Record.NodesConsecutive Cat K r (r.wbClearRec ops i) := by
  have hrun := wbClearStages_run hFC hS hP H
  have s₁ := hrun (r.wbClearC₁ i) (by simp [Record.wbClearStages])
  have s₂ := hrun (r.wbClearC₂ i) (by simp [Record.wbClearStages])
  have s₃ := hrun (r.wbClearC₃ ops i) (by simp [Record.wbClearStages])
  have s₄ := hrun (r.wbClearC₄ ops i) (by simp [Record.wbClearStages])
  have N₁ : Record.NodesConsecutive Cat K r (r.wbClearC₁ i) := r.clearVertex_nodesConsecutive Cat K i
  have N₂ : Record.NodesConsecutive Cat K (r.wbClearC₁ i) (r.wbClearC₂ i) :=
    (r.clearVertex i).clearVertex_nodesConsecutive Cat K (r.graph.F i)
  have N₃ : Record.NodesConsecutive Cat K (r.wbClearC₂ i) (r.wbClearC₃ ops i) :=
    (r.wbClearC₂ i).wbPassFirst_nodesConsecutive Cat ops _ i hP₁ hW₁
  have N₄ : Record.NodesConsecutive Cat K (r.wbClearC₃ ops i) (r.wbClearC₄ ops i) :=
    (r.wbClearC₃ ops i).wbPassLast_nodesConsecutive Cat ops _ i hP₂ hW₂ hfi hlen
  have N₅ : Record.NodesConsecutive Cat K (r.wbClearC₄ ops i) (r.wbClearRec ops i) := by
    rw [Record.wbClearRec_eq_flip]
    exact (r.wbClearC₄ ops i).flipStem_nodesConsecutive Cat K (r.graph.F i) s₄.1.keysNodup
  exact (((N₁.trans N₂ s₁.2.1 s₁.2.2.1).trans N₃ s₂.2.1 s₂.2.2.1).trans N₄ s₃.2.1 s₃.2.2.1).trans N₅ s₄.2.1
    s₄.2.2.1

section Spec

variable {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The clearing of the unshaded bigon writes every node for consecutive items** (`WBClearNodes`), under the
hypotheses of `WBClearOcc`. -/
theorem wbClearNodes_rec
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hFC : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    WBClearNodes Cat Kt K letters decs PM ops (Record.wbClearRec ops) := by
  intro Dt _ _ st r nm e ds c d laws hpos hrot PL M hforms hD hu hcl hS hN hF hp spot hoi h hts hRS hP
  have H := wbClearStages_of (decs := decs) (PM := PM) ops hFC htr hCat hNew hWL hOW hrc hSp hnil happ hK hbank st r nm e
    ds c d laws hpos hrot PL M hforms hD hu hcl hS hN hF hp spot hoi h hts hRS hP
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := wbClear_passFacts (decs := decs) (PM := PM) ops hFC htr hCat hNew hWL hOW hrc hSp
    hnil happ hK hbank st r nm e ds c d laws hpos hrot PL M hforms hD hu hcl hS hN hF hp spot hoi h hts hRS hP
  exact r.wbClearRec_nodesConsecutive ops (e d).val hFC hS hP.1 H f₁ f₂ f₃ f₄ f₅ f₆

end Spec

end SymPlGH.Paper.Section14Record
