module

public import SymPlGH.Paper.Section14RecordNodesStagesWLPEmit
public import SymPlGH.Paper.Section14RecordNodesCertWLP

/-!
# The move for one term at an unshaded doubled leaf writes every node for consecutive items, through the record with
the emitted vector (Lemma 14.39 (b))

The record with the emitted vector keeps the runs of the diagram and is reached from the cleared record by a row of
steps of the wiring record (`Record.wlpTrackEmit_stage`). So the move for one term writes every node for consecutive
items from the cleared record to the record after it (`wlpStep_nodesConsecutive_stage`), and so does the residual
configuration, through the subdivision, the move at the subdivided record, the normal form of the trees and the
contraction (`wlpResidual_nodesConsecutive_stage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The move for one term at an unshaded doubled leaf writes every node for consecutive items** (Lemma 14.39 (b)),
from the cleared record `r` to the record `r'` after the move, through the record with the emitted vector. -/
theorem wlpStep_nodesConsecutive_stage
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hFR : Cat.FlatReach) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r r' : Record} {d : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) r d r')
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) (hcov' : Record.Covered Cat K r') :
    Record.NodesConsecutive Cat K r r' := by
  obtain ⟨hrun, hrow, -⟩ := Record.wlpTrackEmit_stage ops cT dT hrot hdim PL MC hbl hFl hFR hCat hNew hK htr hinj
    hWL hOW hSp hnil happ H hP hFC hcov'
  exact wlpStep_nodesConsecutive Cat H hrun hrow

/-- **The residual configuration writes every node for consecutive items** (Lemma 14.39 (b)): the subdivision writes
none; the move for one term at the subdivided record writes every node for consecutive items through its record with
the emitted vector; the normal form of the trees and the contraction write every node for consecutive items. -/
theorem wlpResidual_nodesConsecutive_stage
    (ops : KitFormOps K Kt letters (kbankW K) (fun v => K.gen v.src v.tgt v.f)) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (MC : MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f))
    (hbl : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hFl : Cat.FlatCat) (hFR : Cat.FlatReach) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (htr : Cat.TransColour) (hinj : Cat.LettersApart) (hWL : ∀ ws, Cat.WordsListed ws)
    (hOW : ∀ ws, Cat.OldWords ws) (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    {r₁ r' r₂ r₃ : Record} {i : ℕ} (H : WLPStepCtx K Kt letters ops (leafEmission ops cT dT) (r₁.wlpSub i) i r')
    (hP : PlusInv Cat K (r₁.wlpSub i)) (hFC : FaceCover Cat K (r₁.wlpSub i)) (hcov' : Record.Covered Cat K r')
    (hS : PlusRunInvW Cat K (r₁.wlpSub i) ∧ Record.RunRow Cat K r₁ (r₁.wlpSub i))
    (hR : PlusRunInvW Cat K r' ∧ Record.RunRow Cat K r₁ r')
    (hR₂ : PlusRunInvW Cat K r₂ ∧ Record.RunRow Cat K r₁ r₂)
    (hnorm : Record.NodesConsecutive Cat K r' r₂) (hm2 : Record.NodesConsecutive Cat K r₂ r₃) :
    Record.NodesConsecutive Cat K r₁ r₃ :=
  ((((wlpSub_nodesConsecutive Cat K r₁ i).trans
    (wlpStep_nodesConsecutive_stage ops cT dT hrot hdim PL MC hbl hFl hFR hCat hNew hK htr hinj hWL hOW hSp hnil
      happ H hP hFC hcov') hS.1 hS.2).trans hnorm hR.1 hR.2).trans hm2 hR₂.1 hR₂.2)

end SymPlGH.Paper.Section14Record
