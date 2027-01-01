module

public import SymPlGH.Even.Direct.RecordAnchoredClass

/-!
# The record lies in the family, from the anchored inputs

Lemma 14.35 (the reading is a native test with
the variables `x_τ` and the slot variables of the occurrences), with
Lemma 14.23. The record of a drawing lies in a set `S` of functions
of the labels when:

* (planar operations, `AnchoredGadgets`) the table provides the placed gadgets of the planar
  operations on anchored states;
* (node states) every node state with its readings inserted is anchored on its ports;
* (frame) every anchored constant on the empty word lies in `S`;

and the two ports of every ribbon carry opposite orientations. These are collected in
`AnchoredRecordInputs`; `Macro.record_mem_anchored` is the conclusion.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.Source.Rows SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') {d : ℕ} {LabelSort Key : Type} {dimension : Key → ℕ}
  (C : MarkedCentralRecordCharts (d := d) (LabelSort := LabelSort) R dimension) (sortOf : Fin d → LabelSort)
  (fine : ℕ → List Bool) (embed : ℕ → ℕ → List (Fin q ⊕ Fin q) → K') (current : ℕ → List R.PortCurrent)

/-- The two ends of every ribbon of a well-formed drawing whose ends carry opposite
orientations are paired as ribbon ends of the drawing. -/
theorem Macro.networkLabels_ribbon (m : Macro) (well : m.WellFormed)
    (opposite : ∀ a, (m.dartPort (m.toMap.pairing a)).2 = !(m.dartPort a).2) :
    NetworkLabels Prod.fst (RibbonPaired (m.2.1.map Prod.fst)) m.toMap m.dartPort where
  paired a := by
    refine ⟨(m.network_labels well).paired a,opposite a,?_⟩
    rw [m.dartPort_fst]
    have ha : a.val < m.portNames.length := a.isLt
    rw [List.getD_eq_getElem _ _ ha]
    obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp (List.getElem_mem ha)
    obtain ⟨port,hport,eq⟩ := List.mem_map.mp he
    exact eq ▸ well.ports v hv port hport
  sameEdge a := (m.network_labels well).sameEdge a
  unique a b same := (m.network_labels well).unique a b same

variable {N : ℕ}

/-- **The inputs of the record membership** (Lemma 14.34) for the record of the drawing `m`
with the readings `Θ` inserted at `I`, into the set `S` of functions of the labels. -/
structure AnchoredRecordInputs (A : Alphabet K') (m : Macro) (I : Insertions N m.2.2.length)
    (Θ : Fin N → Fin d → ℕ → ℕ → K') (S : Set ((Fin N → Fin d) → K')) : Prop where
  /-- The two ports of every ribbon carry opposite orientations. -/
  opposite : ∀ a, (m.dartPort (m.toMap.pairing a)).2 = !(m.dartPort a).2
  /-- The placed gadgets of the planar operations (Lemmas 14.24 and 14.34). -/
  gadgets : AnchoredGadgets (N := N) ι C sortOf fine embed current A.dim (macroWord m) (m.2.1.map Prod.fst)
  /-- Every node state with its readings inserted is anchored on its ports (Lemmas 14.35 and 14.32:
  old coupons and the readers are actual). -/
  nodes : ∀ n : Fin m.2.2.length, AnchoredClass ι C sortOf fine embed current A.dim (macroWord m) m.2.2[n].2
    fun c z => applyInsertions (I.atNode (fun k => Θ k (z k)) n) (nodeState A m.1 (macroWord m) m.2.2[n])
      (m.2.2[n].2.flatMap (portColour c))
  /-- Every anchored constant on the empty word lies in `S` (the anchored test of the frame,
  Lemma 14.35). -/
  frame : ∀ f, AnchoredClass ι C sortOf fine embed current A.dim (macroWord m) [] (fun _ => f) → f ∈ S

variable {ι C sortOf fine embed current}

end SymPlGH.Record.Direct
