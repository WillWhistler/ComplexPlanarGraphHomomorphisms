module

public import SymPlGH.Paper.Section14PlusRotRunShapes
public import SymPlGH.Paper.Section14DiscLinkedRot
public import SymPlGH.Paper.Section14PlusDiscTextGeometrySound
public import SymPlGH.Paper.Section14RecordFormCodesTargets

/-! The port hypotheses of a rotation from its record data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Paper.Section14Composite

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}
  {i tR tL j k : ℕ} {lJ cJ : List Item × List Item}

/-- The child j is used as the body of the rotation. Linearity and the shape
of the expression list exclude a transport at that address. -/
theorem Record.rotMap_cut_all (hT : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ) :
    cJ.1.all (itemIsNode r.program) = true := by
  have hj : j ∈ r.exprs.flatMap ENode.bodyRefs :=
    List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? he, by simp [ENode.bodyRefs]⟩
  have hnodes := exprLegs_tgt_nodeItems hlin hs j
    (fun _ hj' => not_transport_of_bodyRefs hlin hs hj hj') lJ.1 lJ.2 hJ
  obtain ⟨_, tgt, ht, _, _, hin⟩ := hT j (Record.exprLegs_lt hJ)
  rw [hJ] at ht
  have et : lJ.2 = tgt := (Prod.mk.inj (Option.some.inj ht)).2
  have hcut := (splitItems_spec r.program k lJ.2 cJ hcJ).1
  rw [List.all_eq_true]
  intro a ha
  have hm : a ∈ lJ.2 := hcut.symm ▸ List.mem_append_left cJ.2 ha
  obtain ⟨p,b,rfl⟩ := hnodes a hm
  simpa [itemIsNode, Item.InProgram] using hin _ (List.mem_append_right _ (et ▸ hm))

/-- A side is taken at a nonempty program word. Its length is the cut length,
so the first part of the target contains at least one program node. -/
theorem Record.rotMap_ports_of_typed (Cat : PlusCatalogue P)
    (hT : r.WellTyped K) (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    (hrs : r.RotSides) (hw : ∀ p < r.program.length, r.program.word p ≠ [])
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ) :
    dualPorts (Cat.ports r.program cJ.1) ≠ [] ∧
    (∀ q ∈ rotPorts Cat r.program cJ.1, q.1 < Cat.n1 r.program) ∧
    cJ.1.all (itemIsNode r.program) = true := by
  have hn := Record.rotMap_cut_all hT hlin hs he hJ hcJ
  refine ⟨?_, rotPorts_lt Cat r hn, hn⟩
  intro hnil
  have hlen := congrArg List.length hnil
  rw [dualPorts, List.length_map, List.length_reverse, ports_length_of_nodes Cat r.program _ hn] at hlen
  have hcut := (splitItems_spec r.program k lJ.2 cJ hcJ).2
  rw [List.length_eq_zero_iff.mp hlen] at hcut
  exact rotSide_pos (hrs i tR tL j k he).1 hw hcut.symm

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}
  {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}

theorem Record.rotMap_ports (hV : ValueHyps Cat dimE K wk m leg r)
    (hlin : r.ExprsLinear) (hs : ExprsTgtShape r.exprs)
    (hw : ∀ p < r.program.length, r.program.word p ≠ [])
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ) :
    dualPorts (Cat.ports r.program cJ.1) ≠ [] ∧
    (∀ q ∈ rotPorts Cat r.program cJ.1, q.1 < Cat.n1 r.program) ∧
    cJ.1.all (itemIsNode r.program) = true :=
  Record.rotMap_ports_of_typed Cat hV.typed hlin hs hV.rots hw he hJ hcJ

theorem Record.rotMap_ports_of_run (hV : ValueHyps Cat dimE K wk m leg r)
    (hinv : RunInv K r) (hs : ExprsTgtShape r.exprs)
    (he : r.exprs[i]? = some (.rotMap tR tL j k)) (hJ : r.exprLegs K j = some lJ)
    (hcJ : splitItems r.program k lJ.2 = some cJ) :
    dualPorts (Cat.ports r.program cJ.1) ≠ [] ∧
    (∀ q ∈ rotPorts Cat r.program cJ.1, q.1 < Cat.n1 r.program) ∧
    cJ.1.all (itemIsNode r.program) = true :=
  Record.rotMap_ports hV hinv.exprLinear hs hinv.wordsNonempty he hJ hcJ


end SymPlGH.Paper.Section14Record
