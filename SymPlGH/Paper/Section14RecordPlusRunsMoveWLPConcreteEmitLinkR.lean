module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitLinkL
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWLPConcreteEmitSomeR

/-!
# The nodes of the emission on the right side of the hub with another wire (Lemma 14.11, proof of Lemma 14.23)

On the right side of the hub, with the exposed wire `m` on the right of the aligned form and the other wire `a` on
its left, the emission step puts the nodes of the emitted vector after the aligned record (`emitR_nodes`), the
readout of (B2) is the dual of the letter of `m` (`Record.leafReadout_someR`), and the emitted vector is the last of
these nodes (`Record.wlpEmitNode_someR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

section Link

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

/-- **The nodes of the emitted vector on the right side of the hub** in an extension of the emission. -/
theorem emitR_nodes {s : Record} {f : BVForm} {m a : ℕ} {F : Record}
    (hm : f.sideWire true = some m) (ha : f.sideWire false = some a)
    (hEF : WlpExt (emitStep ops cT true s f).1 F) :
    F.exprs[s.exprs.length]? = some (.fixedMap (ops.holdTag false a) [s.program.length + 2] [s.program.length + 2]) ∧
    F.exprs[s.exprs.length + 1]? = some (.cup (s.program.length + 1)) ∧
    F.exprs[s.exprs.length + 2]? = some (.mtensor (s.exprs.length + 1) s.exprs.length) ∧
    F.exprs[s.exprs.length + 3]? = some (.ident (s.program.length + 1)) ∧
    F.exprs[s.exprs.length + 4]? = some (.mtensor (s.exprs.length + 3) f.map) ∧
    F.exprs[s.exprs.length + 5]? = some (.mcomp (s.exprs.length + 2) (s.exprs.length + 4)) ∧
    F.exprs[s.exprs.length + 6]? = some (.scalar (cT m) (s.exprs.length + 5)) ∧
    F.exprs[s.exprs.length + 7]? = some (.fixed (ops.baseTag a) [] [s.program.length + 2]) ∧
    F.exprs[s.exprs.length + 8]? = some (.apply (s.exprs.length + 6) (s.exprs.length + 7)) ∧
    F.program.word s.program.length = [K.wire m] ∧
    F.program.word (s.program.length + 1) = WordNode.dualWord [K.wire m] ∧
    s.program.length + 1 < F.program.length ∧ s.program.length < F.program.length := by
  obtain ⟨⟨mp, hmp⟩, ⟨me, hme⟩⟩ := hEF
  have hst : emitStep ops cT true s f = ((({ s with program := s.program ++ emitWords K s.program.length m (some a) } :
      Record)).pushExprs (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm true s.exprs.length (some a)) := by
    unfold emitStep; rw [hm, show f.sideWire (!true) = some a from ha]
  rw [hst] at hmp hme
  simp only [Record.pushExprs_exprs'] at hme
  obtain ⟨-, -, -, hpp⟩ := Record.pushExprs_fields ({ s with program := s.program ++ emitWords K s.program.length m (some a) } : Record)
    (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1) (s.program.length + 2) (some a))
  rw [hpp] at hmp
  have get : ∀ i (hi : i < 9), F.exprs[s.exprs.length + i]? =
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a))[i]? := by
    intro i hi
    rw [hme, List.append_assoc, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simp [emitNodes]; omega)]
  have hw0 := emitWords_word₀ K s.program m (some a)
  have hw1 := emitWords_word₁ K s.program m (some a)
  have hlen := emitWords_length K s.program.length m (some a)
  have hF0 : F.program.word s.program.length = [K.wire m] := by
    rw [hmp, WordProgram.word_append _ _ (by simp; omega), hw0]
  have hF1 : F.program.word (s.program.length + 1) = WordNode.dualWord [K.wire m] := by
    rw [hmp, WordProgram.word_append _ _ (by simp; omega), hw1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF0, hF1, by rw [hmp]; simp; omega, by rw [hmp]; simp; omega⟩
  · have := get 0 (by omega); rw [Nat.add_zero] at this; rw [this]; rfl
  · rw [get 1 (by omega)]; rfl
  · rw [get 2 (by omega)]; rfl
  · rw [get 3 (by omega)]; rfl
  · rw [get 4 (by omega)]; rfl
  · rw [get 5 (by omega)]; rfl
  · rw [get 6 (by omega)]; rfl
  · rw [get 7 (by omega)]; rfl
  · rw [get 8 (by omega)]; rfl

end Link

section LinkR

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ)

theorem Record.leafReadout_someR {r : Record} {d m : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) :
    r.leafReadout (leafEmission ops cT dT) d =
      some (r.freshKey, dT true m, (r.leafAligned ops d).1.program.length + 1) := by
  unfold Record.leafReadout leafEmission; simp only; rw [hside, hm]; rfl

theorem Record.wlpEmitNode_someR {r : Record} {d m a : ℕ} (hside : r.hubSide d = true)
    (hm : (r.leafAligned ops d).2.sideWire true = some m) (ha : (r.leafAligned ops d).2.sideWire false = some a) :
    r.wlpEmitNode ops cT d = (r.leafAligned ops d).1.exprs.length + 8 := by
  unfold Record.wlpEmitNode emitStep; rw [hside, hm, show (r.leafAligned ops d).2.sideWire (!true) = some a from ha]
  rfl

end LinkR

end SymPlGH.Paper.Section14Record
