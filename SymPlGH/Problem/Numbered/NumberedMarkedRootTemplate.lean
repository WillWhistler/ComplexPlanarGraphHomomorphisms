module

public import SymPlGH.Problem.Numbered.NumberedMarkedRootClosure
public import SymPlGH.Problem.BlackFace.BlackFaceNativeTemplateBands

/-!
# Serialize the exposed sockets after closing a numbered site root

The mark word runs through the native fielded writer. The
output sockets keep the body numbers, and the shared-address
word is in the physical order of the same body.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeRailPiece
open scoped Classical

variable {l r : ℕ} (P : Presentation l r)

abbrev Socket_numberedMarkedRootTemplate := templateSocketBits
abbrev Sockets_numberedMarkedRootTemplate := listBitEncoding Socket_numberedMarkedRootTemplate
abbrev NumberedMarkedRootTemplate.Controls := prodBitEncoding Sockets_numberedMarkedRootTemplate Sockets_numberedMarkedRootTemplate
open NumberedMarkedRootTemplate

/-- The input of the marked root template: the mark append request and the rows of exposed template
    sockets. -/
abbrev NumberedMarkedRootTemplateInput :=
  MarkAppendRequest P × (List TemplateSocket × List TemplateSocket)

/-- The bit encoding of `NumberedMarkedRootTemplateInput P`. -/
abbrev numberedMarkedRootTemplateInputBits : BitEncoding (NumberedMarkedRootTemplateInput P) :=
  prodBitEncoding (markAppendRequestBits P) Controls

/-- Append the runtime mark word at the root, then serialize
only the retained physical sockets. -/
def numberedMarkedRootTemplateProgram :
    Program (NumberedMarkedRootTemplateInput P) (TemplateOccurrence P)
      (numberedMarkedRootTemplateInputBits P) (templateOccurrenceBits P) :=
  let I := markAppendRequestBits P
  let output := (fieldedAppendMarkWordProgram P).comp (projectFirst I Controls)
  let controls := projectSecond I Controls
  let localPorts := (projectFirst Sockets_numberedMarkedRootTemplate Sockets_numberedMarkedRootTemplate).comp controls
  let shared := (projectSecond Sockets_numberedMarkedRootTemplate Sockets_numberedMarkedRootTemplate).comp controls
  let order := unaryRange.comp ((framedListLengthUnary Socket_numberedMarkedRootTemplate).comp shared)
  output.fanout (localPorts.fanout (order.fanout shared))

/-- Running `numberedMarkedRootTemplateProgram` on `input` returns
    `(input.1.output,(input.2.1,(List.range input.2.2.length,input.2.2)))`. -/
theorem numberedMarkedRootTemplateProgram_run (input : NumberedMarkedRootTemplateInput P) :
    (numberedMarkedRootTemplateProgram P).run input =
      (input.1.output,(input.2.1,(List.range input.2.2.length,input.2.2))) := by
  rcases input with ⟨input,ports,shared⟩
  simp only [numberedMarkedRootTemplateProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,fieldedAppendMarkWordProgram_run,unaryRange_run,framedListLengthUnary_run]

namespace MarkedRectangularOperator

variable {P} {R : ResiduePalette P} {a : ℕ} {side : Bool}
    {outside : Fin a → Bool} {incoming : R.PortCurrent} {outgoing : Fin a → R.PortCurrent}
    (body : MarkedRectangularOperator R (fun _ : Fin 1 => side) outside (fun _ => incoming) outgoing)
    (extra : NumberedShoreWord P side)

abbrev zeroAdd := finCongr (Nat.zero_add a)
abbrev NumberedMarkedRootTemplate.rootAddress :=
  (localSocketNumber (body.gadget.ports (Fin.castAdd a (0 : Fin 1).rev))).2
open NumberedMarkedRootTemplate

/-- The marked root template input of a closed site root, listing its exposed sockets in the given
    order. -/
def markedRootTemplateInput {S : Type}
    (order : Fin (0+a) ≃ S) (wire : S → TemplateSocket) :
    NumberedMarkedRootTemplateInput P :=
  (⟨(body.gadget.input,((side,rootAddress body),extra.val)),extra.property⟩,
    (List.ofFn fun i => localSocketNumber (body.gadget.ports (Fin.natAdd 1 ((zeroAdd (a := a)) i))),
      List.ofFn (wire ∘ order)))

variable (balanced : shoreComponent R side incoming =
  -(EffectiveProduct.markGrade R side (extra.labels side) : ZMod (R.shoreOrder side)))

abbrev NumberedMarkedRootTemplate.closed := closeNumberedMarkedRoot body (extra.labels side) balanced

/-- Compare with the same closed native circuit on its actual
named sockets. The logical order is its physical cut order. -/
theorem numberedMarkedRootTemplateProgram_exact {S : Type}
    (order : Fin (0+a) ≃ S) (wire : S → TemplateSocket)
    (typed : operatorContour (Fin.elim0 : Fin 0 → Bool) outside = (Prod.fst ∘ wire) ∘ order) :
    (numberedMarkedRootTemplateProgram P).run (markedRootTemplateInput body extra order wire) =
      (NativeOrderedRailPiece.nameSockets (closed body extra balanced).gadget order typed).templateOccurrence order wire := by
  rw [numberedMarkedRootTemplateProgram_run]
  unfold NativeOrderedRailPiece.templateOccurrence
  rw [NativeOrderedRailPiece.nameSockets_templateInput,Equiv.self_trans_symm]
  apply Prod.ext
  · change body.gadget.input.appendMarkWordAt side (rootAddress body) (extra.labels side) =
      (NativeOrderedRailPiece.nameSockets (closed body extra balanced).gadget order typed).gadget.input
    rw [NativeOrderedRailPiece.nameSockets_input]
    exact (closeNumberedMarkedRoot_input body (extra.labels side) balanced).symm
  · change (List.ofFn fun i => localSocketNumber (body.gadget.ports (Fin.natAdd 1 (zeroAdd i))),
      (List.range (List.ofFn (wire ∘ order)).length,List.ofFn (wire ∘ order))) =
      (TemplateAddresses.ofPorts (closed body extra balanced).gadget.input (closed body extra balanced).gadget.ports
        (Equiv.refl _) (wire ∘ order) (0,0)).1
    apply Prod.ext
    · unfold TemplateAddresses.ofPorts
      apply congrArg List.ofFn
      funext i
      have index : i = Fin.natAdd 0 (zeroAdd i) :=
        Fin.ext (by simp only [zeroAdd,finCongr_apply,Fin.val_cast,Fin.val_natAdd,Nat.zero_add])
      exact (closeNumberedMarkedRoot_port body (extra.labels side) balanced (zeroAdd i)).symm.trans
        (congrArg (localSocketNumber ∘ (closed body extra balanced).gadget.ports) index.symm)
    · change (List.range (List.ofFn (wire ∘ order)).length,List.ofFn (wire ∘ order)) =
        (List.ofFn (Fin.val : Fin (0+a) → ℕ),List.ofFn (wire ∘ order))
      apply Prod.ext
      · change List.range (List.ofFn (wire ∘ order)).length = List.ofFn (Fin.val : Fin (0+a) → ℕ)
        rw [List.length_ofFn,List.ofFn_eq_map,List.map_coe_finRange_eq_range]
      · rfl

end MarkedRectangularOperator
end SymPlGH.TwoSorted
