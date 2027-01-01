module

public import SymPlGH.Problem.Native.NativeRailTemplateExact
public import SymPlGH.Problem.BlackFace.BlackFaceNativeSeamPieces

/-!
# Name a serialized native coupon by its actual physical contour

The local boundary embedding is read in its physical order.
The logical socket word may use a different order. The template
serializer moves the addresses through that exact permutation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeOrderedRailPiece

open SymPlGH SymPlGH.TwoSorted.NativeRailPiece

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
    {Socket : Type} {side : Socket → Bool}

/-- The exact literal serializer input for one ordered coupon
and a separately enumerated logical socket word. -/
def templateInput (G : NativeOrderedRailPiece R Socket side)
    (logical : Fin G.width ≃ Socket) (shared : Socket → TemplateSocket) (starts : ℕ × ℕ) :
    FieldedInput P × TemplateAddresses :=
  (G.gadget.input,TemplateAddresses.ofPorts G.gadget.input G.gadget.ports
    (G.order.trans logical.symm) (shared ∘ logical) starts)

/-- Naming the sockets keeps the template input. -/
theorem nameSockets_templateInput {n : ℕ} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget R word) (order : Fin n ≃ Socket)
    (typed : word = side ∘ order) (logical : Fin n ≃ Socket)
    (shared : Socket → TemplateSocket) (starts : ℕ × ℕ) :
    (nameSockets G order typed).templateInput logical shared starts =
      (G.input,TemplateAddresses.ofPorts G.input G.ports
        (order.trans logical.symm) (shared ∘ logical) starts) := by
  cases typed
  rfl

variable (G : NativeOrderedRailPiece R Socket side)
    (logical : Fin G.width ≃ Socket) (shared : Socket → TemplateSocket) (starts : ℕ × ℕ)

abbrev NativeRailOrderedTemplate.request := (G.templateInput logical shared starts).2
open NativeRailOrderedTemplate

private theorem physical_port (i : Fin G.width) :
    G.ports (G.order i) = G.gadget.ports i := by
  change G.gadget.ports (G.order.symm (G.order i)) = G.gadget.ports i
  rw [Equiv.symm_apply_apply]

private theorem named_address (v : ShoreVertices G.gadget.input.graph.val) :
    NativeRailPiece.vertexAddress G.gadget.input G.gadget.ports
        (fun i => ((shared ∘ logical) ((G.order.trans logical.symm) i)).2)
        (fun p => TemplateAddresses.privateAtLocal G.gadget.input (request G logical shared starts) p.val) v =
      NativeRailPiece.vertexAddress G.gadget.input G.ports (fun s => (shared s).2)
        (fun p => TemplateAddresses.privateAtLocal G.gadget.input (request G logical shared starts) p.val) v := by
  by_cases named : v ∈ Set.range G.gadget.ports
  · obtain ⟨i,rfl⟩ := named
    rw [NativeRailPiece.vertexAddress_port,← G.physical_port i,NativeRailPiece.vertexAddress_port]
    change (shared (logical (logical.symm (G.order i)))).2 = (shared (G.order i)).2
    rw [Equiv.apply_symm_apply]
  · have privateNamed : v ∉ Set.range G.ports := by
      intro assigned
      obtain ⟨s,atVertex⟩ := assigned
      exact named ⟨G.order.symm s,atVertex⟩
    refine (NativeRailPiece.vertexAddress_private _ _ _ _ ⟨v,named⟩).trans ?_
    symm
    exact NativeRailPiece.vertexAddress_private G.gadget.input G.ports (fun s => (shared s).2)
      (fun p => TemplateAddresses.privateAtLocal G.gadget.input (request G logical shared starts) p.val) ⟨v,privateNamed⟩

/-- The paid local piece is exactly the original native coupon,
addressed by its named shared sockets and the compact private ranks. -/
theorem templateSerializer_named :
    ((templateSerializer P).run (G.templateInput logical shared starts)).2 =
      fromPortAddresses G.gadget.input G.ports (fun s => (shared s).2)
        (fun p => TemplateAddresses.privateAtLocal G.gadget.input (request G logical shared starts) p.val) := by
  have literal := congrArg Prod.snd (templateSerializer_ofPorts G.gadget.input G.gadget.ports
    (G.order.trans logical.symm) (shared ∘ logical) starts)
  refine literal.trans ?_
  unfold fromPortAddresses
  apply congrArg (fun words => ofFielded P (words,G.gadget.input))
  apply Prod.ext
  · change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    exact funext fun i => G.named_address logical shared starts (.inl i)
  · change List.ofFn _ = List.ofFn _
    apply congrArg List.ofFn
    exact funext fun i => G.named_address logical shared starts (.inr i)

end SymPlGH.TwoSorted.NativeOrderedRailPiece
