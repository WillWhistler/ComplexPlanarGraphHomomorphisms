module

public import SymPlGH.Problem.Native.NativeDirectRailJoinRead
public import SymPlGH.Problem.JoinAtNamedPorts

/-!
# Compare a marked interval seam with a weld at the same named cuts
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)

variable {l r a b c : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin (a+b) → Bool} {v : Fin (c+b) → Bool}
  (G : ResidueBoundaryGadget R u) (H : ResidueBoundaryGadget R v)

abbrev graph (F : FieldedInput P) :=
  toPlanarHomGraph (F.graph.val.toGraph (Classical.choose F.graph.property))

/-- The public names for the final interval of the original contour. -/
def suffixPorts : Fin b ↪ G.OldVertex :=
  (Function.Embedding.mk (Fin.natAdd a) (Fin.natAdd_injective _ _)).trans G.ports

private abbrev UnsewnVertex := {x : G.OldVertex // x ∉ Set.range G.suffixPorts}

private def outside : Fin a ⊕ G.PrivateVertex → G.UnsewnVertex
  | .inl i => ⟨G.ports (Fin.castAdd b i),by
      rintro ⟨j,read⟩
      have same := congrArg Fin.val (G.ports.injective read)
      simp only [Function.Embedding.coeFn_mk,Fin.val_natAdd,Fin.val_castAdd] at same
      omega⟩
  | .inr x => ⟨x.val,fun ⟨j,read⟩ => x.property ⟨Fin.natAdd a j,read⟩⟩

private theorem outside_number (x : Fin a ⊕ G.PrivateVertex) :
    (G.outside x).val = G.seamPieceNumber (Sum.map id Sum.inr x) := by
  cases x
  · exact (G.seamPieceNumber_kept _).symm
  · exact (G.seamPieceNumber_private _).symm

private def outsideEquiv : Fin a ⊕ G.PrivateVertex ≃ G.UnsewnVertex :=
  Equiv.ofBijective G.outside ⟨by
    intro x y eq
    have read := congrArg Subtype.val eq
    rw [outside_number,outside_number] at read
    have names := G.seamPieceNumber.injective read
    exact Sum.map_injective.mpr ⟨Function.injective_id,Sum.inr_injective⟩ names, by
    rintro ⟨x,out⟩
    obtain ⟨i | (j | x),rfl⟩ := G.seamPieceNumber.surjective x
    · exact ⟨.inl i,Subtype.ext (G.seamPieceNumber_kept i).symm⟩
    · exact (out ⟨j,(G.seamPieceNumber_shared j).symm⟩).elim
    · exact ⟨.inr x,Subtype.ext (G.seamPieceNumber_private x).symm⟩⟩

private theorem at_outside (x : G.UnsewnVertex) :
    vertexAtNamedPorts G.suffixPorts x.val = .inl x := by
  change vertexAtNamedPorts G.suffixPorts ((vertexAtNamedPorts G.suffixPorts).symm (.inl x)) = _
  exact (vertexAtNamedPorts G.suffixPorts).apply_symm_apply _

/-- The literal named weld underlying the marked interval seam. -/
def markedSeamNamedGraph :=
  (graphAtNamedPorts (graph G.input) G.suffixPorts).joinAtCommonCuts
    (graphAtNamedPorts (graph H.input) H.suffixPorts) (Equiv.refl (Fin b))

variable (matched : ∀ j : Fin b, u (Fin.natAdd a j) = v (Fin.natAdd c j))
  (law : G.MarkedSeamLaw H)

end SymPlGH.TwoSorted.ResidueBoundaryGadget
