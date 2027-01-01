module

public import SymPlGH.Problem.Mixed.MixedCofacialNetwork
public import SymPlGH.Problem.Marked.MarkedFamilyInsertion

/-!
# Replacing mixed network binary occurrences cofacially

Each substituted graph is placed in its original edge band.
The original ternary spokes and the edge marking the two
exterior variables are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TwoTerminalNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

variable {I E R : Type} {J F S : E → Type}

/-- The vertex map of the substitution of a binary occurrence. -/
def substituteBinaryVertex (N : TwoTerminalNetwork I E R) (e : E) :
    Bool ⊕ J e → Bool ⊕ (I ⊕ (Σ e,J e))
  | .inl false => Sum.map id Sum.inl (N.binary.src e)
  | .inl true => Sum.map id Sum.inl (N.binary.dst e)
  | .inr j => .inr (.inr ⟨e,j⟩)

/-- Keep every old ternary and insert a cofacial network at each
binary occurrence. The new variable and ternary banks are numbered
by the old occurrences in which they are used. -/
def substituteBinaryFamily (N : TwoTerminalNetwork I E R) (H : ∀ e, TwoTerminalNetwork (J e) (F e) (S e)) :
    TwoTerminalNetwork (I ⊕ (Σ e,J e)) (Σ e,F e) (R ⊕ (Σ e,S e)) where
  binary := ⟨fun ef => N.substituteBinaryVertex ef.1 ((H ef.1).binary.src ef.2),
    fun ef => N.substituteBinaryVertex ef.1 ((H ef.1).binary.dst ef.2)⟩
  ports := fun r i => r.elim (fun r => Sum.map id Sum.inl (N.ports r i))
    (fun es => N.substituteBinaryVertex es.1 ((H es.1).ports es.2 i))

private def bandPrivate (J S : E → Type) : IncidenceEdge E R → Type
  | .inl e => J e ⊕ S e
  | .inr _ => Empty

private def bandEdge (F S : E → Type) : IncidenceEdge E R → Type
  | .inl e => IncidenceEdge (F e) (S e)
  | .inr _ => PUnit

private def binaryBands (H : ∀ e, TwoTerminalNetwork (J e) (F e) (S e)) :
    ∀ e : IncidenceEdge E R, TwoTerminal (bandPrivate J S e) (bandEdge F S e)
  | .inl e => (H e).incidenceGadget
  | .inr _ => singleEdge

private def binaryBandVertexEquiv :
    ((Bool ⊕ (I ⊕ R)) ⊕ (Σ e : IncidenceEdge E R, bandPrivate J S e)) ≃
      Bool ⊕ ((I ⊕ (Σ e,J e)) ⊕ (R ⊕ (Σ e,S e))) where
  toFun := by
    rintro (((b | (i | r))) | ⟨e | r,left⟩)
    · exact .inl b
    · exact .inr (.inl (.inl i))
    · exact .inr (.inr (.inl r))
    · rcases left with j | s
      · exact .inr (.inl (.inr ⟨e,j⟩))
      · exact .inr (.inr (.inr ⟨e,s⟩))
    · exact left.elim
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl i)) => .inl (.inr (.inl i))
    | .inr (.inl (.inr ⟨e,j⟩)) => .inr ⟨.inl e,.inl j⟩
    | .inr (.inr (.inl r)) => .inl (.inr (.inr r))
    | .inr (.inr (.inr ⟨e,s⟩)) => .inr ⟨.inl e,.inr s⟩
  left_inv := by
    rintro ((b | (i | r)) | ⟨e | _,left⟩)
    · rfl
    · rfl
    · rfl
    · cases left <;> rfl
    · exact left.elim
  right_inv := by
    rintro (b | ((i | ⟨e,j⟩) | (r | ⟨e,s⟩))) <;> rfl

private def binaryBandEdgeEquiv :
    (Σ e : IncidenceEdge E R, bandEdge F S e) ≃
      IncidenceEdge (Σ e,F e) (R ⊕ (Σ e,S e)) where
  toFun := by
    rintro ⟨e | ⟨r,i⟩,f⟩
    · rcases f with f | ⟨s,k⟩
      · exact .inl ⟨e,f⟩
      · exact .inr (.inr ⟨e,s⟩,k)
    · exact .inr (.inl r,i)
  invFun
    | .inl ⟨e,f⟩ => ⟨.inl e,.inl f⟩
    | .inr (.inl r,i) => ⟨.inr (r,i),PUnit.unit⟩
    | .inr (.inr ⟨e,s⟩,i) => ⟨.inl e,.inr (s,i)⟩
  left_inv := by
    rintro ⟨e | ⟨r,i⟩,f⟩
    · rcases f with f | ⟨s,k⟩ <;> rfl
    · change PUnit at f
      cases f
      rfl
  right_inv := by
    rintro (⟨e,f⟩ | ⟨r | ⟨e,s⟩,i⟩) <;> rfl

private theorem binaryBandVariable_read (N : TwoTerminalNetwork I E R) (e : E)
    (v : Bool ⊕ J e) :
    binaryBandVertexEquiv (S := S)
      (N.incidenceGadget.insertFamilyVertex (W := bandPrivate J S) (.inl e)
        (Sum.map id Sum.inl v)) =
      Sum.map id Sum.inl (N.substituteBinaryVertex e v) := by
  rcases v with b | j
  · cases b
    · rcases h : N.binary.src e with b | i <;> simp [incidenceGadget,incidence,
        incidenceGraph,MultiGraph.reindex,insertFamilyVertex,substituteBinaryVertex,
        binaryBandVertexEquiv,h] <;> rfl
    · rcases h : N.binary.dst e with b | i <;> simp [incidenceGadget,incidence,
        incidenceGraph,MultiGraph.reindex,insertFamilyVertex,substituteBinaryVertex,
        binaryBandVertexEquiv,h] <;> rfl
  · rfl

/-- Substituting the binary occurrences preserves the cofacial
exterior pair of the original mixed graph. -/
theorem substituteBinaryFamily_planar
    [Fintype I] [Fintype E] [Fintype R] [∀ e,Fintype (J e)] [∀ e,Fintype (F e)] [∀ e,Fintype (S e)]
    (N : TwoTerminalNetwork I E R) (H : ∀ e, TwoTerminalNetwork (J e) (F e) (S e))
    (plane : PlanarEdgeGadget N.incidenceGadget) (cofacial : ∀ e, PlanarEdgeGadget (H e).incidenceGadget) :
    PlanarEdgeGadget (N.substituteBinaryFamily H).incidenceGadget := by
  let _ : ∀ e : IncidenceEdge E R, Fintype (bandPrivate J S e) := by
    rintro (e | _)
    · exact inferInstanceAs (Fintype (J e ⊕ S e))
    · exact inferInstanceAs (Fintype Empty)
  let _ : ∀ e : IncidenceEdge E R, Fintype (bandEdge F S e) := by
    rintro (e | _)
    · exact inferInstanceAs (Fintype (IncidenceEdge (F e) (S e)))
    · exact inferInstanceAs (Fintype PUnit)
  have allBands (e : IncidenceEdge E R) : PlanarEdgeGadget (binaryBands H e) := by
    rcases e with e | r
    · exact cofacial e
    · exact StripDrawing.singleEdge_planarEdgeGadget
  obtain ⟨D,outer⟩ := plane
  have marked : (N.incidenceGadget.withEdge (.inl false) (.inl true)).Planar :=
    outer.withEdge_planar (by simp)
  have placed := insertFamily_withEdge_planar N.incidenceGadget (binaryBands H)
    allBands (.inl false) (.inl true) marked
  let target := (N.substituteBinaryFamily H).incidenceGadget
  let reindex : IncidenceEquiv
      ((N.incidenceGadget.insertFamily (binaryBands H)).withEdge (.inl (.inl false)) (.inl (.inl true)))
      (target.withEdge (.inl false) (.inl true)) := {
    vertex := binaryBandVertexEquiv
    edge := (binaryBandEdgeEquiv (F := F) (S := S)).sumCongr (Equiv.refl Unit)
    src_eq := by
      rintro (⟨e | ⟨r,i⟩,f⟩ | m)
      · rcases f with f | ⟨s,i⟩
        · exact (binaryBandVariable_read N e ((H e).binary.src f)).symm
        · exact (binaryBandVariable_read N e ((H e).ports s i)).symm
      · rcases h : N.ports r i with b | i'
        · cases b <;> simp [target,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
            insertFamily,insertFamilyVertex,withEdge,binaryBands,singleEdge,binaryBandVertexEquiv,
            binaryBandEdgeEquiv,substituteBinaryFamily,h]
        · simp [target,incidenceGadget,incidence,incidenceGraph,MultiGraph.reindex,
            insertFamily,insertFamilyVertex,withEdge,binaryBands,singleEdge,binaryBandVertexEquiv,
            binaryBandEdgeEquiv,substituteBinaryFamily,h]
      · rfl
    dst_eq := by
      rintro (⟨e | ⟨r,i⟩,f⟩ | m)
      · rcases f with f | ⟨s,i⟩
        · exact (binaryBandVariable_read N e ((H e).binary.dst f)).symm
        · rfl
      · rfl
      · rfl }
  exact planarEdgeGadget_of_withEdge_planar target (reindex.planar_iff.mp placed)

end SymPlGH.MixedTriangles.TwoTerminalNetwork
