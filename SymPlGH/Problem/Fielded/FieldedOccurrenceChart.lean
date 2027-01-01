module

public import SymPlGH.Problem.Fielded.FieldedIncidenceEquiv
public import SymPlGH.Problem.Native.NativeRailTemplateExact

/-!
# Marked incidence charts before numbering

An abstract occurrence graph retains the shore of each addressed
vertex and the literal field words on that shore.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph
open PlanarCounting.Statement (toPlanarHomGraph)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

/-- The occurrence graph of a fielded input. -/
abbrev fieldedOccurrenceGraph (I : FieldedInput P) :=
  toPlanarHomGraph (I.graph.val.toGraph (Classical.choose I.graph.property))

/-- The left field word of a vertex. -/
abbrev leftFieldWord (I : FieldedInput P) : ShoreVertices I.graph.val → List (Fin P.leftFields.length) :=
  Sum.elim I.leftMarks (fun _ => [])

/-- The right field word of a vertex. -/
abbrev rightFieldWord (I : FieldedInput P) : ShoreVertices I.graph.val → List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) I.rightMarks

/-- Incidence and exact marks of an actual graph at abstract addresses. -/
structure FieldedOccurrenceChart (I : FieldedInput P) {V E : Type}
    (G : MultiGraph V E) (shore : V → Bool)
    (left : V → List (Fin P.leftFields.length)) (right : V → List (Fin P.rightFields.length)) where
  incidence : IncidenceEquiv (fieldedOccurrenceGraph I) G
  tag : ∀ v, shore (incidence.vertex v) = shoreSide v
  leftWord : ∀ v, leftFieldWord I v = left (incidence.vertex v)
  rightWord : ∀ v, rightFieldWord I v = right (incidence.vertex v)

namespace FieldedOccurrenceChart

variable {I J : FieldedInput P} {V E W F : Type} {G : MultiGraph V E} {H : MultiGraph W F}
    {shore : V → Bool} {left : V → List (Fin P.leftFields.length)}
    {right : V → List (Fin P.rightFields.length)}
    {side : W → Bool} {left' : W → List (Fin P.leftFields.length)}
    {right' : W → List (Fin P.rightFields.length)}

/-- Give the actual graph its own addresses. -/
def refl (I : FieldedInput P) :
    FieldedOccurrenceChart I (fieldedOccurrenceGraph I) shoreSide (leftFieldWord I) (rightFieldWord I) :=
  ⟨⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Transport addresses, keeping every original edge occurrence. -/
def move (C : FieldedOccurrenceChart I G shore left right) (A : IncidenceEquiv G H)
    (tag : ∀ v, side (A.vertex v) = shore v) (readLeft : ∀ v, left' (A.vertex v) = left v)
    (readRight : ∀ v, right' (A.vertex v) = right v) :
    FieldedOccurrenceChart I H side left' right' where
  incidence := C.incidence.trans A
  tag v := (tag (C.incidence.vertex v)).trans (C.tag v)
  leftWord v := (C.leftWord v).trans (readLeft (C.incidence.vertex v)).symm
  rightWord v := (C.rightWord v).trans (readRight (C.incidence.vertex v)).symm

/-- Transport a chart along an equality of inputs. -/
def castInput (same : I = J) (C : FieldedOccurrenceChart I G shore left right) :
    FieldedOccurrenceChart J G shore left right := same ▸ C

/-- Casting an occurrence chart along an equality of inputs keeps its vertex map. -/
theorem castInput_vertex {I J : FieldedInput P} (same : I = J)
    (C : FieldedOccurrenceChart I G shore left right) (v : ShoreVertices I.graph.val)
    (w : ShoreVertices J.graph.val)
    (number : NativeRailPiece.localSocketNumber v = NativeRailPiece.localSocketNumber w) :
    (C.castInput same).incidence.vertex w = C.incidence.vertex v := by
  subst J
  suffices w = v by rw [this]; rfl
  rcases v with (i|i) <;> rcases w with (j|j)
  · exact congrArg Sum.inl (Fin.ext (congrArg Prod.snd number).symm)
  · exact (Bool.false_ne_true (congrArg Prod.fst number)).elim
  · exact (Bool.false_ne_true (congrArg Prod.fst number).symm).elim
  · exact congrArg Sum.inr (Fin.ext (congrArg Prod.snd number).symm)

/-- Two marked numberings of the same addressed graph are equivalent. -/
def between (C : FieldedOccurrenceChart I G shore left right)
    (D : FieldedOccurrenceChart J G shore left right) : FieldedIncidenceEquiv I J where
  incidence := C.incidence.trans D.incidence.symm
  shore v := by
    change shoreSide (D.incidence.vertex.symm (C.incidence.vertex v)) = shoreSide v
    rw [← D.tag,Equiv.apply_symm_apply,C.tag]
  leftWord v := by
    change leftFieldWord I v = leftFieldWord J (D.incidence.vertex.symm (C.incidence.vertex v))
    rw [C.leftWord,D.leftWord,Equiv.apply_symm_apply]
  rightWord v := by
    change rightFieldWord I v = rightFieldWord J (D.incidence.vertex.symm (C.incidence.vertex v))
    rw [C.rightWord,D.rightWord,Equiv.apply_symm_apply]

end FieldedOccurrenceChart
end SymPlGH.TwoSorted
