module

public import PlanarHom.FisherPolygonEuler
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# Decorate the vertices of a rotation by wheels

Each old dart becomes a rim vertex. An old edge joins its two
rim vertices. The stored row labels the consecutive rim edges
and the spokes from the original vertex. Isolated sites remain
isolated vertices of the decorated graph.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} [DecidableEq (Dart E)]
    (R : RotationRows G)

/-- The edges of the wheel decoration: connectors, rim edges and spokes. -/
abbrev Edge (E : Type) := E ⊕ (Dart E ⊕ Dart E)
/-- The vertices of the wheel decoration: one rim vertex per dart and the original vertices. -/
abbrev Vertex (V E : Type) := Dart E ⊕ V

/-- The incidence graph with a centre at each original vertex,
its ordered rim and the original connectors between rims. -/
def graph : MultiGraph (Vertex V E) (Edge E) where
  src
    | .inl e => .inl (e,true)
    | .inr (.inl a) => .inl a
    | .inr (.inr a) => .inr (G.dartPair a).1
  dst
    | .inl e => .inl (e,false)
    | .inr (.inl a) => .inl (R.rotation a)
    | .inr (.inr a) => .inl a

/-- The connector dart of a dart. -/
def connector (a : Dart E) : Dart (Edge E) := (.inl a.1,a.2)
/-- The rim dart to the next rim vertex. -/
def rimNext (a : Dart E) : Dart (Edge E) := (.inr (.inl a),true)
/-- The rim dart from the previous rim vertex. -/
def rimPrev (a : Dart E) : Dart (Edge E) := (.inr (.inl (R.rotation.symm a)),false)
/-- The spoke dart at the centre. -/
def spokeCenter (a : Dart E) : Dart (Edge E) := (.inr (.inr a),true)
/-- The spoke dart at the rim. -/
def spokeRim (a : Dart E) : Dart (Edge E) := (.inr (.inr a),false)

/-- The rotation row of a vertex of the decoration. -/
def row : Vertex V E → List (Dart (Edge E))
  | .inl a => [connector a,rimNext a,spokeRim a,rimPrev R a]
  | .inr v => (R.row v).map spokeCenter

/-- The connector dart lies on the host of the original dart. -/
@[simp] theorem connector_host (a : Dart E) :
    ((graph R).dartPair (connector a)).1 = .inl a := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- The next rim dart lies on the host of the original dart. -/
@[simp] theorem rimNext_host (a : Dart E) :
    ((graph R).dartPair (rimNext a)).1 = .inl a := rfl

/-- The previous rim dart lies on the host of the original dart. -/
@[simp] theorem rimPrev_host (a : Dart E) :
    ((graph R).dartPair (rimPrev R a)).1 = .inl a := by
  change Sum.inl (R.rotation (R.rotation.symm a)) = _
  rw [Equiv.apply_symm_apply]

/-- The centre dart of the spoke of `a` lies at the host vertex of `a`'s source. -/
@[simp] theorem spokeCenter_host (a : Dart E) :
    ((graph R).dartPair (spokeCenter a)).1 = .inr (G.dartPair a).1 := rfl

/-- The rim end of the spoke lies on the host of the original dart. -/
@[simp] theorem spokeRim_host (a : Dart E) :
    ((graph R).dartPair (spokeRim a)).1 = .inl a := rfl

theorem BridgeRotationWheel.row_nodup (x : Vertex V E) : (row R x).Nodup := by
  rcases x with a | v
  · simp [row,connector,rimNext,spokeRim,rimPrev]
  · apply (R.nodup v).map
    intro a b same
    exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst same))
open BridgeRotationWheel

theorem BridgeRotationWheel.mem_row (x : Vertex V E) (t : Dart (Edge E)) :
    t ∈ row R x ↔ ((graph R).dartPair t).1 = x := by
  rcases t with ⟨(e | (a | a)),b⟩
  · change connector (e,b) ∈ row R x ↔ ((graph R).dartPair (connector (e,b))).1 = x
    rw [connector_host]
    rcases x with ⟨f,b'⟩ | v <;>
      simp [row,connector,rimNext,spokeRim,rimPrev,spokeCenter,Prod.mk.injEq,eq_comm]
  · cases b
    · have t : ((.inr (.inl a),false) : Dart (Edge E)) = rimPrev R (R.rotation a) := by
        simp only [rimPrev,Equiv.symm_apply_apply]
      rw [t,rimPrev_host]
      cases x <;> simp [row,connector,rimNext,spokeRim,rimPrev,spokeCenter]
    · change rimNext a ∈ row R x ↔ ((graph R).dartPair (rimNext a)).1 = x
      rw [rimNext_host]
      cases x <;> simp [row,connector,rimNext,spokeRim,rimPrev,spokeCenter]
  · cases b
    · change spokeRim a ∈ row R x ↔ ((graph R).dartPair (spokeRim a)).1 = x
      rw [spokeRim_host]
      cases x <;> simp [row,connector,rimNext,spokeRim,rimPrev,spokeCenter]
    · change spokeCenter a ∈ row R x ↔ ((graph R).dartPair (spokeCenter a)).1 = x
      rw [spokeCenter_host]
      cases x with
      | inl d => simp [row,connector,rimNext,spokeRim,rimPrev,spokeCenter]
      | inr v => simpa [row,spokeCenter] using R.mem v a

/-- The geometric subdivision uses one old cyclic row at each
centre and a four-step row at each rim vertex. -/
def rows : RotationRows (graph R) := ⟨row R,row_nodup R,mem_row R⟩

/-- The rotation sends a connector to the next rim dart. -/
theorem rotate_connector (a : Dart E) :
    (rows R).rotation (connector a) = rimNext a := by
  rw [RotationRows.rotation_apply,connector_host]
  have step := List.formPerm_apply_getElem (row R (.inl a)) (row_nodup R _) 0 (by simp [row])
  exact step

/-- The rotation sends the next rim dart to the rim end of the spoke. -/
theorem rotate_rimNext (a : Dart E) :
    (rows R).rotation (rimNext a) = spokeRim a := by
  rw [RotationRows.rotation_apply,rimNext_host]
  have step := List.formPerm_apply_getElem (row R (.inl a)) (row_nodup R _) 1 (by simp [row])
  exact step

/-- The rotation sends the rim end of a spoke to the previous rim dart. -/
theorem rotate_spokeRim (a : Dart E) :
    (rows R).rotation (spokeRim a) = rimPrev R a := by
  rw [RotationRows.rotation_apply,spokeRim_host]
  have step := List.formPerm_apply_getElem (row R (.inl a)) (row_nodup R _) 2 (by simp [row])
  exact step

/-- The rotation sends the previous rim dart to the connector. -/
theorem rotate_rimPrev (a : Dart E) :
    (rows R).rotation (rimPrev R a) = connector a := by
  rw [RotationRows.rotation_apply,rimPrev_host]
  simp [rows,row]

/-- At the centre each spoke retains the exact original successor. -/
theorem rotate_spokeCenter (a : Dart E) :
    (rows R).rotation (spokeCenter a) = spokeCenter (R.rotation a) := by
  rw [RotationRows.rotation_apply,spokeCenter_host,RotationRows.rotation_apply]
  apply map_formPerm_apply
  · intro x y same
    exact Sum.inr.inj (Sum.inr.inj (congrArg Prod.fst same))
  · exact R.nodup _
  · exact (R.mem _ _).mpr rfl

end SymPlGH.Bridge.RotationWheel
