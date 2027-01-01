module

public import SymPlGH.Problem.Swept.SweptMidpointReversal

/-!
# Original germs and identity midpoints in the subdivided body

The first half-edge at an old site keeps its original direction.
Its initial speed is halved, and every identity midpoint has
exactly the two directed half-edges of its own piece.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Kasteleyn PlaneDrawing PlanarityLRRealization

variable {V E : Type} (G : MultiGraph V E)

/-- The first half-edge reached in a directed walk from an old vertex. -/
def subdivideOriginalArm (a : Dart E) : Dart (E × Bool) := ((a.1,!a.2),a.2)

/-- The original arm map into the subdivision is injective. -/
theorem subdivideOriginalArm_injective : Function.Injective (subdivideOriginalArm (E := E)) := by
  intro a b equal
  exact Prod.ext (congrArg (fun d : Dart (E × Bool) => d.1.1) equal) (congrArg (fun d : Dart (E × Bool) => d.2) equal)

/-- The original arm of a dart in the subdivision starts at the dart's tail. -/
@[simp] theorem subdivideOriginalArm_tail (a : Dart E) :
    (G.subdivide.dartPair (subdivideOriginalArm a)).1 = .inl (G.dartPair a).1 := by
  rcases a with ⟨e,s⟩
  cases s <;> rfl

/-- The actual outgoing incidence at an old vertex of the
subdivision reads the original directed endpoint. -/
def subdivideOriginalDartEquiv (v : V) :
    {a : Dart (E × Bool) // (G.subdivide.dartPair a).1 = .inl v} ≃
      {a : Dart E // (G.dartPair a).1 = v} where
  toFun a := ⟨(a.val.1.1,a.val.2),by
    obtain ⟨⟨⟨e,b⟩,s⟩,owner⟩ := a
    cases b <;> cases s
    · cases owner
    · exact Sum.inl.inj owner
    · exact Sum.inl.inj owner
    · cases owner⟩
  invFun a := ⟨subdivideOriginalArm a.val,by rw [subdivideOriginalArm_tail,a.prop]⟩
  left_inv a := by
    obtain ⟨⟨⟨e,b⟩,s⟩,owner⟩ := a
    cases b <;> cases s
    · cases owner
    · rfl
    · rfl
    · cases owner
  right_inv a := by cases a; rfl

/-- The inherited rows use the actual first half-edges at old vertices
and the two literal directions at every inserted identity. -/
def subdivideRows [DecidableEq (Dart E)] [DecidableEq (Dart (E × Bool))]
    (rows : RotationRows G) : RotationRows G.subdivide where
  row
    | .inl v => (rows.row v).map subdivideOriginalArm
    | .inr e => [midpointOutgoing e false, midpointOutgoing e true]
  nodup v := by
    rcases v with v | e
    · exact (rows.nodup v).map subdivideOriginalArm_injective
    · simp [midpointOutgoing]
  mem v a := by
    rcases v with v | e
    · change a ∈ (rows.row v).map subdivideOriginalArm ↔ _
      rw [List.mem_map]
      constructor
      · rintro ⟨d,atRow,rfl⟩
        rw [subdivideOriginalArm_tail,(rows.mem v d).mp atRow]
      · intro h
        let d := G.subdivideOriginalDartEquiv v ⟨a,h⟩
        have read : subdivideOriginalArm d.val = a :=
          congrArg Subtype.val ((G.subdivideOriginalDartEquiv v).symm_apply_apply ⟨a,h⟩)
        exact ⟨d.val,(rows.mem v d.val).mpr d.prop,read⟩
    · change a ∈ [midpointOutgoing e false, midpointOutgoing e true] ↔ _
      rw [midpointOutgoing_iff]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨fun h => h.elim (fun eq => ⟨false,eq⟩) (fun eq => ⟨true,eq⟩),
        fun ⟨s,h⟩ => by cases s <;> simp [h]⟩

namespace PlaneDrawing

variable {G} (D : PlaneDrawing G)

end PlaneDrawing
end PlanarHom.MultiGraph
