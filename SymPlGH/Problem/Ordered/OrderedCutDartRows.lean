module

public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import PlanarHom.PlanarityLRRealizationRotationSystem

/-!
# The directed arms and vertex rows of an ordered cut graph

An original outgoing flag names the first or last interval in its
direction. A cut names two consecutive intervals. The old vertex row
keeps its order and every new vertex has a two-dart row.
-/

@[expose] public section

namespace PlanarHom.MultiGraph.OrderedEdgeCuts

open Kasteleyn PlanarityLRRealization

variable {V E : Type} (C : OrderedEdgeCuts E)

/-- The two outward directions of the actual ordered pieces. -/
def originalArm (a : Dart E) : Dart C.Piece :=
  (⟨a.1,if a.2 then 0 else Fin.last (C.count a.1)⟩,a.2)

/-- The backward arm precedes the cut and the forward arm follows it. -/
def contactArm (a : C.Cut) (forward : Bool) : Dart C.Piece :=
  (⟨a.1,if forward then a.2.succ else a.2.castSucc⟩,forward)

/-- The old flags and two flags per cut exhaust the literal subdivided
edge occurrences. An original loop retains both directed flags. -/
def armEquiv : Dart E ⊕ (C.Cut × Bool) ≃ Dart C.Piece where
  toFun := Sum.elim C.originalArm (fun a => C.contactArm a.1 a.2)
  invFun a :=
    if a.2 then
      Fin.cases (.inl (a.1.1,true)) (fun i => .inr (⟨a.1.1,i⟩,true)) a.1.2
    else
      Fin.lastCases (.inl (a.1.1,false)) (fun i => .inr (⟨a.1.1,i⟩,false)) a.1.2
  left_inv := by
    rintro (⟨e,b⟩ | ⟨⟨e,i⟩,b⟩) <;> cases b <;> simp [originalArm,contactArm]
  right_inv := by
    rintro ⟨⟨e,i⟩,b⟩
    cases b
    · induction i using Fin.lastCases <;> simp [originalArm,contactArm]
    · induction i using Fin.cases <;> simp [originalArm,contactArm]

/-- The arm equivalence sends an original dart to its original arm. -/
@[simp] theorem armEquiv_original (a : Dart E) : C.armEquiv (.inl a) = C.originalArm a := rfl

/-- The arm equivalence sends a cut contact in a direction to the contact arm in that direction. -/
@[simp] theorem armEquiv_contact (a : C.Cut) (forward : Bool) :
    C.armEquiv (.inr (a,forward)) = C.contactArm a forward := rfl

variable {G : MultiGraph V E}

/-- The original arm of a dart is hosted at the dart's tail. -/
@[simp] theorem originalArm_host (a : Dart E) :
    ((C.graph G).dartPair (C.originalArm a)).1 = .inl (G.dartPair a).1 := by
  rcases a with ⟨e,b⟩
  exact (C.graph_dart_at_original_iff G e _ b _).mpr ⟨rfl,rfl⟩

/-- A contact arm is hosted at its cut vertex. -/
@[simp] theorem contactArm_host (a : C.Cut) (forward : Bool) :
    ((C.graph G).dartPair (C.contactArm a forward)).1 = .inr a := by
  apply (C.graph_dart_at_sweepCut_iff G a _).2
  cases forward
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Original arms are injective. -/
theorem originalArm_injective : Function.Injective C.originalArm :=
  fun _ _ h => Sum.inl.inj (C.armEquiv.injective h)

/-- The two contact arms of a dart are distinct. -/
theorem contactArm_apart (a : C.Cut) : C.contactArm a false ≠ C.contactArm a true := by
  intro h
  exact Bool.false_ne_true (congrArg Prod.snd h)

variable [DecidableEq (Dart E)] [DecidableEq (Dart C.Piece)] (rows : RotationRows G)

/-- The inherited cyclic order on the actual vertices of the cut
graph. Old isolated sites retain their empty row. -/
def inheritedRows : RotationRows (C.graph G) where
  row
    | .inl v => (rows.row v).map C.originalArm
    | .inr a => [C.contactArm a false,C.contactArm a true]
  nodup v := by
    cases v
    · exact (rows.nodup _).map C.originalArm_injective
    · simp [C.contactArm_apart]
  mem v d := by
    obtain ⟨a,rfl⟩ := C.armEquiv.surjective d
    rcases v with (v | c)
    · change C.armEquiv a ∈ (rows.row v).map C.originalArm ↔ _
      rcases a with (a | ⟨a,forward⟩)
      · rw [armEquiv_original,originalArm_host,List.mem_map]
        simpa only [C.originalArm_injective.eq_iff,exists_eq_right,Sum.inl.injEq] using rows.mem v a
      · simp only [armEquiv_contact,contactArm_host,reduceCtorEq,iff_false,List.mem_map]
        rintro ⟨b,_,eq⟩
        have impossible : Sum.inl b = Sum.inr (a,forward) :=
          C.armEquiv.injective (show C.armEquiv (.inl b) = C.armEquiv (.inr (a,forward)) from eq)
        exact Sum.inl_ne_inr impossible
    · change C.armEquiv a ∈ [(⟨c.1,c.2.castSucc⟩,false),(⟨c.1,c.2.succ⟩,true)] ↔ _
      simpa only [List.mem_cons,List.not_mem_nil,or_false,eq_comm] using
        (C.graph_dart_at_sweepCut_iff G c (C.armEquiv a)).symm

/-- The inherited rotation sends the original arm of a dart to the original arm of its rotation. -/
@[simp] theorem inheritedRows_original_rotation (a : Dart E) :
    (C.inheritedRows rows).rotation (C.originalArm a) = C.originalArm (rows.rotation a) := by
  rw [RotationRows.rotation_apply,C.originalArm_host]
  exact map_formPerm_apply _ C.originalArm_injective _ (rows.nodup _) ((rows.mem _ _).mpr rfl)

/-- The inherited rotation exchanges the two contact arms at a cut vertex. -/
@[simp] theorem inheritedRows_contact_rotation (a : C.Cut) (forward : Bool) :
    (C.inheritedRows rows).rotation (C.contactArm a forward) = C.contactArm a (!forward) := by
  rw [RotationRows.rotation_apply,C.contactArm_host]
  change [C.contactArm a false,C.contactArm a true].formPerm _ = _
  rw [List.formPerm_pair]
  cases forward
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

end PlanarHom.MultiGraph.OrderedEdgeCuts
