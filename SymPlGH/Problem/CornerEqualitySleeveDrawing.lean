module

public import PlanarHom.PlaneDrawingSelectiveReverse
public import Mathlib.Topology.Path

/-!
# Put both equality arms on the actual corner approach

The middle column is the original parameter midpoint. The two
row-to-column edges use its two original half leads, with the
rim-side half reversed. Different visits keep different columns.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

variable {V A : Type}

def cornerLeadGraph (arrive : A → V) : MultiGraph (V ⊕ A) A :=
  ⟨Sum.inl ∘ arrive,Sum.inr⟩

/-- The retained original vertices and the new rim marks form the row
shore. Each lead has one new private column. -/
def cornerEqualitySleeveGraph (arrive : A → V) : MultiGraph ((V ⊕ A) ⊕ A) (A × Bool) :=
  (cornerLeadGraph arrive).subdivide.reverseWhere Prod.snd

/-- An old arm of the sleeve starts at its arriving old vertex. -/
@[simp] theorem cornerEqualitySleeveGraph_src_old (arrive : A → V) (a : A) :
    (cornerEqualitySleeveGraph arrive).src (a,false) = .inl (.inl (arrive a)) := rfl

/-- A rim arm of the sleeve starts at its rim vertex. -/
@[simp] theorem cornerEqualitySleeveGraph_src_rim (arrive : A → V) (a : A) :
    (cornerEqualitySleeveGraph arrive).src (a,true) = .inl (.inr a) := rfl

/-- Every arm of the sleeve ends at its middle vertex. -/
@[simp] theorem cornerEqualitySleeveGraph_dst (arrive : A → V) (a : A) (b : Bool) :
    (cornerEqualitySleeveGraph arrive).dst (a,b) = .inr a := by cases b <;> rfl

/-- The two directed sleeve arms follow every actual approach. This adds
only the named private middles, and retains all old vertex positions. -/
theorem exists_cornerEqualitySleeveDrawing (arrive : A → V) (old : V ↪ Plane)
    (rim : A → Plane) (lead : ∀ a, Path (old (arrive a)) (rim a))
    (offOld : ∀ a (t : I), 0 < (t : ℝ) → lead a t ∉ range old)
    (simple : ∀ a, Function.Injective (lead a))
    (apart : Pairwise fun a b => Disjoint (lead a '' Ioc (0 : I) 1) (lead b '' Ioc (0 : I) 1)) :
    ∃ S : PlaneDrawing (cornerEqualitySleeveGraph arrive),
      (∀ v, S.point (.inl (.inl v)) = old v) ∧
      (∀ a, S.point (.inl (.inr a)) = rim a) ∧
      (∀ a, S.point (.inr a) = lead a PlaneDrawing.half) ∧
      ∀ a b, range (S.curve (a,b)) ⊆ range (lead a) := by
  have meet (a b : A) (s t : I) (liveS : 0 < (s : ℝ)) (liveT : 0 < (t : ℝ))
      (same : lead a s = lead b t) : a = b ∧ s = t := by
    have label : a = b := by
      by_contra different
      exact Set.disjoint_left.mp (apart different) ⟨s,⟨liveS,le_top⟩,rfl⟩
        ⟨t,⟨liveT,le_top⟩,same.symm⟩
    subst b
    exact ⟨rfl,simple a same⟩
  let D : PlaneDrawing (cornerLeadGraph arrive) := {
    point := Sum.elim old rim
    curve := fun a => (lead a).toContinuousMap
    point_injective := by
      rintro (v | a) (w | b) same
      · exact congrArg Sum.inl (old.injective same)
      · have hit : lead b 1 ∈ range old := ⟨v,same.trans (lead b).target.symm⟩
        exact (offOld b 1 zero_lt_one hit).elim
      · have hit : lead a 1 ∈ range old := ⟨w,same.symm.trans (lead a).target.symm⟩
        exact (offOld a 1 zero_lt_one hit).elim
      · exact congrArg Sum.inr (meet a b 1 1 zero_lt_one zero_lt_one
          ((lead a).target.trans (same.trans (lead b).target.symm))).1
    curve_zero := fun a => (lead a).source
    curve_one := fun a => (lead a).target
    interior_injective := fun a b s t hs ht same => meet a b s t hs.1 ht.1 same
    interior_avoids := by
      rintro a t ht (v | b) same
      · exact offOld a t ht.1 ⟨v,same.symm⟩
      · have atEnd := (meet a b t 1 ht.1 zero_lt_one (same.trans (lead b).target.symm)).2
        exact ht.2.ne (congrArg Subtype.val atEnd) }
  let S := D.subdivide.reverseWhere Prod.snd
  refine ⟨S,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro a b
  cases b <;> rintro _ ⟨t,rfl⟩
  · exact ⟨PlaneDrawing.halfParameter false t,rfl⟩
  · exact ⟨PlaneDrawing.halfParameter true (unitInterval.symm t),rfl⟩

end PlanarHom.MultiGraph
