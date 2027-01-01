module

public import SymPlGH.Source.Permutation.PermutationFirstReturnOrbitCount
public import SymPlGH.Source.Permutation.PermutationInvariantPartPlanarity
public import Mathlib.Tactic

/-!
# Add a chord at every row corner of a bipartite rotation

Each existing column dart is followed by the incoming chord dart, the
outgoing chord dart of the next old incidence, and the next old dart.
Each new triangle uses the two old sides of a row corner. The remaining
face follows the original boundary with one dart per old column step.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ColumnCorners

open SymPlGH.Source SymPlGH.Source.Permutation
open Equiv Equiv.Perm
open scoped Classical

variable {E : Type}

/-- The old edges and the corner chords each contribute two darts per
occurrence. Incoming darts are indexed by their destination incidence. -/
abbrev Darts (E : Type) := (E ⊕ E) ⊕ (E ⊕ E)

/-- The old row dart of an edge. -/
abbrev oldRow (e : E) : Darts E := .inl (.inl e)
/-- The old column dart of an edge. -/
abbrev oldColumn (e : E) : Darts E := .inl (.inr e)
/-- The outgoing chord dart of an edge. -/
abbrev outgoing (e : E) : Darts E := .inr (.inl e)
/-- The incoming chord dart of an edge. -/
abbrev incoming (e : E) : Darts E := .inr (.inr e)

/-- The original system of a row and a column rotation. -/
def original (row column : Equiv.Perm E) : PermutationSystem (E ⊕ E) :=
  ⟨Equiv.sumCongr row column, Equiv.sumComm E E⟩

/-- The rotation with a chord inserted at every row corner. -/
def rotation (row column : Equiv.Perm E) : Equiv.Perm (Darts E) where
  toFun
    | .inl (.inl e) => oldRow (row e)
    | .inl (.inr e) => incoming e
    | .inr (.inl e) => oldColumn e
    | .inr (.inr e) => outgoing (column e)
  invFun
    | .inl (.inl e) => oldRow (row.symm e)
    | .inl (.inr e) => outgoing e
    | .inr (.inl e) => incoming (column.symm e)
    | .inr (.inr e) => oldColumn e
  left_inv := by rintro ((e | e) | (e | e)) <;> simp
  right_inv := by rintro ((e | e) | (e | e)) <;> simp

/-- The pairing of the expanded darts. -/
def pairing (row : Equiv.Perm E) : Equiv.Perm (Darts E) :=
  Equiv.sumCongr (Equiv.sumComm E E) ((Equiv.sumCongr row row.symm).trans (Equiv.sumComm E E))

/-- The expanded permutation system. -/
def expanded (row column : Equiv.Perm E) : PermutationSystem (Darts E) :=
  ⟨rotation row column, pairing row⟩

/-- The extended rotation moves an old row dart to the old row dart of its row successor. -/
@[simp] theorem rotation_oldRow (r c : Equiv.Perm E) (e : E) :
    rotation r c (oldRow e) = oldRow (r e) := rfl

/-- The extended rotation moves an old column dart to the incoming chord dart. -/
@[simp] theorem rotation_oldColumn (r c : Equiv.Perm E) (e : E) :
    rotation r c (oldColumn e) = incoming e := rfl

/-- The rotation sends the outgoing dart of `e` to the old column dart of `e`. -/
@[simp] theorem rotation_outgoing (r c : Equiv.Perm E) (e : E) :
    rotation r c (outgoing e) = oldColumn e := rfl

/-- The rotation sends the incoming dart of `e` to the outgoing dart of `c e`. -/
@[simp] theorem rotation_incoming (r c : Equiv.Perm E) (e : E) :
    rotation r c (incoming e) = outgoing (c e) := rfl

abbrev ColumnCornerRotation.face (r c : Equiv.Perm E) : Equiv.Perm (Darts E) :=
  (expanded r c).left * (expanded r c).right
open ColumnCornerRotation

/-- The face permutation sends an old row dart to the incoming chord dart. -/
@[simp] theorem face_oldRow (r c : Equiv.Perm E) (e : E) :
    face r c (oldRow e) = incoming e := rfl

/-- The face permutation sends an old column dart to the old row dart of its row successor. -/
@[simp] theorem face_oldColumn (r c : Equiv.Perm E) (e : E) :
    face r c (oldColumn e) = oldRow (r e) := rfl

/-- The face permutation sends an outgoing chord dart to the outgoing chord dart after one row and
    one column step. -/
@[simp] theorem face_outgoing (r c : Equiv.Perm E) (e : E) :
    face r c (outgoing e) = outgoing (c (r e)) := rfl

/-- The face permutation sends an incoming chord dart to the old column dart of its row
    predecessor. -/
@[simp] theorem face_incoming (r c : Equiv.Perm E) (e : E) :
    face r c (incoming e) = oldColumn (r.symm e) := rfl

private theorem inCycle_apply {A : Type} (p : Equiv.Perm A) (x : A) :
    p.SameCycle x (p x) :=
  sameCycle_apply_right.mpr (SameCycle.refl _ _)

private theorem inCycle_sq {A : Type} (p : Equiv.Perm A) (x : A) :
    p.SameCycle x (p (p x)) :=
  (inCycle_apply p x).trans (inCycle_apply p (p x))

private theorem vertexReturn (r c : Equiv.Perm E) :
    FirstReturnOnEmbedding (expanded r c).left (original r c).left Sum.inl := by
  rintro (e | e)
  · exact ⟨1, by decide, by rw [pow_one]; rfl, by omega⟩
  · refine ⟨3, by decide, by rfl, ?_⟩
    intro step positive bound other
    interval_cases step
    · change incoming e ≠ Sum.inl other
      exact Sum.inr_ne_inl
    · change outgoing (c e) ≠ Sum.inl other
      exact Sum.inr_ne_inl

/-- The old incidence of an expanded dart. -/
def oldIncidence : Darts E → E ⊕ E
  | .inl a => a
  | .inr (.inl e) => .inr e
  | .inr (.inr e) => .inr e

private theorem vertex_projects (r c : Equiv.Perm E) (d : Darts E) :
    (expanded r c).left.SameCycle d (.inl (oldIncidence d)) := by
  rcases d with ((e | e) | (e | e))
  · exact SameCycle.refl _ _
  · exact SameCycle.refl _ _
  · exact inCycle_apply (rotation r c) (outgoing e)
  · exact (inCycle_apply (rotation r c) (oldColumn e)).symm

/-- Every new dart has the vertex of its original incidence. -/
theorem rotation_sameCycle_iff [Finite E] (r c : Equiv.Perm E) (a b : Darts E) :
    (expanded r c).left.SameCycle a b ↔
      (original r c).left.SameCycle (oldIncidence a) (oldIncidence b) := by
  have first := vertex_projects r c a
  have second := vertex_projects r c b
  have translates := (vertexReturn r c).sameCycle_iff _ _ _ Sum.inl_injective
    (oldIncidence a) (oldIncidence b)
  constructor
  · intro same
    exact translates.mp (first.symm.trans (same.trans second))
  · intro same
    exact first.trans ((translates.mpr same).trans second.symm)

/-- Corner chords add no vertices. -/
theorem orbitCount_rotation [Fintype E] [DecidableEq E] (r c : Equiv.Perm E) :
    orbitCount (expanded r c).left = orbitCount (original r c).left :=
  (vertexReturn r c).orbitCount_eq_of_cover Sum.inl_injective
    (fun d => ⟨oldIncidence d, vertex_projects r c d⟩)

abbrev ColumnCornerRotation.originalFace (r c : Equiv.Perm E) : Equiv.Perm (E ⊕ E) :=
  (original r c).left * (original r c).right

private theorem original_face_return (r c : Equiv.Perm E) :
    FirstReturnOnEmbedding (originalFace r c) (c * r) Sum.inr := by
  intro e
  refine ⟨2, by decide, by rfl, ?_⟩
  intro step positive bound other
  have : step = 1 := by omega
  subst step
  change Sum.inl (r e) ≠ Sum.inr other
  exact Sum.inl_ne_inr

private theorem orbitCount_originalFace [Fintype E] [DecidableEq E] (r c : Equiv.Perm E) :
    orbitCount (originalFace r c) = orbitCount (c * r) := by
  apply (original_face_return r c).orbitCount_eq_of_cover Sum.inr_injective
  rintro (e | e)
  · exact ⟨c e, inCycle_apply (originalFace r c) (.inl e)⟩
  · exact ⟨e, SameCycle.refl _ _⟩

private theorem faceReturn (r c : Equiv.Perm E) :
    FirstReturnOnEmbedding (face r c) (c * r) outgoing := by
  intro e
  exact ⟨1, by decide, by rw [pow_one]; rfl, by omega⟩

private def triangleIndex (r : Equiv.Perm E) : Darts E → Option E
  | .inl (.inl e) => some (r.symm e)
  | .inl (.inr e) => some e
  | .inr (.inl _) => none
  | .inr (.inr e) => some (r.symm e)

private theorem triangleIndex_preserved [Finite E] (r c : Equiv.Perm E) {a b : Darts E}
    (same : (face r c).SameCycle a b) : triangleIndex r a = triangleIndex r b := by
  have step : Function.Semiconj (triangleIndex r) (face r c) id := by
    rintro ((e | e) | (e | e)) <;> simp [triangleIndex]
  obtain ⟨n, arrives⟩ := same.exists_nat_pow_eq
  have along := step.iterate_right n a
  rw [Equiv.Perm.iterate_eq_pow, arrives, Function.iterate_id] at along
  exact along.symm

/-- The expansion adds one triangular face per original edge.
The other faces correspond exactly to the alternating old faces. -/
theorem orbitCount_faces [Fintype E] [DecidableEq E] (r c : Equiv.Perm E) :
    orbitCount (face r c) = orbitCount (originalFace r c) + Fintype.card E := by
  rw [orbitCount_originalFace]
  rw [← Nat.card_eq_fintype_card]
  apply (faceReturn r c).orbitCount_eq_add_of_cover
    (Sum.inr_injective.comp Sum.inl_injective) oldColumn
  · intro a b same
    exact Option.some.inj (triangleIndex_preserved r c same)
  · intro a b same
    have labels := triangleIndex_preserved r c same
    simp [triangleIndex] at labels
  · rintro ((e | e) | (e | e))
    · exact Or.inr ⟨r.symm e, inCycle_sq (face r c) (oldRow e)⟩
    · exact Or.inr ⟨e, SameCycle.refl _ _⟩
    · exact Or.inl ⟨e, SameCycle.refl _ _⟩
    · exact Or.inr ⟨r.symm e, inCycle_apply (face r c) (incoming e)⟩

private theorem across_row (r c : Equiv.Perm E) (e : E) :
    (original r c).Connected (.inr e) (.inr (r e)) := by
  apply Relation.EqvGen.trans _ (.inl e) _
  · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · have turn : (original r c).Connected (.inl e) (.inl (r e)) :=
      Relation.EqvGen.rel _ _ (Or.inl rfl)
    have cross : (original r c).Connected (.inl (r e)) (.inr (r e)) :=
      Relation.EqvGen.rel _ _ (Or.inr rfl)
    exact Relation.EqvGen.trans _ _ _ turn cross

private theorem projectStep (r c : Equiv.Perm E) (a b : Darts E)
    (step : (expanded r c).Step a b) : (original r c).Connected (oldIncidence a) (oldIncidence b) := by
  rcases step with step | step
  · change rotation r c a = b at step
    subst b
    rcases a with ((e | e) | (e | e))
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
  · change pairing r a = b at step
    subst b
    rcases a with ((e | e) | (e | e))
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    · exact across_row r c e
    · have backwards := (across_row r c (r.symm e)).symm
      simpa [oldIncidence, pairing] using backwards

private theorem liftStep [Finite E] (r c : Equiv.Perm E) (a b : E ⊕ E)
    (step : (original r c).Step a b) : (expanded r c).Connected (.inl a) (.inl b) := by
  rcases step with step | step
  · subst b
    apply (expanded r c).connected_of_left_sameCycle
    obtain ⟨n, _, returns, _⟩ := vertexReturn r c a
    exact ⟨n, by simpa only [zpow_natCast] using returns⟩
  · subst b
    exact Relation.EqvGen.rel _ _ (Or.inr rfl)

private def componentEquiv [Finite E] (r c : Equiv.Perm E) :
    (expanded r c).ComponentQuotient ≃ (original r c).ComponentQuotient where
  toFun := Quotient.lift (fun d => ⟦oldIncidence d⟧)
    (fun _ _ same => Quotient.sound (eqvGen_map_of_rel oldIncidence (projectStep r c) same))
  invFun := Quotient.lift (fun d => ⟦Sum.inl d⟧)
    (fun _ _ same => Quotient.sound (eqvGen_map_of_rel Sum.inl (liftStep r c) same))
  left_inv orbit := Quotient.inductionOn orbit (fun d =>
    Quotient.sound ((expanded r c).connected_of_left_sameCycle (vertex_projects r c d).symm))
  right_inv orbit := Quotient.inductionOn orbit (fun _ => rfl)

/-- Each chord lies within its original connected component. -/
theorem componentCount [Fintype E] (r c : Equiv.Perm E) :
    (expanded r c).componentCount = (original r c).componentCount :=
  Nat.card_congr (componentEquiv r c)

/-- Adding every column-to-column chord preserves the componentwise
Euler measure of the bipartite map. -/
theorem planarEulerMeasure [Fintype E] [DecidableEq E] (r c : Equiv.Perm E) :
    (expanded r c).planarEulerMeasure = (original r c).planarEulerMeasure := by
  unfold PermutationSystem.planarEulerMeasure PermutationSystem.eulerPotential
  rw [componentCount, orbitCount_rotation, orbitCount_faces]
  simp only [Darts, Fintype.card_sum]
  set faces := orbitCount ((original r c).left * (original r c).right)
  set n := Fintype.card E
  omega

end SymPlGH.TwoSorted.ColumnCorners
