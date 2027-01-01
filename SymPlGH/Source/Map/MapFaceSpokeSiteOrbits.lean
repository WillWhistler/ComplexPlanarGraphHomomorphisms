module

public import SymPlGH.Source.Map.MapFaceSpokeExpansion
public import SymPlGH.Source.Map.MapParallelDoubled

/-!
# Site orbits after inserting black-corner spokes

Each site-side spoke flag is inserted immediately before its
old dart in forward rotation. The inserted flag changes no
original site orbit. The separate face-centre flags give one
new vertex orbit per old black face.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Permutation

variable {A : Type} (bit : A → Bool)

abbrev MapFaceSpokeSiteOrbits.Black := FaceDartOfColour bit true
open MapFaceSpokeSiteOrbits
abbrev SiteDarts := A ⊕ Black bit

def insertCorner : SiteDarts bit → SiteDarts bit
  | .inl d => if dark : bit d = true then .inr ⟨d,dark⟩ else .inl d
  | .inr d => .inl d.val

theorem insertCorner_involutive : Function.Involutive (insertCorner bit) := by
  rintro (d | d)
  · by_cases dark : bit d = true <;> simp [insertCorner,dark]
  · simp [insertCorner,d.property]

/-- On the old sites insert each spoke immediately before its
own black dart, keeping all original positions in order. -/
def siteSpokeTurn (rotate : Equiv.Perm A) : Equiv.Perm (SiteDarts bit) :=
  (rotate.sumCongr (Equiv.refl _)).trans
    { toFun := insertCorner bit
      invFun := insertCorner bit
      left_inv := insertCorner_involutive bit
      right_inv := insertCorner_involutive bit }

/-- The site spoke turn sends an old dart to its rotation, entering the new dart when the rotation
    is black. -/
theorem siteSpokeTurn_old (rotate : Equiv.Perm A) (d : A) :
    siteSpokeTurn bit rotate (.inl d) =
      if dark : bit (rotate d) = true then .inr ⟨rotate d,dark⟩ else .inl (rotate d) := rfl

/-- The site spoke turn sends a new dart back to its old dart. -/
theorem siteSpokeTurn_new (rotate : Equiv.Perm A) (d : Black bit) :
    siteSpokeTurn bit rotate (.inr d) = .inl d.val := rfl

def stripSiteDart : SiteDarts bit → A := Sum.elim id Subtype.val

variable (rotate : Equiv.Perm A) [Finite A]

theorem siteSpokeTurn_strip {x y : SiteDarts bit} (same : (siteSpokeTurn bit rotate).SameCycle x y) :
    rotate.SameCycle (stripSiteDart bit x) (stripSiteDart bit y) := by
  apply (eqvGen_orbitStep_iff_sameCycle rotate _ _).mp
  apply eqvGen_map_of_rel (stripSiteDart bit) (sourceRelation := OrbitStep (siteSpokeTurn bit rotate))
    (targetRelation := OrbitStep rotate) _ ((eqvGen_orbitStep_iff_sameCycle _ _ _).mpr same)
  intro first last line
  change siteSpokeTurn bit rotate first = last at line
  subst last
  rcases first with d | d
  · rw [siteSpokeTurn_old]
    split
    · exact Relation.EqvGen.rel _ _ rfl
    · exact Relation.EqvGen.rel _ _ rfl
  · exact Relation.EqvGen.refl _

theorem siteSpokeTurn_lift {x y : A} (same : rotate.SameCycle x y) :
    (siteSpokeTurn bit rotate).SameCycle (.inl x) (.inl y) := by
  apply (eqvGen_orbitStep_iff_sameCycle (siteSpokeTurn bit rotate) _ _).mp
  apply eqvGen_map_of_rel Sum.inl (sourceRelation := OrbitStep rotate)
    (targetRelation := OrbitStep (siteSpokeTurn bit rotate)) _ ((eqvGen_orbitStep_iff_sameCycle _ _ _).mpr same)
  intro first last line
  change rotate first = last at line
  subst last
  by_cases dark : bit (rotate first) = true
  · refine Relation.EqvGen.trans _ (.inr ⟨rotate first,dark⟩) _ (Relation.EqvGen.rel _ _ ?_)
      (Relation.EqvGen.rel _ _ (siteSpokeTurn_new bit rotate ⟨rotate first,dark⟩))
    change siteSpokeTurn bit rotate (.inl first) = _
    rw [siteSpokeTurn_old,dite_eq_left dark]
  · apply Relation.EqvGen.rel
    change siteSpokeTurn bit rotate (.inl first) = _
    rw [siteSpokeTurn_old,dite_eq_right dark]

/-- Forget the inserted flag when identifying its original site. -/
def siteSpokeOrbitEquiv : OrbitQuotient (siteSpokeTurn bit rotate) ≃ OrbitQuotient rotate where
  toFun := Quotient.lift (fun x => ⟦stripSiteDart bit x⟧)
    (fun _ _ same => Quotient.sound (siteSpokeTurn_strip bit rotate same))
  invFun := Quotient.lift (fun d => ⟦Sum.inl d⟧)
    (fun _ _ same => Quotient.sound (siteSpokeTurn_lift bit rotate same))
  left_inv orbit := by
    refine Quotient.inductionOn orbit fun x => ?_
    rcases x with d | d
    · rfl
    · apply Quotient.sound
      exact ((eqvGen_orbitStep_iff_sameCycle (siteSpokeTurn bit rotate) _ _).mp
        (Relation.EqvGen.rel _ _ (siteSpokeTurn_new bit rotate d))).symm
  right_inv orbit := Quotient.inductionOn orbit fun _ => rfl

omit [Finite A] in
/-- Separate site-side and centre-side spoke flags without changing
their names. -/
def faceSpokeVertexChart : SiteDarts bit ⊕ Black bit ≃ FaceSpokeDart bit where
  toFun
    | .inl (.inl d) => .inl d
    | .inl (.inr d) => .inr (d,false)
    | .inr d => .inr (d,true)
  invFun
    | .inl d => .inl (.inl d)
    | .inr (d,false) => .inl (.inr d)
    | .inr (d,true) => .inr d
  left_inv := by rintro ((d | d) | d) <;> rfl
  right_inv := by
    rintro (d | ⟨d,b⟩)
    · rfl
    · cases b <;> rfl

variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d) (pair : Equiv.Perm A)

omit [Finite A] in
/-- The actual rotation consists of the unchanged site cycles
with inserted spokes, and the reversed old black face turns. -/
theorem faceSpokeVertexChart_rotation
    (involutive : Function.Involutive pair) (oldFace : face = pair.trans rotate)
    (d : SiteDarts bit ⊕ Black bit) :
    faceSpokeVertexChart bit
        (((siteSpokeTurn bit rotate).sumCongr (colouredFaceTurn bit face constant true).symm) d) =
      faceSpokeRotation bit face constant pair (faceSpokeVertexChart bit d) := by
  rcases d with (d | d) | d
  · change (faceSpokeVertexChart bit) (.inl (siteSpokeTurn bit rotate (.inl d))) =
      faceSpokeRotation bit face constant pair (.inl d)
    rw [faceSpokeRotation_atOld bit face constant pair rotate involutive oldFace,siteSpokeTurn_old]
    split <;> rfl
  · exact (faceSpokeRotation_afterSite bit face constant pair d).symm
  · exact (faceSpokeRotation_atCentre bit face constant pair d).symm

omit [Finite A] in
/-- The face spoke rotation has as many orbits as the old rotation plus the coloured face turn on
    black faces. -/
theorem faceSpokeRotation_orbitCount [Fintype A] [DecidableEq A]
    (involutive : Function.Involutive pair) (oldFace : face = pair.trans rotate) :
    orbitCount (faceSpokeRotation bit face constant pair) =
      orbitCount rotate + orbitCount (colouredFaceTurn bit face constant true) := by
  rw [← orbitCount_conj_equiv (faceSpokeVertexChart bit)
    (faceSpokeVertexChart_rotation bit rotate face constant pair involutive oldFace)]
  rw [orbitCount_sumCongr,orbitCount_eq_of_orbitQuotient_equiv (siteSpokeOrbitEquiv bit rotate),
    show (colouredFaceTurn bit face constant true).symm = (colouredFaceTurn bit face constant true)⁻¹ from rfl,
    orbitCount_inv]

end SymPlGH.Source
