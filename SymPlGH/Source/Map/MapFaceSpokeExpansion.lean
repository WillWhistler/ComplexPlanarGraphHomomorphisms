module

public import SymPlGH.Source.Map.MapPermutations
public import SymPlGH.Source.OrbitCountRotation
public import SymPlGH.Source.Permutation.PermutationOrbitProductIdentity

/-!
# Add one centre and its corner spokes in each black face

Every black dart gets a spoke with two ends. The old black face
is replaced by one triangle per old black edge-side. White face
walks retain their old darts. The rotation at an old site inserts
the spoke between the outgoing face dart and its preceding
rotation entry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

variable {A : Type} (bit : A → Bool)

/-- The darts whose face has colour `b`. -/
abbrev FaceDartOfColour (b : Bool) := {d : A // bit d = b}

/-- Old darts remain available. A new spoke has its site end
at `false` and its face-centre end at `true`. -/
abbrev FaceSpokeDart := A ⊕ (FaceDartOfColour bit true × Bool)

variable (face : Equiv.Perm A) (constant : ∀ d, bit (face d) = bit d)

/-- The original face successor at one fixed checkerboard bit. -/
def colouredFaceTurn (b : Bool) : Equiv.Perm (FaceDartOfColour bit b) where
  toFun d := ⟨face d.val,(constant d.val).trans d.property⟩
  invFun d := ⟨face.symm d.val,by rw [← constant (face.symm d.val),face.apply_symm_apply]; exact d.property⟩
  left_inv d := Subtype.ext (face.symm_apply_apply d.val)
  right_inv d := Subtype.ext (face.apply_symm_apply d.val)

def triangleTurn : Equiv.Perm (Fin 3) :=
  finRotate 3

private theorem triangleTurn_zero : triangleTurn 0 = 1 := by decide
private theorem triangleTurn_one : triangleTurn 1 = 2 := by decide
private theorem triangleTurn_two : triangleTurn 2 = 0 := by decide

/-- The three flags of a black-side triangle are the original
dart, the spoke at the next corner, and the old corner's
centre-side spoke flag. -/
def faceSpokeCycleChart :
    (FaceDartOfColour bit false ⊕ (FaceDartOfColour bit true × Fin 3)) ≃ FaceSpokeDart bit where
  toFun
    | .inl d => .inl d.val
    | .inr (d,i) => ![Sum.inl d.val,Sum.inr (colouredFaceTurn bit face constant true d,false),Sum.inr (d,true)] i
  invFun
    | .inl d =>
      if dark : bit d = true then .inr (⟨d,dark⟩,0) else .inl ⟨d,Bool.eq_false_of_not_eq_true dark⟩
    | .inr (d,false) => .inr ((colouredFaceTurn bit face constant true).symm d,1)
    | .inr (d,true) => .inr (d,2)
  left_inv := by
    rintro (d | ⟨d,i⟩)
    · simp [d.property]
    · fin_cases i <;> simp [d.property,Matrix.cons_val_zero,Matrix.cons_val_one]
  right_inv := by
    rintro (d | ⟨d,endSide⟩)
    · by_cases dark : bit d = true <;> simp [dark]
    · cases endSide <;> simp

/-- White cycles and the separate new black triangles, with their
actual original dart and spoke labels. -/
def faceSpokeTurn : Equiv.Perm (FaceSpokeDart bit) :=
  (faceSpokeCycleChart bit face constant).permCongr
    ((colouredFaceTurn bit face constant false).sumCongr (Equiv.prodCongr (Equiv.refl _) triangleTurn))

/-- The original white face still has the original next dart. -/
theorem faceSpokeTurn_white (d : A) (white : bit d = false) :
    faceSpokeTurn bit face constant (.inl d) = .inl (face d) := by
  simp [faceSpokeTurn, Equiv.permCongr_apply, faceSpokeCycleChart,white,colouredFaceTurn]

/-- The next flag after an original black dart enters the
spoke at its destination face corner. -/
theorem faceSpokeTurn_black (d : FaceDartOfColour bit true) :
    faceSpokeTurn bit face constant (.inl d.val) =
      .inr (colouredFaceTurn bit face constant true d,false) := by
  simp [faceSpokeTurn,Equiv.permCongr_apply,faceSpokeCycleChart,d.property,triangleTurn_zero]

/-- The face spoke turn at a site moves to the previous centre spoke. -/
theorem faceSpokeTurn_site (d : FaceDartOfColour bit true) :
    faceSpokeTurn bit face constant (.inr (d,false)) =
      .inr ((colouredFaceTurn bit face constant true).symm d,true) := by
  simp [faceSpokeTurn,Equiv.permCongr_apply,faceSpokeCycleChart,triangleTurn_one]

/-- The face spoke turn at a centre spoke returns to the original dart. -/
theorem faceSpokeTurn_centre (d : FaceDartOfColour bit true) :
    faceSpokeTurn bit face constant (.inr (d,true)) = .inl d.val := by
  simp [faceSpokeTurn,Equiv.permCongr_apply,faceSpokeCycleChart,triangleTurn_two]

open Permutation

/-- No white face changes its orbit. Every black dart accounts
for exactly one triangular face after the spokes are inserted. -/
theorem faceSpokeTurn_orbitCount [Fintype A] [DecidableEq A] :
    orbitCount (faceSpokeTurn bit face constant) =
      orbitCount (colouredFaceTurn bit face constant false) + Fintype.card (FaceDartOfColour bit true) := by
  let B := FaceDartOfColour bit true
  let triangles : Equiv.Perm (B × Fin 3) := Equiv.prodCongr (Equiv.refl B) triangleTurn
  have triangleCount : orbitCount triangles = Fintype.card B := by
    have turned := orbitCount_conj_equiv (first := triangles)
      (second := prodIdentity (β := B) triangleTurn) (Equiv.prodComm B (Fin 3)) (fun _ => rfl)
    rw [turned,orbitCount_prodCongr_one]
    simp [triangleTurn,orbitCount_finRotate]
  let c := faceSpokeCycleChart bit face constant
  let white := colouredFaceTurn bit face constant false
  have moved : orbitCount (white.sumCongr triangles) =
      orbitCount (faceSpokeTurn bit face constant) :=
    orbitCount_conj_equiv c (fun d => by
      change c ((white.sumCongr triangles) d) = c ((white.sumCongr triangles) (c.symm (c d)))
      rw [c.symm_apply_apply])
  rw [← moved,orbitCount_sumCongr,triangleCount]

variable (pair : Equiv.Perm A)

/-- Old edges retain the old pairing, and the new two flags
of each spoke are paired at that same old corner. -/
def faceSpokePair : Equiv.Perm (FaceSpokeDart bit) :=
  pair.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.swap false true))

/-- The face spoke pairing is an involution. -/
theorem faceSpokePair_involutive (involutive : Function.Involutive pair) :
    Function.Involutive (faceSpokePair bit pair) := by
  rintro (d | ⟨d,side⟩)
  · exact congrArg Sum.inl (involutive d)
  · cases side <;> simp [faceSpokePair]

/-- The face spoke pairing has no fixed points. -/
theorem faceSpokePair_fixedPointFree (fixed : ∀ d, pair d ≠ d) (d : FaceSpokeDart bit) :
    faceSpokePair bit pair d ≠ d := by
  rcases d with d | ⟨d,ends⟩
  · exact fun h => fixed d (Sum.inl.inj h)
  · cases ends <;> simp [faceSpokePair]

/-- Recover the vertex rotation from the spoke face successor
and the same involutive edge pairing. -/
def faceSpokeRotation : Equiv.Perm (FaceSpokeDart bit) :=
  (faceSpokePair bit pair).trans (faceSpokeTurn bit face constant)

/-- The face spoke rotation after pairing is the face spoke turn. -/
theorem faceSpokeRotation_faceTurn (involutive : Function.Involutive pair) (d : FaceSpokeDart bit) :
    faceSpokeRotation bit face constant pair (faceSpokePair bit pair d) =
      faceSpokeTurn bit face constant d :=
  congrArg (faceSpokeTurn bit face constant) (faceSpokePair_involutive bit pair involutive d)

/-- Inverse vertex order has the old corner dart followed by
its new site-side spoke flag. -/
theorem faceSpokeRotation_afterSite (d : FaceDartOfColour bit true) :
    faceSpokeRotation bit face constant pair (.inr (d,false)) = .inl d.val := by
  change faceSpokeTurn bit face constant (.inr (d,true)) = _
  exact faceSpokeTurn_centre bit face constant d

/-- Centre-side rotations follow the inverse original face
turn, as required by the original order of the face ports. -/
theorem faceSpokeRotation_atCentre (d : FaceDartOfColour bit true) :
    faceSpokeRotation bit face constant pair (.inr (d,true)) =
      .inr ((colouredFaceTurn bit face constant true).symm d,true) := by
  change faceSpokeTurn bit face constant (.inr (d,false)) = _
  exact faceSpokeTurn_site bit face constant d

/-- On each original rotation arrow the spoke is inserted exactly
at its black destination corner. No other site position moves. -/
theorem faceSpokeRotation_atOld (rot : Equiv.Perm A)
    (involutive : Function.Involutive pair) (oldFace : face = pair.trans rot) (d : A) :
    faceSpokeRotation bit face constant pair (.inl d) =
      if black : bit (rot d) = true then .inr (⟨rot d,black⟩,false) else .inl (rot d) := by
  have following : face (pair d) = rot d := by
    rw [oldFace]
    change rot (pair (pair d)) = rot d
    rw [involutive]
  change faceSpokeTurn bit face constant (.inl (pair d)) = _
  by_cases black : bit (rot d) = true
  · have source : bit (pair d) = true := by rw [← constant (pair d),following,black]
    rw [dite_eq_left black,faceSpokeTurn_black bit face constant ⟨pair d,source⟩]
    exact congrArg (fun s => Sum.inr (s,false)) (Subtype.ext following)
  · have source : bit (pair d) = false := by
      rw [← constant (pair d),following]
      exact Bool.eq_false_of_not_eq_true black
    rw [dite_eq_right black,faceSpokeTurn_white bit face constant (pair d) source,following]

end SymPlGH.Source
