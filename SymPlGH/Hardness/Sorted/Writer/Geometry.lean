module

public import SymPlGH.Hardness.Sorted.Writer.Code
public import SymPlGH.Source.DartExpansionSystem
public import SymPlGH.Source.DartExpansionComponents
public import SymPlGH.Source.Permutation.PermutationSelectedSubdivisionEuler
public import SymPlGH.Source.CombinatorialComponents
public import SymPlGH.Source.Map.MapGeneratedComponents
public import SymPlGH.Bridge.Challenge.ChallengeSystem
public import PlanarHom.PlanarityLRFacePermutation

/-!
# The Holant code of a plane graph is plane

Lemma 21.5: the graph writer is a plane construction. The code
`writerCode` is the subdivision, by right identity rows, of the trivalent
expansion of the rotation system of the graph (`DartExpansion.system`: every
vertex becomes the cycle of its darts in rotation order) in which every
interaction edge is subdivided once more by the two-port label vertex of its
graph edge (`Permutation.selectedSubdivision…`). Each of the three steps keeps
the faces (up to the new vertex faces of the expansion) and the components, so
the Euler equation of a componentwise plane rotation system gives the Euler
equation of the code (`writerCode_isPlane`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Writer

open SymPlGH.Statement SymPlGH.Source SymPlGH.Bridge
open SymPlGH.Source.Permutation
open PlanarHom.RadialPotts.Assembly PlanarHom.PlanarityLRRealization
open scoped Classical

variable {m : ℕ}

/-- The edge involution of the darts: `2e + 1` and `2e` are the two ends of `e`. -/
def stdMate (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  (dartIndexEquiv m).permCongr (reversePerm (Fin m))

/-- The standard mate of the source dart of an edge is its target dart. -/
@[simp] theorem stdMate_src (e : Fin m) : stdMate m (srcDart e) = dstDart e := by
  simp [stdMate, srcDart, dstDart, Equiv.permCongr_apply, reversePerm]

/-- The standard mate of the target dart of an edge is its source dart. -/
@[simp] theorem stdMate_dst (e : Fin m) : stdMate m (dstDart e) = srcDart e := by
  simp [stdMate, srcDart, dstDart, Equiv.permCongr_apply, reversePerm]

/-- Every dart is the source or the target dart of an edge. -/
theorem dart_cases (d : Fin (2 * m)) : (∃ e, d = srcDart e) ∨ ∃ e, d = dstDart e := by
  obtain ⟨⟨e, b⟩, rfl⟩ := (dartIndexEquiv m).surjective d
  cases b
  · exact Or.inr ⟨e, rfl⟩
  · exact Or.inl ⟨e, rfl⟩

/-- The standard mate is an involution. -/
theorem stdMate_involutive : Function.Involutive (stdMate m) := by
  intro d
  rcases dart_cases d with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp

/-- The interaction flags of the trivalent expansion. -/
def takeInter {n : ℕ} : DartExpansion.Flag n → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The inner selection is invariant under the edge pairing of the expansion. -/
theorem takeInter_stable (rot : Equiv.Perm (Fin (2 * m))) (d : DartExpansion.Flag (2 * m)) :
    takeInter ((DartExpansion.system rot (stdMate m) stdMate_involutive).right d) = takeInter d := by
  rcases d with d | d | d <;> rfl

variable (rot : Equiv.Perm (Fin (2 * m)))

/-- The expansion with its interaction edges subdivided: its points. -/
abbrev Pt (m : ℕ) := SubdividedDart (takeInter (n := 2 * m))

/-- Vertex rotation of the expansion with subdivided interaction edges. -/
def tLeft : Equiv.Perm (Pt m) :=
  selectedSubdivisionRotation takeInter
    (DartExpansion.system rot (stdMate m) stdMate_involutive).right (takeInter_stable rot)
    (DartExpansion.system rot (stdMate m) stdMate_involutive).left

/-- Edge pairing of the expansion with subdivided interaction edges. -/
def tRight : Equiv.Perm (Pt m) :=
  selectedSubdivisionMate takeInter
    (DartExpansion.system rot (stdMate m) stdMate_involutive).right (takeInter_stable rot)
    (DartExpansion.system rot (stdMate m) stdMate_involutive).right.left_inv

/-- The interaction flag of a selected point. -/
theorem selected_inter (s : SelectedDart (takeInter (n := 2 * m))) :
    ∃ d, s.val = DartExpansion.interaction d := by
  rcases s with ⟨d | d | d, h⟩
  · exact absurd h (by simp [takeInter])
  · exact ⟨d, rfl⟩
  · exact absurd h (by simp [takeInter])

/-- The new point of the interaction flag of `d`. -/
def newPt (d : Fin (2 * m)) : Pt m := .inr ⟨DartExpansion.interaction d, rfl⟩

/-- Holant edge of a point. -/
def edgeOf : Pt m → Fin (4 * (2 * m))
  | .inl (.inl d) => tailE d
  | .inl (.inr (.inl d)) => interE d
  | .inl (.inr (.inr d)) => headE d
  | .inr s => sideE (DartExpansion.sourceDart s.val)

/-- Point of a Holant edge. -/
def ptOf (x : Fin (4 * (2 * m))) : Pt m :=
  if h1 : x.val < 2 * m then .inl (.inl ⟨x.val, h1⟩)
  else if h2 : x.val < 4 * m then .inl (.inr (.inr ⟨x.val - 2 * m, by omega⟩))
  else if h3 : x.val < 6 * m then .inl (.inr (.inl ⟨x.val - 4 * m, by omega⟩))
  else newPt ⟨x.val - 6 * m, by omega⟩

/-- The point of a tail edge is its tail point. -/
theorem ptOf_tailE (d : Fin (2 * m)) : ptOf (tailE d) = .inl (.inl d) := by
  have h : (tailE d).val < 2 * m := d.isLt
  simp only [ptOf, h, dite_true]
  rfl

/-- The point of a head edge is its head point. -/
theorem ptOf_headE (d : Fin (2 * m)) : ptOf (headE d) = .inl (.inr (.inr d)) := by
  have h1 : ¬ (headE d).val < 2 * m := by simp [headE]
  have h2 : (headE d).val < 4 * m := by simp [headE]; omega
  simp only [ptOf, h1, h2, dite_true, dite_false]
  simp [headE]

/-- The point of an inner edge is its inner point. -/
theorem ptOf_interE (d : Fin (2 * m)) : ptOf (interE d) = .inl (.inr (.inl d)) := by
  have h1 : ¬ (interE d).val < 2 * m := by simp [interE]; omega
  have h2 : ¬ (interE d).val < 4 * m := by simp [interE]; omega
  have h3 : (interE d).val < 6 * m := by simp [interE]; omega
  simp only [ptOf, h1, h2, h3, dite_true, dite_false]
  simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, interE]; omega

/-- The point of a side edge is its new point. -/
theorem ptOf_sideE (d : Fin (2 * m)) : ptOf (sideE d) = newPt d := by
  have h1 : ¬ (sideE d).val < 2 * m := by simp [sideE]; omega
  have h2 : ¬ (sideE d).val < 4 * m := by simp [sideE]; omega
  have h3 : ¬ (sideE d).val < 6 * m := by simp [sideE]; omega
  simp only [ptOf, h1, h2, h3, dite_false]
  simp only [newPt]
  congr 3
  ext
  simp [sideE]; omega

/-- Holant edges are the points of the subdivided expansion. -/
def edgeEquiv : Pt m ≃ Fin (4 * (2 * m)) where
  toFun := edgeOf
  invFun := ptOf
  left_inv := by
    rintro ((d | d | d) | ⟨f, hf⟩)
    · exact ptOf_tailE d
    · exact ptOf_interE d
    · exact ptOf_headE d
    · obtain ⟨d, hd⟩ := selected_inter ⟨f, hf⟩
      simp only at hd
      subst hd
      exact ptOf_sideE d
  right_inv := by
    intro x
    have := x.isLt
    unfold ptOf
    split_ifs <;> simp [edgeOf, tailE, headE, interE, sideE, newPt, DartExpansion.sourceDart,
      DartExpansion.interaction, Fin.ext_iff] <;> omega

/-! ## The rotation of the code -/

variable (eqL idL : ℕ) (lab : Fin m → ℕ)

/-- The rotation of the code read from its ordered rows. -/
def codeRot : Equiv.Perm (Dart (writerCode eqL idL rot lab)) :=
  canonicalRotation _ (writerCode_left_count eqL idL rot lab) (writerCode_right_count eqL idL rot lab)

/-- The code rotation matches the rows of the written code. -/
theorem codeRot_matches : RotationMatches _ (codeRot rot eqL idL lab) :=
  canonicalRotation_matches _ _ _

/-- The code rotation moves along the ports of an equality row. -/
theorem codeRot_eqRow (d : Fin (2 * m)) (i : Fin 3) :
    codeRot rot eqL idL lab ((eqRow eqL rot d).ports.get ⟨i, by simp [eqRow]⟩, false) =
      ((eqRow eqL rot d).nextPort ⟨i, by simp [eqRow]⟩, false) :=
  (codeRot_matches rot eqL idL lab).1 _
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨d, rfl⟩)) _

/-- The code rotation moves along the ports of a label row. -/
theorem codeRot_labRow (e : Fin m) (i : Fin 2) :
    codeRot rot eqL idL lab ((labRow lab e).ports.get ⟨i, by have := i.isLt; simp [labRow]; omega⟩, false) =
      ((labRow lab e).nextPort ⟨i, by have := i.isLt; simp [labRow]; omega⟩, false) :=
  (codeRot_matches rot eqL idL lab).1 _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨e, rfl⟩)) _

/-- The code rotation moves along the ports of a rotation row. -/
theorem codeRot_rotRow (d : Fin (2 * m)) (i : Fin 2) :
    codeRot rot eqL idL lab ((rotRow (m := m) idL d).ports.get ⟨i, by have := i.isLt; simp [rotRow]; omega⟩, true) =
      ((rotRow (m := m) idL d).nextPort ⟨i, by have := i.isLt; simp [rotRow]; omega⟩, true) :=
  (codeRot_matches rot eqL idL lab).2 _
    (List.mem_append_left _ (List.mem_ofFn.mpr ⟨d, rfl⟩)) _

/-- The code rotation moves along the ports of an inner row. -/
theorem codeRot_intRow (d : Fin (2 * m)) (i : Fin 2) :
    codeRot rot eqL idL lab ((intRow (m := m) idL d).ports.get ⟨i, by have := i.isLt; simp [intRow]; omega⟩, true) =
      ((intRow (m := m) idL d).nextPort ⟨i, by have := i.isLt; simp [intRow]; omega⟩, true) :=
  (codeRot_matches rot eqL idL lab).2 _
    (List.mem_append_right _ (List.mem_ofFn.mpr ⟨d, rfl⟩)) _

/-- The code rotation sends the left end of a tail edge to its inner edge. -/
theorem codeRot_tail_left (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (tailE d, false) = (interE d, false) := by
  simpa [eqRow, Row.nextPort] using codeRot_eqRow rot eqL idL lab d 0

/-- The code rotation sends the left end of an inner edge to the head edge of the previous dart. -/
theorem codeRot_inter_left (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (interE d, false) = (headE (rot.symm d), false) := by
  simpa [eqRow, Row.nextPort] using codeRot_eqRow rot eqL idL lab d 1

/-- The code rotation sends the left end of a head edge to the tail edge of the next dart. -/
theorem codeRot_head_left (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (headE d, false) = (tailE (rot d), false) := by
  have h := codeRot_eqRow rot eqL idL lab (rot d) 2
  simp only [eqRow, Row.nextPort, Equiv.symm_apply_apply] at h
  simpa using h

/-- The code rotation sends the left end of a side edge to the side edge of the mate. -/
theorem codeRot_side_left (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (sideE d, false) = (sideE (stdMate m d), false) := by
  rcases dart_cases d with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · simpa [labRow, Row.nextPort] using codeRot_labRow rot eqL idL lab e 0
  · simpa [labRow, Row.nextPort] using codeRot_labRow rot eqL idL lab e 1

/-- The code rotation sends the right end of a tail edge to its head edge. -/
theorem codeRot_tail_right (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (tailE d, true) = (headE d, true) := by
  simpa [rotRow, Row.nextPort] using codeRot_rotRow rot eqL idL lab d 0

/-- The code rotation sends the right end of a head edge to its tail edge. -/
theorem codeRot_head_right (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (headE d, true) = (tailE d, true) := by
  simpa [rotRow, Row.nextPort] using codeRot_rotRow rot eqL idL lab d 1

/-- The code rotation sends the right end of an inner edge to its side edge. -/
theorem codeRot_inter_right (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (interE d, true) = (sideE d, true) := by
  simpa [intRow, Row.nextPort] using codeRot_intRow rot eqL idL lab d 0

/-- The code rotation sends the right end of a side edge to its inner edge. -/
theorem codeRot_side_right (d : Fin (2 * m)) :
    codeRot rot eqL idL lab (sideE d, true) = (interE d, true) := by
  simpa [intRow, Row.nextPort] using codeRot_intRow rot eqL idL lab d 1

/-! ## The code as a bipartite subdivision -/

/-- Darts of the code: the left and right ends of each Holant edge. -/
def codeDartEquiv : (Pt m ⊕ Pt m) ≃ Dart (writerCode eqL idL rot lab) :=
  (Equiv.sumCongr (edgeEquiv (m := m)) (edgeEquiv (m := m))).trans
    ((Equiv.boolProdEquivSum (Fin (4 * (2 * m)))).symm.trans
      (Equiv.prodComm Bool (Fin (4 * (2 * m)))))

/-- The dart equivalence sends a left point to the left end of its edge. -/
@[simp] theorem codeDartEquiv_inl (x : Pt m) :
    codeDartEquiv rot eqL idL lab (.inl x) = (edgeOf x, false) := rfl

/-- The dart equivalence sends a right point to the right end of its edge. -/
@[simp] theorem codeDartEquiv_inr (x : Pt m) :
    codeDartEquiv rot eqL idL lab (.inr x) = (edgeOf x, true) := rfl

/-- The bipartite subdivision of the expansion with subdivided interaction edges. -/
def bipSystem : PermutationSystem (Pt m ⊕ Pt m) :=
  BipartiteDegreeTwo.system (Equiv.refl (Pt m)) (tLeft rot) (tRight rot)

/-- The left map of the expansion commutes with the code rotation on left ends. -/
theorem tLeft_left_commutes (x : Pt m) :
    (edgeOf (tLeft rot x), false) = codeRot rot eqL idL lab (edgeOf x, false) := by
  rcases x with (d | d | d) | ⟨f, hf⟩
  · change (interE d, false) = codeRot rot eqL idL lab (tailE d, false)
    rw [codeRot_tail_left]
  · change (headE (rot.symm d), false) = codeRot rot eqL idL lab (interE d, false)
    rw [codeRot_inter_left]
  · change (tailE (rot d), false) = codeRot rot eqL idL lab (headE d, false)
    rw [codeRot_head_left]
  · obtain ⟨d, hd⟩ := selected_inter ⟨f, hf⟩
    simp only at hd
    subst hd
    change (sideE (stdMate m d), false) = codeRot rot eqL idL lab (sideE d, false)
    rw [codeRot_side_left]

/-- The right map of the expansion commutes with the code rotation on right ends. -/
theorem tRight_right_commutes (x : Pt m) :
    (edgeOf (tRight rot x), true) = codeRot rot eqL idL lab (edgeOf x, true) := by
  rcases x with (d | d | d) | ⟨f, hf⟩
  · change (headE d, true) = codeRot rot eqL idL lab (tailE d, true)
    rw [codeRot_tail_right]
  · change (sideE d, true) = codeRot rot eqL idL lab (interE d, true)
    rw [codeRot_inter_right]
  · change (tailE d, true) = codeRot rot eqL idL lab (headE d, true)
    rw [codeRot_head_right]
  · obtain ⟨d, hd⟩ := selected_inter ⟨f, hf⟩
    simp only at hd
    subst hd
    change (interE d, true) = codeRot rot eqL idL lab (sideE d, true)
    rw [codeRot_side_right]

/-- The code is the bipartite subdivision, numbered by its Holant edges. -/
def codeIsomorphism :
    PermutationSystem.Isomorphism (bipSystem rot)
      (rawPermutationSystem (writerCode eqL idL rot lab) (codeRot rot eqL idL lab)) where
  pointEquiv := codeDartEquiv rot eqL idL lab
  left_commutes := by
    rintro (x | x)
    · exact tLeft_left_commutes rot eqL idL lab x
    · exact tRight_right_commutes rot eqL idL lab x
  right_commutes := by
    rintro (x | x) <;> rfl

/-! ## Faces, components and the Euler equation -/

/-- The expansion of the rotation system. -/
abbrev expSystem : PermutationSystem (DartExpansion.Flag (2 * m)) :=
  DartExpansion.system rot (stdMate m) stdMate_involutive

/-- The written code has as many faces as the rotation and the face permutation of the graph
    together have orbits. -/
theorem writerCode_faceCount :
    orbitCount (writerCode eqL idL rot lab)
        (facePerm _ (codeRot rot eqL idL lab)) =
      Permutation.orbitCount rot + Permutation.orbitCount (rot * stdMate m) := by
  let iso := codeIsomorphism rot eqL idL lab
  have hface (point : Pt m ⊕ Pt m) :
      iso.pointEquiv (((bipSystem rot).left * (bipSystem rot).right) point) =
        ((rawPermutationSystem _ (codeRot rot eqL idL lab)).left *
          (rawPermutationSystem _ (codeRot rot eqL idL lab)).right) (iso.pointEquiv point) := by
    calc
      _ = iso.pointEquiv ((bipSystem rot).left ((bipSystem rot).right point)) := rfl
      _ = _ := iso.left_commutes _
      _ = _ := congrArg (rawPermutationSystem _ (codeRot rot eqL idL lab)).left
            (iso.right_commutes point)
  have hcomp : (BipartiteDegreeTwo.compressedSystem (Equiv.refl (Pt m)) (tLeft rot) (tRight rot)).left *
      (BipartiteDegreeTwo.compressedSystem (Equiv.refl (Pt m)) (tLeft rot) (tRight rot)).right =
        tLeft rot * tRight rot := by
    ext x; rfl
  calc
    orbitCount (writerCode eqL idL rot lab) (facePerm _ (codeRot rot eqL idL lab)) =
        Permutation.orbitCount (facePerm _ (codeRot rot eqL idL lab)) := rawOrbitCount_eq _ _
    _ = Permutation.orbitCount ((rawPermutationSystem _ (codeRot rot eqL idL lab)).left *
          (rawPermutationSystem _ (codeRot rot eqL idL lab)).right) := by
      congr 1
    _ = Permutation.orbitCount ((bipSystem rot).left * (bipSystem rot).right) :=
      (Permutation.orbitCount_conj_equiv iso.pointEquiv hface).symm
    _ = Permutation.orbitCount (tLeft rot * tRight rot) := by
      rw [← hcomp]
      exact BipartiteDegreeTwo.faceOrbitCount_eq _ _ _
    _ = Permutation.orbitCount ((expSystem rot).left * (expSystem rot).right) :=
      selectedSubdivision_faceCount _ _ _ _ _
    _ = _ := DartExpansion.face_orbitCount rot (stdMate m) stdMate_involutive

/-- The written code has as many components as the graph. -/
theorem writerCode_componentCount :
    componentCount (writerCode eqL idL rot lab) (codeRot rot eqL idL lab) =
      (DartExpansion.originalSystem rot (stdMate m)).componentCount := by
  let iso := codeIsomorphism rot eqL idL lab
  have hsub : (BipartiteDegreeTwo.compressedSystem (Equiv.refl (Pt m)) (tLeft rot) (tRight rot)) =
      eulerComponentSystem
        (selectedSubdivisionRotation takeInter (expSystem rot).right (takeInter_stable rot)
          (expSystem rot).left)
        (selectedSubdivisionMate takeInter (expSystem rot).right (takeInter_stable rot)
          (expSystem rot).right.left_inv) := by
    ext x <;> rfl
  calc
    componentCount (writerCode eqL idL rot lab) (codeRot rot eqL idL lab) =
        (rawPermutationSystem _ (codeRot rot eqL idL lab)).componentCount :=
      (rawPermutationSystem_componentCount _ _).symm
    _ = (bipSystem rot).componentCount := iso.componentCount_eq.symm
    _ = (BipartiteDegreeTwo.compressedSystem (Equiv.refl (Pt m)) (tLeft rot) (tRight rot)).componentCount :=
      BipartiteDegreeTwo.componentCount_eq _ _ _
    _ = (eulerComponentSystem (expSystem rot).left (expSystem rot).right).componentCount := by
      rw [hsub]
      unfold PermutationSystem.componentCount
      exact Nat.card_congr (selectedSubdivisionComponentEquiv _ _ _ _ _)
    _ = (expSystem rot).componentCount := rfl
    _ = _ := DartExpansion.componentCount_eq rot (stdMate m) stdMate_involutive

/-- The map of a rotation of the `2 m` darts. -/
def dartMap (rot : Equiv.Perm (Fin (2 * m))) : MapCode := ⟨2 * m, rot, stdMate m⟩

/-- The written code has `7 m` active vertices. -/
theorem writerCode_activeVertexCount :
    activeVertexCount (writerCode eqL idL rot lab) = 7 * m := by
  have h1 : ((List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab)).filter
      (fun row : Row (4 * (2 * m)) => !row.ports.isEmpty)) = List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab) := by
    apply List.filter_eq_self.mpr
    intro row hrow
    rcases List.mem_append.mp hrow with h | h <;> obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h <;> rfl
  have h2 : ((List.ofFn (rotRow (m := m) idL) ++ List.ofFn (intRow idL)).filter
      (fun row : Row (4 * (2 * m)) => !row.ports.isEmpty)) = List.ofFn (rotRow (m := m) idL) ++ List.ofFn (intRow idL) := by
    apply List.filter_eq_self.mpr
    intro row hrow
    rcases List.mem_append.mp hrow with h | h <;> obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h <;> rfl
  change ((List.ofFn (eqRow eqL rot) ++ List.ofFn (labRow lab)).filter
      (fun row : Row (4 * (2 * m)) => !row.ports.isEmpty)).length +
    ((List.ofFn (rotRow (m := m) idL) ++ List.ofFn (intRow idL)).filter
      (fun row : Row (4 * (2 * m)) => !row.ports.isEmpty)).length = _
  rw [h1, h2]
  simp
  omega

/-- **The graph writer is plane** (Lemma 21.5): a componentwise plane
rotation system of the graph gives a plane Holant code. -/
theorem writerCode_isPlane (hplanar : (dartMap rot).IsPlanar) :
    (writerCode eqL idL rot lab).IsPlane := by
  have hwf := hplanar.1
  have hrotP : (dartMap rot).rotationPermutation hwf = rot := Equiv.ext fun _ => rfl
  have hpairP : (dartMap rot).pairingPermutation hwf = stdMate m := Equiv.ext fun _ => rfl
  have hV : (dartMap rot).vertexCount = Permutation.orbitCount rot := by
    rw [MapCode.vertexCount_eq_orbitCount _ hwf]
    exact Permutation.orbitCount_conj_equiv (Equiv.refl _) (fun _ => rfl)
  have hF : (dartMap rot).faceCount = Permutation.orbitCount (rot * stdMate m) := by
    rw [MapCode.faceCount_eq_orbitCount _ hwf]
    congr 1
    ext x; rfl
  have hC : (dartMap rot).componentCount =
      (DartExpansion.originalSystem rot (stdMate m)).componentCount := by
    rw [← MapCode.componentPermutationSystem_componentCount _ hwf]
    congr 1
    exact PermutationSystem.ext hrotP hpairP
  have hE : (dartMap rot).edgeCount = m := by
    simp [dartMap, MapCode.edgeCount]
  have heuler := hplanar.2
  simp only [MapCode.eulerCharacteristic, hV, hF, hC, hE] at heuler
  refine ⟨codeRot rot eqL idL lab, codeRot_matches rot eqL idL lab, ?_⟩
  rw [writerCode_activeVertexCount, writerCode_faceCount, writerCode_componentCount]
  change ((7 * m : ℕ) : ℤ) - ((4 * (2 * m) : ℕ) : ℤ) + _ = _
  push_cast at heuler ⊢
  omega

end SymPlGH.Hardness.Sorted.Writer
