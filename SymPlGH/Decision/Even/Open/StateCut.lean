module

public import SymPlGH.Decision.Even.Open.StateInv
public import SymPlGH.Decision.Even.Open.RecordsInv

/-!
# States on the surviving darts of a cut

Theorem 42.1 and Section 14: after a move of the open reduction the state lives on the
surviving darts of the cut (`OpenCut`), with the reduced map and colouring, new records, and decorations read at the
original addresses of the darts (`OState.onCut`). This file collects what such a state inherits:

* its decorations are those of `D` read through the cut (`OState.onCut_deco`), so its readings and its value are those
  of the frame moved back into `D` (`OState.onCut_reading`, `OState.onCut_value`);
* a corner is black exactly when its original corner was (`OState.onCut_black`): colours alternate around every
  vertex before and after the cut;
* the record invariant is kept when the lists are rotated and reordered (`RecInv.of_rotations`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ### Records up to rotation and order -/

omit [Fintype D] [DecidableEq D] in
/-- **The records stay records when their lists are rotated and reordered**: every new vertex list a rotation of an
old one with a black root corner, every new face list a rotation of an old one of its family, and the darts of the
new families a permutation of the old ones. -/
theorem RecInv.of_rotations {S : PermutationSystem D} {C : S.CheckerboardColouring}
    {verts verts' : List (D × List D)} {blacks whites outers blacks' whites' outers' : List (List D)}
    (R : RecInv S C verts blacks whites outers)
    (vrot : ∀ v' ∈ verts', ∃ v ∈ verts, ∃ k, v'.1 :: v'.2 = (v.1 :: v.2).rotate k)
    (vroot : ∀ v' ∈ verts', C.faceColour (S.left v'.1) = true)
    (brot : ∀ L' ∈ blacks', ∃ L ∈ blacks, ∃ k, L' = L.rotate k)
    (wrot : ∀ L' ∈ whites', ∃ L ∈ whites, ∃ k, L' = L.rotate k)
    (orot : ∀ L' ∈ outers', ∃ L ∈ outers, ∃ k, L' = L.rotate k)
    (vp : (verts'.flatMap fun v => v.1 :: v.2).Perm (verts.flatMap fun v => v.1 :: v.2))
    (fp : (blacks' ++ whites' ++ outers').flatten.Perm (blacks ++ whites ++ outers).flatten) :
    RecInv S C verts' blacks' whites' outers' where
  vertCycle v' hv' := by
    obtain ⟨v, hv, k, e⟩ := vrot v' hv'
    rw [e]
    exact (R.vertCycle v hv).rotate k
  rootBlack := vroot
  blackCycle L' hL' := by
    obtain ⟨L, hL, k, rfl⟩ := brot L' hL'
    exact ⟨(R.blackCycle L hL).1.rotate k, fun x hx => (R.blackCycle L hL).2 x (List.mem_rotate.mp hx)⟩
  whiteCycle L' hL' := by
    obtain ⟨L, hL, k, rfl⟩ := wrot L' hL'
    exact ⟨(R.whiteCycle L hL).1.rotate k, fun x hx => (R.whiteCycle L hL).2 x (List.mem_rotate.mp hx)⟩
  outerCycle L' hL' := by
    obtain ⟨L, hL, k, rfl⟩ := orot L' hL'
    exact ⟨(R.outerCycle L hL).1.rotate k, fun x hx => (R.outerCycle L hL).2 x (List.mem_rotate.mp hx)⟩
  vertNodup := vp.nodup_iff.mpr R.vertNodup
  vertCover d := vp.mem_iff.mpr (R.vertCover d)
  faceNodup := fp.nodup_iff.mpr R.faceNodup
  face_cover d := fp.mem_iff.mpr (R.face_cover d)

omit [Fintype D] [DecidableEq D] in
/-- Rotating every list of a family permutes the darts of the family. -/
theorem flatten_map_rotate_perm (Ls : List (List D)) (k : List D → ℕ) :
    (Ls.map fun L => L.rotate (k L)).flatten.Perm Ls.flatten := by
  induction Ls with
  | nil => simp
  | cons L Ls ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (List.rotate_perm L _).append ih

/-! ### The state on a cut -/

/-- **The data of a state on the surviving darts of a cut**: the new records, the decorations of the darts read at
their original addresses (`dc`), the letters of the legs, the summed legs and the summed corner names. -/
structure CutData (D E : Type) where
  verts : List (VRec E)
  blacks : List (List E)
  whites : List (WRec E)
  pieces : List (Piece E)
  outerMap : List ℕ → ℂ
  dc : Deco D
  ltr : ℕ → Letter
  legs : List ℕ
  corners : List ℕ

namespace OState

/-- **The state on the surviving darts of a cut**: the map and colouring of the cut, the new records, and the corner
names, white corner contents and fringes of each dart read at its original address. -/
def onCut (st : OState D) (K : OpenCut st.S st.C) (cd : CutData D K.Dart) : OState K.Dart where
  S := K.map
  C := K.colouring
  verts := cd.verts
  blacks := cd.blacks
  whites := cd.whites
  pieces := cd.pieces
  outerMap := cd.outerMap
  cname := cd.dc.cname ∘ K.flag
  seg := cd.dc.seg ∘ K.flag
  fringes := cd.dc.fringes ∘ K.flag
  ltr := cd.ltr
  legs := cd.legs
  corners := cd.corners

variable (st : OState D) (K : OpenCut st.S st.C) (cd : CutData D K.Dart)

/-- The decorations of the state on a cut are those of `D` read through the cut. -/
theorem onCut_deco : (st.onCut K cd).deco = cd.dc.comap K.flag K.map.right K.colouring.shore := rfl

/-- **A corner after the cut is black exactly when its original corner was**: the colours of the faces alternate
around every vertex in both maps. -/
theorem onCut_black (e : K.Dart) : (st.onCut K cd).black e = st.black (K.flag e) := by
  change K.colouring.faceColour (K.map.left e) = st.C.faceColour (st.S.left (K.flag e))
  rw [K.colouring.colour_at_next_vertex, K.faceColour, st.C.colour_at_next_vertex]

/-- The contents of a corner after the cut, read at its original address. -/
theorem onCut_cornerItems (e : K.Dart) :
    (st.onCut K cd).cornerItems e =
      if st.black (K.flag e) then [Sum.inr (cd.dc.cname (K.flag e))] else cd.dc.seg (K.flag e) := by
  simp only [cornerItems, onCut_black]
  rfl

/-- The pairing after the cut read at the original addresses. -/
theorem onCut_mate (hr : cd.dc.right = st.S.right) (e : K.Dart) :
    K.flag (K.map.right e) = cd.dc.right (K.flag e) := by
  rw [hr]
  exact K.mate e

/-- **The reading of a white face after the cut** is the reading of its darts at their original addresses. -/
theorem onCut_reading (hr : cd.dc.right = st.S.right) (L : List K.Dart) :
    (st.onCut K cd).deco.reading L = cd.dc.reading (L.map K.flag) :=
  Deco.comap_reading cd.dc K.flag (st.onCut_mate K cd hr) L

/-- The reading of a piece after the cut. -/
theorem onCut_pieceReading (hr : cd.dc.right = st.S.right) (P : Piece K.Dart) :
    (st.onCut K cd).deco.pieceReading P = cd.dc.pieceReading (P.map K.flag) :=
  Deco.comap_pieceReading cd.dc K.flag (st.onCut_mate K cd hr) P

/-- **The frame of the state on a cut, moved back into `D`.** -/
def frameD : Frame D := (st.onCut K cd).frame.withDarts cd.dc K.flag

/-- **The value of the state on a cut** is the value of its frame moved back into `D`. -/
theorem onCut_value (Kt : OpenKit) (hr : cd.dc.right = st.S.right) (hs : cd.dc.shore = st.C.shore)
    (m₁ m₂ : ℕ) : (st.onCut K cd).value Kt m₁ m₂ = (st.frameD K cd).value Kt m₁ m₂ :=
  Frame.value_withDarts Kt _ cd.dc K.flag (st.onCut_deco K cd) (st.onCut_mate K cd hr)
    (fun e => by rw [hs]; exact K.shore e) m₁ m₂

end OState

end SymPlGH.Decision.Even.Open
