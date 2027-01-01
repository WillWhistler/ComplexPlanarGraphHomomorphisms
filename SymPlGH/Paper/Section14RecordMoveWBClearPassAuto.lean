module

public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPassDenotes
public import SymPlGH.Paper.Section14RecordMoveWBClearSpotEntries
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapCount

/-!
# The pass of a deleted corner at a two-dart face, either listing (proof of Theorem 14.10, `Clearing`)

The face of the dart `i` (`Record.diskIdx`) has the two darts `a = R (L k)` and `b = L (L k)`. When it is listed from
`a` the pass is the plain one (`Record.passRec`), and otherwise the wrapped one (`Record.wrapPassRec`): either way the
record after it describes the canonical cleaned state after the pass of `k`, with the same enumeration of the darts,
keeps the invariants between the stages and the sound forms, and lists that face `a, b` (`passAuto_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

/-- The index of the face of the dart `i`. -/
def diskIdx (r : Record) (i : ℕ) : ℕ := r.faces.findIdx fun f => decide (i ∈ f.1)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The pass of the corner `k` at the face of `i`**: the plain pass when that face is listed from `a`, the wrapped
one otherwise. -/
def passAuto (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (r : Record) (k i : ℕ) : Record :=
  if (r.faceGet (r.diskIdx i)).1.head? = some (r.passA k) then r.passRec k else r.wrapPassRec k (r.diskIdx i) ops

end Record

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

theorem faces_passRec_faceGet {r : Record} {k : ℕ} (h : r.passFz k ≠ []) (fi : ℕ) (hfi : fi < r.faces.length) :
    ((r.passRec k).faceGet fi).1 = (r.faceGet fi).1 := by
  rw [faceGet_eq hfi, faceGet_eq (by rw [passRec_faces h]; simpa using hfi)]
  simp [passRec_faces h]

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}

/-- **The pass at the face of `i`, either listing**: the record after it describes the canonical cleaned state after
the pass, with the same enumeration of the darts, keeps the invariants between the stages and the sound forms, and
lists the face of `i` from `a`. -/
theorem passAuto_next
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀]) {pre post : List (VRec Dt)}
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hw : intervalWord Kt (s.fringes (s.S.left k)) ≠ []) (hbk : s.S.left (s.S.left k) ≠ k)
    -- the place of the pass, read off the canonical state
    (hb : (s.canon Kt).black k = true) (hne : (s.canon Kt).S.right k ≠ (s.canon Kt).S.left k)
    (hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs)
    (hwc : intervalWord Kt ((s.canon Kt).fringes ((s.canon Kt).S.left k)) ≠ []) {v : VRec Dt}
    (hv : v ∈ (s.canon Kt).verts) (hl : (s.canon Kt).cname k ∈ v.tree.leaves)
    -- the face of `i`
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (r.passAuto ops (e k).val i).graph.count), (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K (r.passAuto ops (e k).val i) nm' e'
        (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) ∧
      StageInv K letters (r.passAuto ops (e k).val i) ∧ (r.passAuto ops (e k).val i).FormsSound K Kt ∧
      ((r.passAuto ops (e k).val i).faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∧
      r.PassCost (r.passAuto ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hab : r.passA (e k).val ≠ r.passB (e k).val := by
    intro h
    have hnd := face_nodup hS (faceGet_mem hfi)
    rcases hdisk with h' | h' <;> rw [h', h] at hnd <;> simp at hnd
  by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
  · -- the plain pass
    have hdl : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] := by
      rcases hdisk with h' | h'
      · exact h'
      · rw [h'] at hlin; simp at hlin; exact absurd hlin.symm hab
    have hspot := passSpot_of_state hD hu hS hb hne hfrc hwc hv hl
      ⟨_, faceGet_mem hfi, [], [], by rw [hdl]; rfl⟩
    have P := PassAt.of_canon hD hS inv hsup hp dat hfr hw hspot
    have hD₂ := P.canon_next hK laws inv hsup hp dat hfr hbk
    obtain ⟨hS₂, hF₂⟩ := passRec_stageInv_of_spot hS hF hspot hK hdim PL M
    have he : r.passAuto ops (e k).val i = r.passRec (e k).val := by
      simp only [Record.passAuto, hlin, ite_true]
    rw [he]
    exact ⟨P.nm', P.e', fun x => rfl, hD₂, hS₂, hF₂,
      by rw [faces_passRec_faceGet hspot.fz_ne _ hfi, hdl], passRec_cost hS hspot⟩
  · -- the wrapped pass
    have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
      rcases hdisk with h' | h'
      · rw [h'] at hlin; simp at hlin
      · rw [h']; rfl
    obtain ⟨-, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
    have hD₁ := relistPlain_denotesE hS hK hfi hj hD
    have hS₁ := relistPlain_stageInv hS hK hfi hj
    have hspot := passSpot_of_state hD₁ hu hS₁ hb hne hfrc hwc hv hl (wrap_face_a hS hfi hdw)
    obtain ⟨nm', e', he', hD', hS', hF'⟩ :=
      wrapPass_next ops hrot hdim PL M hbank hD hS hF hK laws inv hsup hp dat hfr hw hbk hfi hdw hk hspot
    have he : r.passAuto ops (e k).val i = r.wrapPassRec (e k).val (r.diskIdx i) ops := by
      simp only [Record.passAuto, hlin, ite_false]
    rw [he]
    refine ⟨nm', e', he', hD', hS', hF', ?_, wrapPassRec_cost ops hS hK hfi hdw hspot⟩
    have hfi₁ : r.diskIdx i < (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces.length := by
      rw [relistPlain_faces, List.length_set]; exact hfi
    show (((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passRec (e k).val).faceGet (r.diskIdx i)).1 = _
    have h1 := faces_passRec_faceGet hspot.fz_ne _ hfi₁
    refine h1.trans ?_
    rw [faceGet_eq hfi₁]
    simp only [relistPlain_faces, List.getElem_set_self]
    exact (wrap_front hS hfi hdw r.exprs.length).1

end SymPlGH.Paper.Section14Record
