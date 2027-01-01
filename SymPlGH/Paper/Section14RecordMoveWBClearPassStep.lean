module

public import SymPlGH.Paper.Section14RecordMoveWBClearRec
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistCount
public import SymPlGH.Paper.Section14RecordMoveWBClearEmptyPass

/-!
# One pass of the clearing of a white bigon, empty or not (proof of Theorem 14.10, `Clearing`)

The pass of the deleted corner `k` at the face of `i` on records, with an empty stretch left out
(`Record.wbPassFirst`) or with the face then listed from `a` (`Record.wbPassLast`): the record after it describes the
canonical cleaned state after the pass of `k`, with the same enumeration of the darts, keeps the invariants between
the stages, the sound forms, the pieces of its hanging trees, its dart code, the number of its faces and the place of
the face of `i`; after a nonempty pass, and after the last pass in every case, the face of `i` is listed from `a`
(`wbPassFirst_next`, `wbPassLast_next`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-! ## The place of the face of `i` -/

/-- The first place where a test holds is read off the answers to the test. -/
theorem findIdx_eq_of_map {α β : Type} {p : α → Bool} {q : β → Bool} :
    ∀ {l : List α} {l' : List β}, l.map p = l'.map q → l.findIdx p = l'.findIdx q
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.findIdx_cons, h.1, findIdx_eq_of_map h.2]

/-- The faces hold the dart `i` at the same places. -/
def Record.dartsAt (r : Record) (i : ℕ) : List Bool := r.faces.map fun f => decide (i ∈ f.1)

theorem diskIdx_eq_of_dartsAt {r r' : Record} {i : ℕ} (h : r'.dartsAt i = r.dartsAt i) :
    r'.diskIdx i = r.diskIdx i := findIdx_eq_of_map h

theorem length_eq_of_dartsAt {r r' : Record} {i : ℕ} (h : r'.dartsAt i = r.dartsAt i) :
    r'.faces.length = r.faces.length := by
  have := congrArg List.length h
  simpa [Record.dartsAt] using this

theorem dartsAt_passRec (r : Record) (k i : ℕ) : (r.passRec k).dartsAt i = r.dartsAt i := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]
  · unfold Record.dartsAt
    rw [passRec_faces h, List.map_map]
    rfl

theorem dartsAt_set_rotate (r : Record) {fi : ℕ} (hfi : fi < r.faces.length) (j n : ℕ) (i : ℕ) :
    ((r.faces.set fi (r.relistFace fi j n)).map fun f => decide (i ∈ f.1)) = r.dartsAt i := by
  unfold Record.dartsAt
  rw [List.map_set]
  have e : decide (i ∈ (r.relistFace fi j n).1) = (r.faces.map fun f => decide (i ∈ f.1))[fi]'(by simpa using hfi) := by
    simp only [Record.relistFace, List.mem_rotate, List.getElem_map]
    rw [faceGet_eq hfi]
  rw [e, List.set_getElem_self]

theorem dartsAt_relistPlain (r : Record) {fi : ℕ} (hfi : fi < r.faces.length) (j i : ℕ) :
    (r.relistPlain fi j).dartsAt i = r.dartsAt i := dartsAt_set_rotate r hfi j _ i

section Ops

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

theorem dartsAt_passAuto (r : Record) (k i : ℕ) (hfi : r.diskIdx i < r.faces.length) (x : ℕ) :
    (r.passAuto ops k i).dartsAt x = r.dartsAt x := by
  unfold Record.passAuto
  split
  · exact dartsAt_passRec r k x
  · show ((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passRec k).dartsAt x = _
    rw [dartsAt_passRec, dartsAt_relistPlain r hfi]

theorem dartsAt_relistAuto (r : Record) {fi : ℕ} (hfi : fi < r.faces.length) (j x : ℕ) :
    (r.relistAuto ops fi j).dartsAt x = r.dartsAt x := by
  unfold Record.relistAuto
  split
  · exact dartsAt_set_rotate r hfi j _ x
  · exact dartsAt_set_rotate r hfi j _ x

theorem graph_passRec (r : Record) (k : ℕ) : (r.passRec k).graph = r.graph := by
  by_cases h : r.passFz k = []
  · rw [passRec_of_eq r k h]
  · rw [passRec_of_ne r k h]

theorem graph_passAuto (r : Record) (k i : ℕ) : (r.passAuto ops k i).graph = r.graph := by
  unfold Record.passAuto
  split
  · exact graph_passRec r k
  · exact graph_passRec (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))) k

theorem graph_relistAuto (r : Record) (fi j : ℕ) : (r.relistAuto ops fi j).graph = r.graph := by
  unfold Record.relistAuto
  split <;> rfl

/-- The face `fi` after the relisting is the relisted face. -/
theorem faceGet_relistAuto (r : Record) {fi : ℕ} (hfi : fi < r.faces.length) (j : ℕ) :
    ((r.relistAuto ops fi j).faceGet fi).1 = (r.faceGet fi).1.rotate j := by
  have key : ∀ n, ((r.faces.set fi (r.relistFace fi j n)).getD fi ([], [], 0)).1 = (r.faceGet fi).1.rotate j := by
    intro n
    rw [List.getD_eq_getElem _ _ (by simpa using hfi), List.getElem_set_self]
    rfl
  unfold Record.relistAuto
  split
  · exact key _
  · exact key _

end Ops

/-! ## One pass -/

section Step

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ} {pre post : List (VRec Dt)} {ds₀ : List Dt}

/-- **One pass at the face of `i`, an empty stretch left out.** -/
theorem wbPassFirst_next (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hbk : s.S.left (s.S.left k) ≠ k)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (r.wbPassFirst ops (e k).val i).graph.count), (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K (r.wbPassFirst ops (e k).val i) nm' e'
        (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) ∧
      StageInv K letters (r.wbPassFirst ops (e k).val i) ∧ (r.wbPassFirst ops (e k).val i).FormsSound K Kt ∧
      (r.wbPassFirst ops (e k).val i).StretchPieces ∧ (r.wbPassFirst ops (e k).val i).graph = r.graph ∧
      (∀ x, (r.wbPassFirst ops (e k).val i).dartsAt x = r.dartsAt x) ∧
      (r.passFz (e k).val ≠ [] →
        ((r.wbPassFirst ops (e k).val i).faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val]) ∧
      (r.passFz (e k).val = [] → r.wbPassFirst ops (e k).val i = r) ∧
      r.PassCost (r.wbPassFirst ops (e k).val i) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  by_cases hz : r.passFz (e k).val = []
  · have he : r.wbPassFirst ops (e k).val i = r := if_pos hz
    rw [he]
    have hnil : s.fringes (s.S.left k) = [] := by
      rw [← hcf]; exact fringes_nil_of_passFz hD hz
    exact ⟨nm, e, fun _ => rfl, canon_emptyPass hD laws inv hsup hp dat hfr hnil, hS, hF, hP, rfl,
      fun _ => rfl, fun h => absurd hz h, fun _ => rfl, r.passCost_refl⟩
  · have he : r.wbPassFirst ops (e k).val i = r.passAuto ops (e k).val i := if_neg hz
    rw [he]
    have hwc := intervalWord_ne_of_passFz hD hu hS hP hz
    have hw : intervalWord Kt (s.fringes (s.S.left k)) ≠ [] := by rw [← hcf]; exact hwc
    have hkm := inv.cname_mark k dat.black
    have hv : (⟨r₀, ds, T.stripMarks.gclean⟩ : VRec Dt) ∈ (s.canon Kt).verts := by
      rw [canon_verts_pass (Kt := Kt) dat]; exact List.mem_append_right _ List.mem_cons_self
    have hl : (s.canon Kt).cname k ∈ (T.stripMarks.gclean).leaves := by
      have hl := dat.leaf_k (inv.passNorm k)
      change s.cname k ∈ T.leaves at hl
      show s.cname k ∈ _
      rw [CTree.leaves_gclean]
      exact CTree.mem_leaves_stripMarks_of_ne hkm.1 hkm.2 hl
    have hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
        f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs := fun f hf => by
      obtain ⟨-, h₁, h₂, -⟩ := hu.fringe_ok _ f hf
      exact ⟨h₁, h₂⟩
    obtain ⟨nm', e', he', hD', hS', hF', hl', hc'⟩ := passAuto_next ops hrot hdim PL M hbank hD hS hF hK laws inv
      hsup hp dat hfr hw hbk dat.black (dat.a_ne_b (inv.passNorm k)) hfrc hwc hv hl i hfi hdisk hk
    exact ⟨nm', e', he', hD', hS', hF', passAuto_stretchPieces ops _ _ hP, graph_passAuto ops r _ i,
      dartsAt_passAuto ops r _ i hfi, fun _ => hl', fun h => absurd h hz, hc'⟩

/-- **The last pass at the face of `i`**: the face of `i` is then listed from `a` in every case. -/
theorem wbPassLast_next (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hP : r.StretchPieces) (hK : K.DetachedLocal) (laws : KitLaws Kt letters decs)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hbk : s.S.left (s.S.left k) ≠ k)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) :
    ∃ (nm' : Naming) (e' : Dt ≃ Fin (r.wbPassLast ops (e k).val i).graph.count), (∀ x, (e' x).val = (e x).val) ∧
      DenotesE Kt K (r.wbPassLast ops (e k).val i) nm' e'
        (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) ∧
      StageInv K letters (r.wbPassLast ops (e k).val i) ∧ (r.wbPassLast ops (e k).val i).FormsSound K Kt ∧
      (r.wbPassLast ops (e k).val i).StretchPieces ∧ (r.wbPassLast ops (e k).val i).graph = r.graph ∧
      (∀ x, (r.wbPassLast ops (e k).val i).dartsAt x = r.dartsAt x) ∧
      ((r.wbPassLast ops (e k).val i).faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∧
      r.PassCost (r.wbPassLast ops (e k).val i) := by
  by_cases hz : r.passFz (e k).val = []
  · have hu := uinv_canon_of_stateInv inv hsup hp
    have hcf := canon_fringes_pass (Kt := Kt) hfr
    have hnil : s.fringes (s.S.left k) = [] := by
      rw [← hcf]; exact fringes_nil_of_passFz hD hz
    have hD₁ := canon_emptyPass hD laws inv hsup hp dat hfr hnil
    by_cases hlin : (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val)
    · have he : r.wbPassLast ops (e k).val i = r := by
        simp only [Record.wbPassLast, hz, hlin, if_true]
      rw [he]
      have hab : r.passA (e k).val ≠ r.passB (e k).val := by
        intro h
        have hnd := face_nodup hS (faceGet_mem hfi)
        rcases hdisk with h' | h' <;> rw [h', h] at hnd <;> simp at hnd
      refine ⟨nm, e, fun _ => rfl, hD₁, hS, hF, hP, rfl, fun _ => rfl, ?_, r.passCost_refl⟩
      rcases hdisk with h' | h'
      · exact h'
      · rw [h'] at hlin; simp at hlin; exact absurd hlin.symm hab
    · have he : r.wbPassLast ops (e k).val i =
          r.relistAuto ops (r.diskIdx i) (r.wrapJ (r.diskIdx i)) := by
        simp only [Record.wbPassLast, hz, hlin, if_true, if_false]
      rw [he]
      have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
        rcases hdisk with h' | h'
        · rw [h'] at hlin; simp at hlin
        · rw [h']; rfl
      obtain ⟨hfl, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
      obtain ⟨e', he', hD'⟩ := relistAuto_denotesE ops hrot hdim PL M hbank hS hF hK hfi hj hD₁
      obtain ⟨hS', hF'⟩ := relistAuto_spec ops hrot hdim PL M hbank hS hF hK hfi hj
      refine ⟨nm, e', he', hD', hS', hF', relistAuto_stretchPieces ops _ _ hP, graph_relistAuto ops r _ _,
        dartsAt_relistAuto ops r hfi _, ?_, relistAuto_cost ops hS hfi⟩
      rw [faceGet_relistAuto ops r hfi]
      exact hfl
  · have he : r.wbPassLast ops (e k).val i = r.wbPassFirst ops (e k).val i := by
      simp only [Record.wbPassLast, Record.wbPassFirst, hz, if_false]
    rw [he]
    obtain ⟨nm', e', he', hD', hS', hF', hP', hg', hd', hl', -, hc'⟩ := wbPassFirst_next ops hrot hdim PL M hbank hD
      hS hF hP hK laws inv hsup hp dat hfr hbk i hfi hdisk hk
    exact ⟨nm', e', he', hD', hS', hF', hP', hg', hd', hl' hz, hc'⟩

end Step

end SymPlGH.Paper.Section14Record
