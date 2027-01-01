module

public import SymPlGH.Paper.Section14RecordMoveM2Applies
public import SymPlGH.Paper.Section14OpenUnmarkedM2

/-!
# The open state after the contraction of a record (Lemma 14.8)

A record that describes an unmarked open state, at a dart where the contraction applies, gives the move M2 of the
state at the dart of the shaded corner of the contracted vertex: the marks put at a white corner `c` of the outer face
away from that vertex (`LiftSpot`), the normal form for M2 of the lift, fresh names `yf` and `ys`, and the state
after M2 stripped of the marks (`m2_record_run`), with the invariant, four darts fewer and the value of the state
(`M2Run.next_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The data of the contraction on the state**: the enumeration of the darts, the dart `x₀` of the move, the place
`c` of the marks, the outer face, the fresh names, and the move in the normal form of the lift. -/
structure M2Run (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (r : Record) (nm : Naming) (d : ℕ) (st : OState Dt) where
  e : Dt ≃ Fin r.graph.count
  hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0
  hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0
  hS : ∀ x, st.C.shore x = r.graph.shore.getD (e x) false
  hC : ∀ x, st.C.faceColour x = r.graph.shaded.getD (e x) false
  hN : ∀ x, st.black x = true → st.cname x = r.graph.cornerNames.getD (e x) 0
  hV : ∃ vs : List (VRec Dt), vs.Perm st.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e v.root).val = w.1 ∧ CTree.Matches Kt (st.C.shore v.root) v.tree (w.2.toCTree r.program nm))
        vs r.vertexTrees
  hFr : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x)
        ((r.stretches.lookup (e x).val).getD [])
  hFaces : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, st.pieces = [.face ds₀] ∧
        FaceMatch K r nm e st.frame.dc.entry st.ltr outer ds₀ st.outerMap st.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm st.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws
  x₀ : Dt
  c : Dt
  ds : List Dt
  yf : List ℕ
  ys : List ℕ
  hx : (e x₀).val = r.m2z d
  black : st.black x₀ = true
  move : M2At st.S (fun _ => False) x₀
  pieces : st.pieces = [.face ds]
  spot : LiftSpot st ds c
  away : ¬ st.S.left.SameCycle c x₀
  move₁ : M2At ((st.liftAt c).m2Norm x₀).S ((st.liftAt c).m2Norm x₀).markedP x₀
  fresh : M2Fresh Kt ((st.liftAt c).m2Norm x₀) x₀ yf ys

/-- The state after the contraction. -/
def M2Run.next {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt} (R : M2Run Kt K letters decs PM r nm d st) :
    OState (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart :=
  (((st.liftAt R.c).m2Norm R.x₀).m2Next Kt R.x₀ R.move₁ R.yf R.ys).strip

/-- **The contraction of a record runs on the state it describes.** -/
theorem m2_record_run {r : Record} {nm : Naming} {st : OState Dt} (hD : Denotes Kt K r nm st)
    (hu : UInv Kt letters decs PM st) {d : ℕ} (hA : Applies r .contraction d) :
    Nonempty (M2Run Kt K letters decs PM r nm d st) := by
  obtain ⟨e, hL, hR, hS, hC, hN, hV, hFr, hFaces₀⟩ := hD.darts
  have hFaces := Denotes.faces_piece hFaces₀ (Nat.zero_lt_of_lt hA.1)
  obtain ⟨x₀, hx, move, hblack⟩ := m2At_of_applies e hL hR hC rfl hA
  have hp : ∃ ds, st.pieces = [.face ds] := by
    rcases hu.pieces_face with h | ⟨-, hE⟩
    · exact h
    · exact (hE.false x₀).elim
  obtain ⟨ds, hp⟩ := hp
  obtain ⟨c, spot, away⟩ := exists_spot_m2 hu hp move
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.m2At hu move away
  have hd' : (st.liftAt c).black x₀ = true := hblack
  have move₁ := M2At.m2Norm hst.inv mv hd'
  obtain ⟨yf, ys, fresh⟩ := m2_fresh_exists hst mv hd' move₁
  exact ⟨⟨e, hL, hR, hS, hC, hN, hV, hFr, hFaces, x₀, c, ds, yf, ys, hx, hblack, move, hp, spot, away, move₁, fresh⟩⟩

/-- **The state after the contraction** has the invariant without marks, four darts fewer and the value of the
state. -/
theorem M2Run.next_spec {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt} (hu : UInv Kt letters decs PM st)
    (laws : KitLaws Kt letters decs) (R : M2Run Kt K letters decs PM r nm d st) :
    UInv Kt letters decs PM R.next ∧ Fintype.card (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).Dart + 4 =
      Fintype.card Dt ∧ ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = R.next.value Kt m₁ m₂ := by
  obtain ⟨h₁, -, -, h₄⟩ := m2_unmarked hu R.pieces R.spot laws R.black R.move₁ R.move R.away R.fresh
  exact ⟨h₁, (R.move₁.cut _).card, h₄⟩

end SymPlGH.Paper.Section14Record
