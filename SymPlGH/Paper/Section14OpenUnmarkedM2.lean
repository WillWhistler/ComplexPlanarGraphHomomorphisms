module

public import SymPlGH.Paper.Section14OpenUnmarkedPlace
public import SymPlGH.Decision.Even.Open.EvenMovesAt

/-!
# Lemma 14.8 (contraction) on the unmarked state

The contraction at a vertex `d` of degree two with two distinct neighbours, on the unmarked state: the marks are put at
a corner `c` of the outer face away from the centre (`exists_spot_m2`), the library's M2 is applied to the lift (its
normal form `m2Norm`, then `m2Next` with fresh names), and the marks are stripped. The result
`((st.liftAt c).m2Norm d).m2Next Kt d move yf ys).strip` has the invariant `UInv`, four darts fewer, as many black
faces and the value of the state (`m2_unmarked`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A list of one face piece stays one face piece when its faces are rotated. -/
theorem pieces_rotateBy_face {E : Type} (k : List E → ℕ) {ds : List E} :
    [Piece.face ds].map (Piece.rotateBy k) = [Piece.face (ds.drop (k ds) ++ ds.take (k ds))] := rfl

section M2

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu spot in
/-- **The contraction applies to the lift** at a centre away from the marks. -/
theorem LiftSpot.m2At {d : D} (move : M2At st.S (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) :
    M2At (st.liftAt c).S (st.liftAt c).markedP d :=
  ⟨move.1, by rw [spot.markedP_liftAt hu]; exact hcd, move.2.2⟩

include hu hp spot in
/-- The normal form for M2 of the lift has one face piece. -/
theorem LiftSpot.m2Norm_pieces (d : D) : ∃ ds', ((st.liftAt c).m2Norm d).pieces = [.face ds'] := by
  have e : ((st.liftAt c).m2Norm d).pieces =
      ((st.liftAt c).m2Mid d).pieces.map (Piece.rotateBy (m2Turn (st.liftAt c).S d)) := rfl
  have e' : ((st.liftAt c).m2Mid d).pieces = st.pieces := rfl
  rw [e, e', hp]
  exact ⟨_, rfl⟩

/-- After M2 one face piece stays one face piece. -/
theorem m2Next_pieces {s : OState D} {d : D} (move : M2At s.S s.markedP d) (yf ys : List ℕ) {ds' : List D}
    (h : s.pieces = [.face ds']) : ∃ ds'', (s.m2Next Kt d move yf ys).pieces = [.face ds''] := by
  have e : (s.m2Next Kt d move yf ys).pieces = (s.m2PiecesD d).map (Piece.pullTo (move.cut s.C).flag) := rfl
  rw [e]
  unfold OState.m2PiecesD
  rw [h]
  exact ⟨_, rfl⟩

include hu hp spot in
/-- **Lemma 14.8, the contraction, on the unmarked state**: at a centre `d` with a black corner, with the marks at a
place `c` away from the centre and fresh names `yf`, `ys`, the strip of the library's state after M2 of the lift has
the invariant without marks, four darts fewer, as many black faces and the value of the state. -/
theorem m2_unmarked (laws : KitLaws Kt letters decs) {d : D} (hd : st.black d = true)
    (move₁ : M2At ((st.liftAt c).m2Norm d).S ((st.liftAt c).m2Norm d).markedP d)
    (move : M2At st.S (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) {yf ys : List ℕ}
    (fresh : M2Fresh Kt ((st.liftAt c).m2Norm d) d yf ys) :
    UInv Kt letters decs PM (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip ∧
      Fintype.card (move₁.cut ((st.liftAt c).m2Norm d).C).Dart < Fintype.card D ∧
      (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.blacks.length = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).strip.value Kt m₁ m₂ := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.m2At hu move hcd
  have hd' : (st.liftAt c).black d = true := hd
  have inv₁ := hst.inv.m2Norm mv hd'
  have normal₁ := M2Normal.of_m2Norm hst.inv mv hd'
  have hd₁ : ((st.liftAt c).m2Norm d).black d = true := hd
  have hs : OpenInv Kt letters decs PM (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys) :=
    ⟨inv₁.m2Next move₁ hd₁ normal₁ yf ys laws fresh,
      OState.MarksOnce.m2Next inv₁ move₁ hd₁ normal₁ fresh (OState.MarksOnce.m2Norm hst.inv mv hd' hst.marks),
      OState.RootsFirst.m2Next (OState.RootsFirst.m2Norm hst.roots d) move₁ yf ys, hst.supply⟩
  obtain ⟨ds₁, hp₁⟩ := spot.m2Norm_pieces hu hp d
  obtain ⟨ds₂, hp₂⟩ := m2Next_pieces (Kt := Kt) move₁ yf ys hp₁
  have hval : ∀ m₁ m₂ : ℕ, m₁ < Kt.q → m₂ < Kt.q → (st.liftAt c).value Kt m₁ m₂ =
      ((Kt.q : ℂ)⁻¹) ^ 0 * (((st.liftAt c).m2Norm d).m2Next Kt d move₁ yf ys).value Kt m₁ m₂ := by
    intro m₁ m₂ _ _
    rw [pow_zero, one_mul, OState.value_m2Next inv₁ move₁ hd₁ normal₁ fresh laws,
      OState.value_m2Norm hst.inv mv hd' laws]
  obtain ⟨hU, hV⟩ := OState.step_strip hu hp spot hs hp₂ 0 hval
  refine ⟨hU, ?_, ?_, fun m₁ m₂ => by rw [hV m₁ m₂, pow_zero, one_mul]⟩
  · have := (move₁.cut ((st.liftAt c).m2Norm d).C).card
    omega
  · have h₁ : ((st.liftAt c).m2Norm d).blacks.length = (st.liftAt c).blacks.length := by
      show ((st.liftAt c).m2Blacks d).length = _
      rw [(hst.inv.m2_blacksPerm hd').length_eq, List.length_map]
      rfl
    have h₂ := List.length_pos_of_ne_nil normal₁.blacks_ne
    show (((st.liftAt c).m2Norm d).m2Data Kt d move₁ yf ys).blacks.length = st.blacks.length
    simp only [OState.m2Data, List.length_map, List.length_cons, List.length_tail]
    have : (st.liftAt c).blacks = st.blacks := rfl
    rw [← this]
    omega

/-- Names for the contraction of the lift exist. -/
theorem m2_fresh_exists (hst : OpenInv Kt letters decs PM st) {d : D} (move : M2At st.S st.markedP d)
    (hd : st.black d = true) (move₁ : M2At (st.m2Norm d).S (st.m2Norm d).markedP d) :
    ∃ yf ys, M2Fresh Kt (st.m2Norm d) d yf ys :=
  M2Fresh.exists_of_supply (hst.inv.m2Norm move hd) move₁ hd (M2Normal.of_m2Norm hst.inv move hd) hst.supply

end M2

end SymPlGH.Decision.Even.Open
