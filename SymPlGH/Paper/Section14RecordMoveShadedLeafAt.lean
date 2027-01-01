module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafPipelineFinal
public import SymPlGH.Paper.Section14RecordMoveShadedLeafLeafString
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWOuter
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDart
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxLeaf
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvRun
public import SymPlGH.Paper.Section14RecordMoveShadedLeafWordsFacts

/-!
# The shaded doubled leaf at a record of the run (Lemma 14.9(b), proof of Lemma 14.23)

At a record of the run where the shaded doubled leaf applies, read at a dart outside the final digon or with its tip
on the shore `R`, the record describes an unmarked open state with a doubled leaf at the tip, a spot of the lift away
from it and a valid case of the move (`SlAt`, `slAt_of_holds`). From these: away from the final digon the case is not
the final digon and its state after the move has a dart (`SlAt.final_inl`); the face `W` read to end at `L d` splits
into its parts (`SlAt.W_split`); the closed tree of the leaf before its normal form lies on the program of the normal
forms with distinct keys and its own removed crossings (`SlAt.tu₀_facts`); and the box of the closed tree of the leaf
in normal form has the facts the pipeline needs (`SlAt.leaf_box`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section At

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The shaded doubled leaf at a record of the run**: the record describes, with the enumeration `e` of the darts,
an unmarked clean open state with one face piece `ds`, a doubled leaf at the tip `y` whose dart is `d`, a spot `c` of
the lift away from the tip, and a valid case `k` of the move. -/
structure SlAt (r : Record) (d : ℕ) (nm : Naming) {D : Type} [Fintype D] [DecidableEq D]
    (e : D ≃ Fin r.graph.count) (st : OState D) (ds : List D) (c y : D) (k : SLCase D) : Prop where
  den : DenotesE Kt K r nm e st
  uinv : UInv Kt letters decs PM st
  clean : st.Clean
  run : RunInv K r
  forms : r.FormsSound K Kt
  on : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p)
  pieces : st.pieces = [.face ds]
  spot : LiftSpot st ds c
  move : LeafAt st.S st.OuterP (fun _ => False) y
  black : st.C.faceColour y = true
  away : ¬ st.S.left.SameCycle c y
  dart : (e y).val = d
  applies : Applies r .shadedLeaf d
  valid : SLCase.Valid Kt st c y k

end At

section Holds

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded doubled leaf at a record of the run**: where the move applies at `d`, outside the final digon or with
the tip on the shore `R`, the record describes a state with a valid case of the move at the tip of `d`. -/
theorem slAt_of_holds {x : Input D} {r : Record} {d : ℕ} (hH : Holds D K Kt letters decs PM x r)
    (ha : Applies r .shadedLeaf d) (hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true) :
    ∃ (nm : Naming) (Dt : Type) (_ : Fintype Dt) (_ : DecidableEq Dt) (e : Dt ≃ Fin r.graph.count) (st : OState Dt)
      (ds : List Dt) (c y : Dt) (k : SLCase Dt), SlAt Kt K letters decs PM r d nm e st ds c y k ∧
      value D x = (n : ℂ) ^ r.q * uvalue Kt st := by
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, hval⟩ := hH
  obtain ⟨e, hde⟩ := hden.exists_e
  obtain ⟨y, hmove, hb, hy⟩ := leafAt_of_applies hde ha
  obtain ⟨ds, hp⟩ : ∃ ds, st.pieces = [.face ds] :=
    hu.pieces_face.resolve_right fun ⟨_, hE⟩ => IsEmpty.false y
  have hd' := hde
  obtain ⟨-, ⟨hL, hR, hS, -⟩, -⟩ := hd'
  have hhub : st.C.shore y = true ∨ st.S.left (st.S.left (st.S.right y)) ≠ st.S.right y := by
    rcases hcase with hf | hs
    · refine .inr fun h => ?_
      have h' : r.graph.L (r.graph.L (r.graph.R d)) = r.graph.R d := by
        have := congrArg (fun z => (e z).val) h
        simp only [hL, hR] at this
        rw [← hy]
        exact this
      unfold DartCode.slFinal at hf
      simp [h'] at hf
    · refine .inl ?_
      have : r.graph.slSide d = st.C.shore y := by unfold DartCode.slSide; rw [← hy, hS]
      rw [← this]; exact hs
  obtain ⟨c, spot, hcy⟩ := exists_spot_leaf hu hp hmove hhub
  obtain ⟨k, hk⟩ := SLCase.exists_valid hu hp spot hb hmove hcy
  exact ⟨nm, Dt, inferInstance, inferInstance, e, st, ds, c, y, k,
    ⟨hde, hu, hcl, hrun, hfs, hon, hp, spot, hmove, hb, hcy, hy, ha, hk⟩, hval⟩

end Holds

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- The invariants between the stages of the record. -/
theorem stageInv (h : SlAt Kt K letters decs PM r d nm e st ds c y k) : StageInv K letters r :=
  h.run.stageInv h.on

/-- The state is a diagram of the record. -/
theorem slShape (h : SlAt Kt K letters decs PM r d nm e st ds c y k) : SLShape r d := by
  have := slShape_of_denotes h.den h.uinv h.run (h.dart ▸ h.applies)
  rw [h.dart] at this; exact this

/-- **Away from the final digon the state after the move has a dart**, so the case is not the final digon and the
state after the move is that after the black leaf petal, stripped and cleaned. -/
theorem final_inl (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) :
    Fintype.card k.Dart < Fintype.card D ∧ (∃ ds' : List k.Dart, (k.next Kt).strip.pieces = [.face ds']) ∧
      UInv Kt letters decs PM (k.final Kt) ∧ (k.final Kt).blacks.length + 1 = st.blacks.length ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.final Kt).value Kt m₁ m₂ := by
  have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
  have hdeg := sl_deg_of_final h.den hf'
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  obtain ⟨hcard, hdisj⟩ := SLCase.Valid.final_spec laws hcp h.uinv h.pieces h.spot h.black h.move h.away h.valid
  rcases hdisj with ⟨h₁, h₂, h₃, h₄⟩ | ⟨hE, -⟩
  · exact ⟨hcard, h₁, h₂, h₃, h₄⟩
  · exact (hE.false a.root).elim

/-- **The face `W` read to end at `L d` splits into its parts**, away from the final digon: the items after `L d`,
then `A`, the block `S_u B`, `S_h` and the rest. -/
theorem W_split (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) :
    ∃ T : List RItem, Record.faceReading (r.slW d) = r.slY₀ d ++ T ∧
      T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d := by
  have hs := h.stageInv
  obtain ⟨-, -, -, -, -⟩ := h.final_inl laws hcp hf
  have hf' : r.graph.slFinal (e y).val = false := by rw [h.dart]; exact hf
  have hdeg := sl_deg_of_final h.den hf'
  have inv := SLCase.Valid.stateInv h.uinv h.pieces h.spot h.black h.move h.away h.valid
  obtain ⟨a, -, -, -, -⟩ := SLCase.Valid.next_verts h.valid inv hdeg
  rw [← h.dart]
  have hv := h.valid
  cases hv with
  | lx pl he fresh move₁ dat =>
    obtain ⟨-, -, -, -, -, -, -, -, hT⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact hT
  | lxo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, -, -, -, -, -, -, hT⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact hT
  | ly pl he fresh move₁ dat =>
    obtain ⟨-, -, -, -, -, -, -, -, hT⟩ :=
      sl_W_parts h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid dat.whites
    exact hT
  | lyo pl he fresh move₁ dat w L hWo =>
    obtain ⟨-, -, -, -, -, -, -, hT⟩ :=
      sl_W_core_outer h.den h.uinv h.run hs h.pieces h.spot h.black h.move h.away h.valid hWo
    exact hT
  | lyd pl he fresh move₁ dat =>
    have hE := (lyd_unmarked h.uinv h.pieces h.spot laws hcp h.black h.move h.away dat fresh move₁).1
    exact (hE.false a.root).elim

/-- **The closed tree of the leaf before its normal form** lies on the program of the normal forms, with its contour
and the contour of its crossings on legs that end nowhere removed, has distinct keys, and the removed crossings of the
normal forms on its keys are its own. -/
theorem tu₀_facts (h : SlAt Kt K letters decs PM r d nm e st ds c y k) :
    (r.slTu₀ d).NodesBelow (r.slProgram d).length ∧
      (∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length) ∧
      (∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length) ∧
      (r.slTu₀ d).keys.Nodup ∧
      (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross := by
  have hrun := h.run
  have hS := h.slShape
  have hx := Record.sl_norm_x hrun d shadedKit₀ false
  have hy := Record.sl_norm_y hrun d shadedKit₀ false
  have hb : (r.slTu₀ d).NodesBelow (r.slProgram d).length := by
    cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]
      have hpre := Record.sl_pre_x hrun d
      obtain ⟨a, ea⟩ := hx.grow
      obtain ⟨b, eb⟩ := hy.grow
      have hw : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
        unfold Record.slProgram; rw [eb, ea, List.append_assoc]
      exact RTree.nodesBelow_le (by rw [hw, List.length_append]; omega) _ hpre.1
    · rw [Record.slTu₀_side_true r d hs]
      have hpre := Record.sl_pre_y hrun d
      obtain ⟨b, eb⟩ := hy.grow
      have hw : r.slProgram d = (r.slParts d).nx.2.1.1 ++ b := by unfold Record.slProgram; rw [eb]
      exact RTree.nodesBelow_le (by rw [hw, List.length_append]; omega) _ hpre.1
  refine ⟨hb, RTree.contour_lt _ hb, RTree.contour_lt _ (RTree.nodesBelow_clearStubs _ hb), ?_, ?_⟩
  · cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]
      exact Record.sl_tx_nodup hrun hS (by unfold DartCode.slClosedX; rw [hs]; rfl)
    · rw [Record.slTu₀_side_true r d hs]
      exact Record.sl_ty_nodup hrun hS (by unfold DartCode.slClosedY; rw [hs]; rfl)
  · cases hs : r.graph.slSide d
    · rw [Record.slTu₀_side_false r d hs]
      exact Record.sl_stubs_filter_x hrun hS
    · rw [Record.slTu₀_side_true r d hs]
      exact Record.sl_stubs_filter_y hrun hS

/-- **The box of the closed tree of the leaf in normal form**, on the wire `N` of the box test: the facts of
`sl_box_chain_facts` against the closed tree of the leaf before its normal form. -/
theorem leaf_box (laws : KitLaws Kt letters decs) {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) :
    (r.slLeafTree d).NodesBelow (r.slProgram d).length ∧ K.bank (r.graph.slSide d) (K.wire N) ∧
      (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N] ∧
      NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)) ∧
      kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)) ∧
      (r.slLeafTree d).items = some ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2) ∧
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt =
        itemsWord (r.slProgram d) (dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2)) ∧
      (∀ x ∈ dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2),
        x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ []) ∧
      itemsWord (r.slProgram d) (dualItems ((r.slLeafTree d).contour.map fun x => Item.node x.1 x.2)) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour) ∧
      ((r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = []) := by
  have hrun := h.run
  obtain ⟨-, -, hc₀', -, -⟩ := h.tu₀_facts
  have hd0 := h.dart
  subst hd0
  have hok := SLCase.Valid.leaf_ok h.valid h.den h.uinv hrun h.pieces h.spot h.black h.move h.away h.applies laws
  have hB : Backward (r.slProgram (e y).val) := (Record.sl_norm_y hrun (e y).val shadedKit₀ false).backward
  have hne : ∀ p < (r.slProgram (e y).val).length, (r.slProgram (e y).val).word p ≠ [] := fun p hp =>
    (sl_prog_ne_on hrun (e y).val h.on p hp).1
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h.valid h.den h.uinv h.applies
  obtain ⟨hxo, hyo⟩ := sl_end_readoutOk h.den h.uinv hrun h.applies he1 (SLCase.Valid.shoreX h.valid)
  have hstr := Record.sl_leaf_string Kt hrun (e y).val (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
    (fun _ => hxo) (fun _ => hyo)
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := sl_box_chain_facts hBF r.graph _ hB hne hok hN hstr hc₀'
  exact ⟨hok.below, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩

end SlAt

end SymPlGH.Paper.Section14Record
