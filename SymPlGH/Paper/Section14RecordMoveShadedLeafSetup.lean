module

public import SymPlGH.Paper.Section14OpenUnmarkedBL
public import SymPlGH.Paper.Section14OpenUnmarkedGhostRoots
public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter

/-!
# The state after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

On the unmarked state the shaded doubled leaf at the tip `d` is the library's black leaf petal on the lift of the
state at a spot `c` away from the tip, in its normal form `blNorm d s` (`s` the shore of the tip), followed by the strip
of the marks. `SLCase` bundles the normalized lifted state, the plan of the petal, the shore of the tip, the doubled
leaf in the normal form, and the inner white faces, the outer pieces and the outer map after the move; `SLCase.Valid`
lists the five shapes (`lx`, `lxo`, `ly`, `lyo`, and the final digon `lyd`). After the move the state is the strip of
the library's state, cleaned (`SLCase.final`: its ghosts removed, its ghost roots wrapped, its ghosts removed again),
or, in the final digon, its end strip on no darts (`SLCase.finalEnd`).

* `SLCase.exists_valid`: a shaded doubled leaf of an unmarked state has a valid case at a spot away from its tip.
* `SLCase.Valid.final_spec`: away from the final digon the state after the move keeps the invariant and the value of
  the state is `q⁻¹` times its value; `SLCase.Valid.finalEnd_spec`: the same in the final digon, on no darts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-- **A case of the shaded doubled leaf**: the normalized lifted state `S₀`, the plan `pl` of its petal, the shore
`s` of the tip, the doubled leaf at the dart of the tip in the bigon, and the inner white faces `ws`, outer pieces `ps`
and outer map `om` after the move. -/
structure SLCase (D : Type) [Fintype D] [DecidableEq D] where
  S₀ : OState D
  pl : BBPlan D
  s : Bool
  move₁ : LeafAt S₀.S S₀.OuterP S₀.markedP (S₀.blU pl s)
  ws : List (WRec D)
  ps : List (Piece D)
  om : List ℕ → ℂ

namespace SLCase

variable {D : Type} [Fintype D] [DecidableEq D] (Kt : OpenKit) (k : SLCase D)

/-- The darts after the move. -/
abbrev Dart : Type := (k.move₁.cut k.S₀.C).Dart

/-- **The library's state after the black leaf petal** of the case. -/
def next : OState k.Dart := k.S₀.blNext k.pl Kt k.s (k.move₁.cut k.S₀.C) k.ws k.ps k.om

/-- **The state after the shaded doubled leaf**: the marks stripped, then cleaned. -/
def final : OState k.Dart := ((k.next Kt).strip.dropGhosts Kt).wrapRoot.dropGhosts Kt

/-- **The state after the final digon**: the end strip, on no darts. -/
def finalEnd : OState k.Dart := (k.next Kt).stripEnd Kt

end SLCase

/-- **The valid cases of the shaded doubled leaf** of the state `st` at its tip `d`, lifted at `c`: the tip on `L`
with `W` inner (`lx`) or outer (`lxo`), the tip on `R` with `W` inner (`ly`) or outer (`lyo`), and the final digon
read at its tip on `R` (`lyd`), each with the data and the fresh legs of its plan. -/
inductive SLCase.Valid (Kt : OpenKit) {D : Type} [Fintype D] [DecidableEq D] (st : OState D) (c d : D) :
    SLCase D → Prop
  | lx (pl : BBPlan D) (he : ((st.liftAt c).blNorm d false).blU pl false = d)
      (fresh : BBFresh Kt ((st.liftAt c).blNorm d false) pl)
      (move₁ : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
        ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl false))
      (dat : LXData ((st.liftAt c).blNorm d false) pl) :
      SLCase.Valid Kt st c d ⟨(st.liftAt c).blNorm d false, pl, false, move₁,
        ((st.liftAt c).blNorm d false).lxWs pl Kt, ((st.liftAt c).blNorm d false).pieces,
        ((st.liftAt c).blNorm d false).outerMap⟩
  | lxo (pl : BBPlan D) (he : ((st.liftAt c).blNorm d false).blU pl false = d)
      (fresh : BBFresh Kt ((st.liftAt c).blNorm d false) pl)
      (move₁ : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
        ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl false))
      (dat : BDCore ((st.liftAt c).blNorm d false) pl) (w : D) (L : List D)
      (hWo : Piece.face (((st.liftAt c).blNorm d false).S.right (((st.liftAt c).blNorm d false).blU pl false) ::
        ((st.liftAt c).blNorm d false).blR pl false :: w :: L) ∈ ((st.liftAt c).blNorm d false).pieces) :
      SLCase.Valid Kt st c d ⟨(st.liftAt c).blNorm d false, pl, false, move₁,
        ((st.liftAt c).blNorm d false).whites, ((st.liftAt c).blNorm d false).pieces,
        ((st.liftAt c).blNorm d false).blOM pl Kt false (move₁.cut ((st.liftAt c).blNorm d false).C)
          ((st.liftAt c).blNorm d false).whites⟩
  | ly (pl : BBPlan D) (he : ((st.liftAt c).blNorm d true).blU pl true = d)
      (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
      (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
        ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true))
      (dat : LYData ((st.liftAt c).blNorm d true) pl) :
      SLCase.Valid Kt st c d ⟨(st.liftAt c).blNorm d true, pl, true, move₁,
        ((st.liftAt c).blNorm d true).lyWs pl Kt, ((st.liftAt c).blNorm d true).pieces,
        ((st.liftAt c).blNorm d true).outerMap⟩
  | lyo (pl : BBPlan D) (he : ((st.liftAt c).blNorm d true).blU pl true = d)
      (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
      (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
        ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true))
      (dat : LYCore ((st.liftAt c).blNorm d true) pl) (w : D) (L : List D)
      (hWo : Piece.face (((st.liftAt c).blNorm d true).S.right (((st.liftAt c).blNorm d true).blU pl true) ::
        ((st.liftAt c).blNorm d true).blR pl true :: w :: L) ∈ ((st.liftAt c).blNorm d true).pieces) :
      SLCase.Valid Kt st c d ⟨(st.liftAt c).blNorm d true, pl, true, move₁,
        ((st.liftAt c).blNorm d true).whites, ((st.liftAt c).blNorm d true).pieces,
        ((st.liftAt c).blNorm d true).blOM pl Kt true (move₁.cut ((st.liftAt c).blNorm d true).C)
          ((st.liftAt c).blNorm d true).whites⟩
  | lyd (pl : BBPlan D) (he : ((st.liftAt c).blNorm d true).blU pl true = d)
      (fresh : BBFresh Kt ((st.liftAt c).blNorm d true) pl)
      (move₁ : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
        ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl true))
      (dat : LYDCore ((st.liftAt c).blNorm d true) pl) :
      SLCase.Valid Kt st c d ⟨(st.liftAt c).blNorm d true, pl, true, move₁,
        ((st.liftAt c).blNorm d true).whites, ((st.liftAt c).blNorm d true).lydPieces pl Kt,
        ((st.liftAt c).blNorm d true).lydOM pl Kt (move₁.cut ((st.liftAt c).blNorm d true).C)⟩

section Spec

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- **A shaded doubled leaf of an unmarked state has a valid case** at a spot away from its tip. -/
theorem SLCase.exists_valid (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
    (spot : LiftSpot st ds c) {d : D} (hb : st.C.faceColour d = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) d) (hcd : ¬ st.S.left.SameCycle c d) :
    ∃ k : SLCase D, SLCase.Valid Kt st c d k := by
  have hst := OState.openInv_liftAt hu hp spot
  have mv := spot.leafAt hu move hcd
  have hbd : (st.liftAt c).C.faceColour d = true := hb
  have hnorm : ∀ s : Bool, OpenInv Kt letters decs PM ((st.liftAt c).blNorm d s) := fun s => by
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S d s) = true := by
      rw [mv.colour_blE (st.liftAt c).C s]; exact hb
    exact ⟨hst.inv.blNorm hb', hst.marks.blNorm hst.inv hb', hst.roots.blNorm, hst.supply⟩
  have hmove : ∀ s : Bool, LeafAt ((st.liftAt c).blNorm d s).S ((st.liftAt c).blNorm d s).OuterP
      ((st.liftAt c).blNorm d s).markedP d := fun s => by
    have hb' : (st.liftAt c).C.faceColour (blE (st.liftAt c).S d s) = true := by
      rw [mv.colour_blE (st.liftAt c).C s]; exact hb
    exact LeafAt.blNorm hst.inv hb' mv
  cases hs : st.C.shore d with
  | false =>
      obtain ⟨pl, -, hu', base, shape⟩ := hst.inv.bl_normal mv hbd (s := false) hs
      rcases shape with ⟨-, hsh, hf⟩ | ⟨e, -⟩ | ⟨e, -⟩
      · obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names (hnorm false).inv (hnorm false).supply
        set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
        have dat : BDCore ((st.liftAt c).blNorm d false) pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
        have he : ((st.liftAt c).blNorm d false).blU pl' false = d := hu'
        have move' : LeafAt ((st.liftAt c).blNorm d false).S ((st.liftAt c).blNorm d false).OuterP
            ((st.liftAt c).blNorm d false).markedP (((st.liftAt c).blNorm d false).blU pl' false) := by
          rw [he]; exact hmove false
        rcases hf with hWi | hWo
        · exact ⟨_, .lx pl' he fresh move' ⟨dat, hWi⟩⟩
        · exact ⟨_, .lxo pl' he fresh move' dat _ _ hWo⟩
      · exact absurd e (by decide)
      · exact absurd e (by decide)
  | true =>
      obtain ⟨pl, -, hu', base, shape⟩ := hst.inv.bl_normal mv hbd (s := true) hs
      obtain ⟨zpx, zpy, zLx, zLy, fresh⟩ := base.exists_names (hnorm true).inv (hnorm true).supply
      set pl' : BBPlan D := { pl with zpx := zpx, zpy := zpy, zLx := zLx, zLy := zLy }
      have he : ((st.liftAt c).blNorm d true).blU pl' true = d := hu'
      have move' : LeafAt ((st.liftAt c).blNorm d true).S ((st.liftAt c).blNorm d true).OuterP
          ((st.liftAt c).blNorm d true).markedP (((st.liftAt c).blNorm d true).blU pl' true) := by
        rw [he]; exact hmove true
      rcases shape with ⟨e, -⟩ | ⟨-, hsh, hf⟩ | ⟨-, hsh, hW⟩
      · exact absurd e (by decide)
      · have dat : LYCore ((st.liftAt c).blNorm d true) pl' := ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2⟩
        rcases hf with hWi | hWo
        · exact ⟨_, .ly pl' he fresh move' ⟨dat, hWi⟩⟩
        · exact ⟨_, .lyo pl' he fresh move' dat _ _ hWo⟩
      · exact ⟨_, .lyd pl' he fresh move' ⟨⟨base.blacks, base.shoreX⟩, hsh.1, hsh.2.1, hsh.2.2, hW⟩⟩

/-- The cleaning of a stripped state with one face piece keeps the invariant and the value. -/
theorem SLCase.clean_spec (laws : KitLaws Kt letters decs) {E : Type} [Fintype E] [DecidableEq E] {x : OState E}
    (hU : UInv Kt letters decs PM x) {ds' : List E} (hps : x.pieces = [.face ds']) :
    UInv Kt letters decs PM ((x.dropGhosts Kt).wrapRoot.dropGhosts Kt) ∧
      ∀ m₁ m₂, ((x.dropGhosts Kt).wrapRoot.dropGhosts Kt).value Kt m₁ m₂ = x.value Kt m₁ m₂ := by
  obtain ⟨hU', hV'⟩ := uinv_dropGhosts laws hU hps
  have hps'' : (x.dropGhosts Kt).wrapRoot.pieces = [.face ds'] := by
    rw [wrapRoot_pieces, dropGhosts_pieces]; exact hps
  obtain ⟨hU'', hV''⟩ := uinv_dropGhosts laws (uinv_wrapRoot hU') hps''
  exact ⟨hU'', fun m₁ m₂ => by rw [hV'' m₁ m₂, value_wrapRoot, hV' m₁ m₂]⟩

/-- **The state after the shaded doubled leaf keeps the invariant**, and the value of the state is `q⁻¹` times its
value; it has fewer darts, and one black face fewer. In the final digon it has no darts and the end strip is the
state after the move. -/
theorem SLCase.Valid.final_spec (laws : KitLaws Kt letters decs) (hcl : ClosedPlane Kt letters decs PM)
    (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c)
    {d : D} (hb : st.C.faceColour d = true) (move : LeafAt st.S st.OuterP (fun _ => False) d)
    (hcd : ¬ st.S.left.SameCycle c d) {k : SLCase D} (h : SLCase.Valid Kt st c d k) :
    Fintype.card k.Dart < Fintype.card D ∧
    (((∃ ds' : List k.Dart, (k.next Kt).strip.pieces = [.face ds']) ∧ UInv Kt letters decs PM (k.final Kt) ∧
        (k.final Kt).blacks.length + 1 = st.blacks.length ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.final Kt).value Kt m₁ m₂) ∨
      (IsEmpty k.Dart ∧ UInv Kt letters decs PM (k.finalEnd Kt) ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.finalEnd Kt).value Kt m₁ m₂)) := by
  have hpcs : ∀ (s : Bool) {K : OpenCut ((st.liftAt c).blNorm d s).S ((st.liftAt c).blNorm d s).C},
      ∃ ds' : List K.Dart, (((st.liftAt c).blNorm d s).pieces).map (Piece.pullTo K.flag) = [.face ds'] := by
    intro s K
    rw [blNorm_pieces_lift, hp, pieces_rotateBy_face]
    exact ⟨_, rfl⟩
  have fin : ∀ {x : OState k.Dart}, UInv Kt letters decs PM x.strip → (∃ ds', x.strip.pieces = [.face ds']) →
      x.strip.blacks.length + 1 = st.blacks.length → x = k.next Kt →
      (∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * x.strip.value Kt m₁ m₂) →
      ((∃ ds' : List k.Dart, (k.next Kt).strip.pieces = [.face ds']) ∧ UInv Kt letters decs PM (k.final Kt) ∧
        (k.final Kt).blacks.length + 1 = st.blacks.length ∧
        ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.final Kt).value Kt m₁ m₂) := by
    intro x hU ⟨ds', hps⟩ hbl hx hV
    subst hx
    obtain ⟨hU', hV'⟩ := SLCase.clean_spec laws hU hps
    refine ⟨⟨ds', hps⟩, hU', ?_, fun m₁ m₂ => by rw [hV m₁ m₂, SLCase.final, hV' m₁ m₂]⟩
    rw [← hbl]
    show (((k.next Kt).strip.dropGhosts Kt).wrapRoot.dropGhosts Kt).blacks.length + 1 = _
    rw [(dropGhosts_kept Kt _).2.1]
    show ((k.next Kt).strip.dropGhosts Kt).blacks.length + 1 = _
    rw [(dropGhosts_kept Kt _).2.1]
  cases h with
  | lx pl _ fresh move₁ dat =>
    obtain ⟨hU, hc, hbl, hV⟩ := lx_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁
    exact ⟨hc, .inl (fin hU (hpcs false) hbl rfl hV)⟩
  | lxo pl _ fresh move₁ dat w L hWo =>
    obtain ⟨hU, hc, hbl, hV⟩ := lxo_unmarked hu hp spot laws hcl hb move hcd dat hWo fresh move₁
    exact ⟨hc, .inl (fin hU (hpcs false) hbl rfl hV)⟩
  | ly pl _ fresh move₁ dat =>
    obtain ⟨hU, hc, hbl, hV⟩ := ly_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁
    exact ⟨hc, .inl (fin hU (hpcs true) hbl rfl hV)⟩
  | lyo pl _ fresh move₁ dat w L hWo =>
    obtain ⟨hU, hc, hbl, hV⟩ := lyo_unmarked hu hp spot laws hcl hb move hcd dat hWo fresh move₁
    exact ⟨hc, .inl (fin hU (hpcs true) hbl rfl hV)⟩
  | lyd pl _ fresh move₁ dat =>
    obtain ⟨hE, hU, hc, -, hV⟩ := lyd_unmarked hu hp spot laws hcl hb move hcd dat fresh move₁
    exact ⟨hc, .inr ⟨hE, hU, hV⟩⟩

end Spec

end SymPlGH.Decision.Even.Open
