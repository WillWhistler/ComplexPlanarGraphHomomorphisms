module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxMatch
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHub
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth

/-!
# The closed tree of the leaf read on the state (proof of Lemma 14.23)

For the leaf `u` of a shaded doubled leaf, read on a state the record stands for, the closed tree of the record
before its normal form has the structure of the COPY vertex of a tree that cleans like the root tree of `u` in the
state (its marks made trivial) and of a tree that cleans like the library's graft at the corner of `u`: at `x` when
the leaf lies on the shore `L` (`sl_leaf_x`), at `y` when it lies on `R` (`sl_leaf_y`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D]
  {st : OState D} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}

/-- **The closed tree of the leaf at `x` read on the state**, when the leaf lies on the shore `L`: for the normalized
lifted state `S₀` and the plan `pl` of the black bigon whose record of `x` is the record of the leaf, of degree two. -/
theorem sl_leaf_x (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩)
    (hbR : st.black (S₀.bbRe₂ pl) = true) (hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl)
    (fresh : BBFresh Kt S₀ pl) :
    ∃ A Sx : CTree, A.clean = pl.Tx.stripMarks.clean ∧ Sx.clean = (S₀.bbXg pl Kt).clean ∧
      CTree.StripsFull A ∧ CTree.StripsFull Sx ∧
      CTree.Merged ((r.slTx (e y).val).toCTree (r.sbParts (e y).val).sLL.2
        (sbNaming₀ r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)) (.copy (.cons A (.cons Sx .nil))) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (Decision.Even.Open.facePerm st.S pl.e₁) := by
      show S₀.fringes (Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
    have e₂ : S₀.bbI pl = st.fringes pl.e₁ := by show S₀.fringes pl.e₁ = _; rw [hfr]
    rw [e₁, e₂]
    have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
    rw [e₂] at l₁ l₂
    rw [e₁, e₂] at l₃ l₄
    exact sbGraftIn_of_denotes hd hu hrun he₁ hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄
  have hwm : (st.liftAt c).bbVX e₀ ∈ ((st.liftAt c).bbRerooted e₀).verts :=
    bbVX_mem _ e₀ (by rw [hw]; simp)
  have hz : pl.e₁ ∈ ((st.liftAt c).bbVX e₀).root :: ((st.liftAt c).bbVX e₀).ds := by rw [hw]; simp
  have hbw : st.black ((st.liftAt c).bbVX e₀).root = true := by rw [hw]; exact hbR
  obtain ⟨-, v, hv, -, hroot, hM, hTx₀⟩ := sb_end_data hd hu hp spot hwm hz hbw
  rw [he₁] at hroot hM hTx₀
  have hcyc' : S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := by
    conv_lhs => rw [← hcyc]
    simp
  have hwr : (e ((st.liftAt c).bbVX e₀).root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    rw [hw]
    show (e (S₀.bbRe₂ pl)).val = _
    rw [← hcyc']
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right (Decision.Even.Open.facePerm S₀.S pl.e₁))))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, hF, he₁]
    rfl
  rw [hwr, hw] at hTx₀
  have hc : r.graph.slClosedX d = true := by
    unfold DartCode.slClosedX
    rw [hside]; rfl
  obtain ⟨Sx, hSc, hSs, hm⟩ := sl_x_closed_merged hrun hc H v.tree hM.2
    (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootX
  exact ⟨_, Sx, hTx₀.symm, hSc, stripsFull_sbAx _ _ _ _, hSs, hm⟩

/-- **The closed tree of the leaf at `y` read on the state**, when the leaf lies on the shore `R`, under the program
and the naming of the normal form at `x`. -/
theorem sl_leaf_y (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩)
    (hbR : st.black (S₀.bbRe₁ pl) = true) (hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₁ pl)) = S₀.bbRe₁ pl)
    (fresh : BBFresh Kt S₀ pl) :
    ∃ A Sy : CTree, A.clean = pl.Ty.stripMarks.clean ∧ Sy.clean = (S₀.bbYg pl Kt).clean ∧
      CTree.StripsFull A ∧ CTree.StripsFull Sy ∧
      CTree.Merged ((r.slTy (e y).val).toCTree (r.slParts (e y).val).nx.2.1.1
        (normNaming (r.slParts (e y).val).nx.2.2 (sbNaming₀ r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)))
        (.copy (.cons A (.cons Sy .nil))) := by
  set d := (e y).val with hdd
  obtain ⟨hb, hne⟩ := sl_e₁_facts hd hu ha he₁
  have sh := slShape_of_denotes hd hu hrun ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -⟩, -⟩ := hd'
  have hF : ∀ z, (e (Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hLinv : ∀ z, r.graph.sbLinv (e z).val = (e (st.S.left⁻¹ z)).val := fun z => by
    show r.graph.Lpre (e z) = _
    rw [Lpre_enum r.graph e hL hR]
  have H : SBGraftIn Kt r d nm pl.zpx pl.zpy pl.zLx pl.zLy (S₀.bbJ pl) (S₀.bbI pl) := by
    have e₁ : S₀.bbJ pl = st.fringes (Decision.Even.Open.facePerm st.S pl.e₁) := by
      show S₀.fringes (Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [hfr, hS]
    have e₂ : S₀.bbI pl = st.fringes pl.e₁ := by show S₀.fringes pl.e₁ = _; rw [hfr]
    rw [e₁, e₂]
    have l₁ := fresh.len_px; have l₂ := fresh.len_py; have l₃ := fresh.len_Lx; have l₄ := fresh.len_Ly
    rw [e₂] at l₁ l₂
    rw [e₁, e₂] at l₃ l₄
    exact sbGraftIn_of_denotes hd hu hrun he₁ hb hne sh.hangFree sh.hangNormal l₁ l₂ l₃ l₄
  have hwm : (st.liftAt c).bbVY e₀ ∈ ((st.liftAt c).bbRerooted e₀).verts :=
    bbVY_mem _ e₀ (by rw [hw]; simp)
  have hz : S₀.bbE₂ pl ∈ ((st.liftAt c).bbVY e₀).root :: ((st.liftAt c).bbVY e₀).ds := by rw [hw]; simp
  have hbw : st.black ((st.liftAt c).bbVY e₀).root = true := by rw [hw]; exact hbR
  obtain ⟨-, v, hv, -, hroot, hM, hTy₀⟩ := sb_end_data hd hu hp spot hwm hz hbw
  have hez : (e (S₀.bbE₂ pl)).val = r.graph.sbE₂ d := by
    show (e (Decision.Even.Open.facePerm S₀.S pl.e₁)).val = _
    rw [hS, hF, he₁]; rfl
  rw [hez] at hroot hM hTy₀
  have hcyc' : S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.bbRe₁ pl)) = S₀.bbRe₁ pl := by
    conv_lhs => rw [← hcyc]
    simp
  have hwr : (e ((st.liftAt c).bbVY e₀).root).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by
    rw [hw]
    show (e (S₀.bbRe₁ pl)).val = _
    rw [← hcyc']
    show (e (S₀.S.left⁻¹ (S₀.S.left⁻¹ (S₀.S.right pl.e₁)))).val = _
    rw [hS, ← hLinv, ← hLinv, hR, he₁]
    rfl
  rw [hwr, hw] at hTy₀
  have hc : r.graph.slClosedY d = true := by
    unfold DartCode.slClosedY
    rw [hside]; rfl
  obtain ⟨Sy, hSc, hSs, hm⟩ := sl_y_closed_merged hrun hc H v.tree hM.2
    (sb_vert_legs_free hd hu he₁ hb hv hM.1.1) sh.rootY
  exact ⟨_, Sy, hTy₀.symm, hSc, stripsFull_sbAx _ _ _ _, hSs, hm⟩

/-! ## The closed tree of the leaf on the program and the naming after the move -/

theorem Record.slTu₀_side_false (r : Record) (d : ℕ) (h : r.graph.slSide d = false) : r.slTu₀ d = r.slTx d := by
  have hc : r.graph.slClosedX d = true := by unfold DartCode.slClosedX; rw [h]; rfl
  simp [Record.slTu₀, Record.slTx, h, hc]; rfl

theorem Record.slTu₀_side_true (r : Record) (d : ℕ) (h : r.graph.slSide d = true) : r.slTu₀ d = r.slTy d := by
  have hc : r.graph.slClosedY d = true := by unfold DartCode.slClosedY; rw [h]; rfl
  simp [Record.slTu₀, Record.slTy, h, hc]; rfl

/-- On the shore `L`, the closed tree of the leaf reads after the move as before the normal forms. -/
theorem sl_tu₀_x_keep (hI : RunInv K r) (d : ℕ) (hs : r.graph.slSide d = false) (zpx zpy zLx zLy : List ℕ) :
    (r.slTu₀ d).toCTree (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) =
      (r.slTx d).toCTree (r.sbParts d).sLL.2 (sbNaming₀ r d nm zpx zpy zLx zLy) := by
  rw [Record.slTu₀_side_false r d hs]
  have hx := Record.sl_norm_x hI d shadedKit₀ false
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  have hpre := Record.sl_pre_x hI d
  obtain ⟨a, ea⟩ := hx.grow
  obtain ⟨b, eb⟩ := hy.grow
  have hw : r.slProgram d = (r.sbParts d).sLL.2 ++ (a ++ b) := by
    unfold Record.slProgram; rw [eb, ea, List.append_assoc]
  rw [hw]
  exact RTree.toCTree_append _ _ (Record.sb_sLL_spec hI d).2.1 _ _ _ hpre.1 fun κ hκ _ _ => by
    rw [sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy)
      (hpre.2.1 κ hκ)]

/-- On the shore `R`, the closed tree of the leaf reads after the move as after the normal form at `x`. -/
theorem sl_tu₀_y_keep (hI : RunInv K r) (d : ℕ) (hs : r.graph.slSide d = true) (zpx zpy zLx zLy : List ℕ) :
    (r.slTu₀ d).toCTree (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) =
      (r.slTy d).toCTree (r.slParts d).nx.2.1.1
        (normNaming (r.slParts d).nx.2.2 (sbNaming₀ r d nm zpx zpy zLx zLy)) := by
  rw [Record.slTu₀_side_true r d hs]
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  have hpre := Record.sl_pre_y hI d
  unfold slNaming Record.slProgram SBParts.steps
  rw [normNaming_append]
  exact hy.toCTree (Record.sl_norm_x hI d shadedKit₀ false).backward hpre.1 hpre.2.1 _

/-! ## The closed tree of the leaf against the state's closed tree -/

theorem bl_cyc {S₀ : OState D} (inv : StateInv Kt letters decs PM S₀) {pl : BBPlan D} {s : Bool}
    (bl : BLBase S₀ pl s) : S₀.S.left (S₀.S.left (S₀.blR pl s)) = S₀.blR pl s := by
  rw [bl.left_r inv, bl.left_u inv]

/-- **The closed tree of the leaf on the shore `L` agrees with the state's closed tree**, after the move. -/
theorem sl_leaf_closed_false (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = false)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVX e₀ = ⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₂ pl, [pl.e₁], pl.Tx⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl false)
    (hmk : ¬ S₀.markedP (S₀.blU pl false)) (fresh : BBFresh Kt S₀ pl) :
    (∀ p < Kt.q, ∀ κ ℓ : ℕ → ℕ, ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).val (Kt.strand false) p κ ℓ =
      (pl.blT false).val (Kt.strand false) p κ ℓ * (S₀.blG pl Kt false).val (Kt.strand false) p κ ℓ) ∧
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).legs =
      (pl.blT false).legs ++ (S₀.blG pl Kt false).legs := by
  have hbR : st.black (S₀.bbRe₂ pl) = true := by rw [← hbl]; exact inv.root_black hmem
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₂ pl)) = S₀.bbRe₂ pl := bl_cyc inv bl
  obtain ⟨A, Sx, hA, hS', -, -, hm⟩ := sl_leaf_x hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw hbR hcyc fresh
  have hTl : (pl.blT false).leaves = [] := bl.leavesU inv hmk
  rw [sl_tu₀_x_keep hrun _ hside]
  exact closed_pair_value Kt false hm hA hTl hS'

/-- **The closed tree of the leaf on the shore `R` agrees with the state's closed tree**, after the move. -/
theorem sl_leaf_closed_true (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) {c y : D} (spot : LiftSpot st ds c)
    (ha : Applies r .shadedLeaf (e y).val) (hside : r.graph.slSide (e y).val = true)
    (S₀ : OState D) (pl : BBPlan D) (e₀ : D) (hS : S₀.S = st.S) (hfr : S₀.fringes = st.fringes)
    (hbl : S₀.black = st.black) (he₁ : (e pl.e₁).val = r.graph.sbE₁ (e y).val)
    (hw : (st.liftAt c).bbVY e₀ = ⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩) (inv : StateInv Kt letters decs PM S₀)
    (hmem : (⟨S₀.bbRe₁ pl, [S₀.bbE₂ pl], pl.Ty⟩ : VRec D) ∈ S₀.verts) (bl : BLBase S₀ pl true)
    (hmk : ¬ S₀.markedP (S₀.blU pl true)) (fresh : BBFresh Kt S₀ pl) :
    (∀ p < Kt.q, ∀ κ ℓ : ℕ → ℕ, ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).val (Kt.strand true) p κ ℓ =
      (pl.blT true).val (Kt.strand true) p κ ℓ * (S₀.blG pl Kt true).val (Kt.strand true) p κ ℓ) ∧
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val) (slNaming r (e y).val nm pl.zpx pl.zpy pl.zLx pl.zLy)).legs =
      (pl.blT true).legs ++ (S₀.blG pl Kt true).legs := by
  have hbR : st.black (S₀.bbRe₁ pl) = true := by rw [← hbl]; exact inv.root_black hmem
  have hcyc : S₀.S.left (S₀.S.left (S₀.bbRe₁ pl)) = S₀.bbRe₁ pl := bl_cyc inv bl
  obtain ⟨A, Sy, hA, hS', -, -, hm⟩ := sl_leaf_y hd hu hrun hp spot ha hside S₀ pl e₀ hS hfr he₁ hw hbR hcyc fresh
  have hTl : (pl.blT true).leaves = [] := bl.leavesU inv hmk
  rw [sl_tu₀_y_keep hrun _ hside]
  exact closed_pair_value Kt true hm hA hTl hS'

/-- **The closed tree of the leaf agrees with the state's closed tree** (Lemma 14.22, proof of Lemma 14.23): for a
valid case of the shaded doubled leaf, on the program after the normal forms and under the naming after the move, the
closed tree of the leaf before its normal form has, at every colour below `q`, the product of the values of the root
tree `blT` of the leaf and of its graft `blG` in the state, and their legs; the side of the case is the side of the
leaf. -/
theorem SLCase.Valid.leaf_closed {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) :
    r.graph.slSide (e y).val = k.s ∧
    (∀ p < Kt.q, ∀ κ ℓ : ℕ → ℕ, ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).val (Kt.strand k.s) p κ ℓ =
      (k.pl.blT k.s).val (Kt.strand k.s) p κ ℓ * (k.S₀.blG k.pl Kt k.s).val (Kt.strand k.s) p κ ℓ) ∧
    ((r.slTu₀ (e y).val).toCTree (r.slProgram (e y).val)
        (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).legs =
      (k.pl.blT k.s).legs ++ (k.S₀.blG k.pl Kt k.s).legs := by
  have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hside⟩ := SLCase.Valid.hub_root h hd hu ha
  refine ⟨hside, ?_⟩
  cases h with
  | lx pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    exact sl_leaf_closed_false hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBDCore.toBL move₁.2.1 fresh
  | lxo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y false).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y false) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y false) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y false) := rfl
    have hw := (List.cons.inj (hv.symm.trans dat.verts)).1
    exact sl_leaf_closed_false hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | ly pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_closed_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toLYCore.toBL move₁.2.1 fresh
  | lyo pl he fresh move₁ dat w L hWo =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_closed_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh
  | lyd pl he fresh move₁ dat =>
    have hv : ((st.liftAt c).blNorm y true).verts = (st.liftAt c).bbVX (blE (st.liftAt c).S y true) ::
        (st.liftAt c).bbVY (blE (st.liftAt c).S y true) :: (st.liftAt c).bbVRest₂ (blE (st.liftAt c).S y true) := rfl
    have hw := (List.cons.inj (List.cons.inj (hv.symm.trans dat.verts)).2).1
    exact sl_leaf_closed_true hd hu hrun hp spot ha hside _ pl _ rfl rfl rfl he1 hw inv
      (by rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self) dat.toBL move₁.2.1 fresh

end SymPlGH.Paper.Section14Record
