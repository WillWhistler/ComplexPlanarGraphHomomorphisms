module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedFace
public import SymPlGH.Paper.Section14RecordMoveShadedFacesMergedValue
public import SymPlGH.Paper.Section14RecordMoveShadedFacesOuterValue
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesVerts

/-!
# The merged face after the shaded bigon, case by case (Lemma 14.9(a), proof of Lemma 14.23)

The grafts of the bigon read the hanging trees of the record, and the trees of `x` and `y` of the normal form of the
lift merge the trees of the record (`SbAt.graftIn`, `SbAt.end_inputs`). With these, whichever face across the bigon
is the outer face, the merged face of the state after the move is listed by the merged darts, its legs are those of
the closings' reading of the record after the move, and its map is the content of the closings
(`SbAt.merged_cases`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- **The grafts of the bigon read the hanging trees of the record.** -/
theorem graftIn (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) :
    SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl) := by
  obtain ⟨-, -, he, -, fresh, hfr⟩ := SBCase.Valid.inv_core h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨hS, -, -, -⟩ := SBCase.Valid.base hv
  have hne : SymPlGH.Decision.Even.Open.facePerm st.S e₀ ≠ e₀ := fun h' => h.bigon.1.1 h'.symm
  have hbI : k.S₀.bbI k.pl = st.fringes e₀ := by show k.S₀.fringes k.pl.e₁ = _; rw [hfr, he]
  have hbJ : k.S₀.bbJ k.pl = st.fringes (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show k.S₀.fringes (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hfr, hS, he]
  have H := sbGraftIn_of_denotes h.den h.uinv h.run h.dart h.black hne h.shape.hangFree h.shape.hangNormal
    (by rw [fresh.len_px, hbI]) (by rw [fresh.len_py, hbI]) (by rw [fresh.len_Lx, hbJ, hbI])
    (by rw [fresh.len_Ly, hbJ, hbI]) (zpx := k.pl.zpx) (zpy := k.pl.zpy) (zLx := k.pl.zLx) (zLy := k.pl.zLy)
  rw [← hbI, ← hbJ] at H
  exact H

/-- **The trees of `x` and `y` of the normal form of the lift merge the trees of the record**, with the corners and
names of the bigon, the leaves of the grafts and the records of `x` and `y` after the move. -/
theorem end_inputs (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) :
    ∃ X₀ Y₀ : CTree,
      CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean ∧
      CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean ∧
      (∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
        x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
      (∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
        x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
      k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean ∧
      k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean ∧
      k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d) ∧
      k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d) ∧
      (r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo) ∧
      (r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo) ∧
      (markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves) ∧
      (markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves) ∧
      ∃ a b : VRec k.Dart, (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a ∧
        (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b := by
  obtain ⟨inv, core, he, hverts, fresh, hfr⟩ := SBCase.Valid.inv_core h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨a, b, -, hpa, -, hpb, -, -⟩ := SBCase.Valid.next_verts h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨hS, -, hcol, hcn⟩ := SBCase.Valid.base hv
  have hblack : ∀ x, k.S₀.black x = st.black x := fun x => by
    unfold OState.black; rw [hcol, hS]
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -, -, hN, -⟩, -⟩ := hd'
  have hFe : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hRe₂ : k.S₀.bbRe₂ k.pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hS, he]
  have hRe₁ : k.S₀.bbRe₁ k.pl = st.S.right e₀ := by
    show k.S₀.S.right k.pl.e₁ = _; rw [hS, he]
  have hP : (e (k.S₀.bbRe₂ k.pl)).val = r.graph.sbP d := by rw [hRe₂, hR, hFe, h.dart]; rfl
  have hQ : (e (k.S₀.bbRe₁ k.pl)).val = r.graph.sbQ d := by rw [hRe₁, hR, h.dart]; rfl
  have hRx : (e (k.S₀.bbRx k.pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) := by
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₂ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hP]
  have hRy : (e (k.S₀.bbRy k.pl)).val = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) := by
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₁ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hQ]
  have bRe₂ : st.black (k.S₀.bbRe₂ k.pl) = true := by rw [← hblack]; exact core.black_re₂ inv
  have bRe₁ : st.black (k.S₀.bbRe₁ k.pl) = true := by rw [← hblack]; exact core.black_re₁ inv
  have hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d) := by
    rw [hcn, hN _ bRe₂, ← hP]; rfl
  have hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d) := by
    rw [hcn, hN _ bRe₁, ← hQ]; rfl
  have hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo := by
    rw [← hcP, hcn]; exact h.uinv.cname_mark _ bRe₂
  have hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo := by
    rw [← hcQ, hcn]; exact h.uinv.cname_mark _ bRe₁
  have hgl := StateInv.bb_graft_leaves (pl := k.pl) inv
  have hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves := by
    rw [hgl.1]; simp
  have hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves := by
    rw [hgl.2]; simp
  have hcv := core.verts
  rw [hverts] at hcv
  obtain ⟨hX, hcv'⟩ := List.cons.inj hcv
  obtain ⟨hY, -⟩ := List.cons.inj hcv'
  have hwX : (⟨k.S₀.bbRx k.pl, k.pl.dsX ++ [k.pl.e₁, k.S₀.bbRe₂ k.pl, k.S₀.bbH₂ k.pl], k.pl.Tx⟩ : VRec D) ∈
      ((st.liftAt c).bbRerooted e₀).verts := by
    rw [← hX]; exact bbVX_mem _ _ (by rw [hX]; simp)
  have hwY : (⟨k.S₀.bbRy k.pl, k.pl.dsY ++ [k.S₀.bbE₂ k.pl, k.S₀.bbRe₁ k.pl, k.S₀.bbH₁ k.pl], k.pl.Ty⟩ : VRec D) ∈
      ((st.liftAt c).bbRerooted e₀).verts := by
    rw [← hY]; exact bbVY_mem _ _ (by rw [hY]; simp)
  have bRx : st.black (k.S₀.bbRx k.pl) = true := by
    rw [← hblack]; exact inv.root_black (v := ⟨k.S₀.bbRx k.pl, _, k.pl.Tx⟩) (by rw [core.verts]; exact List.mem_cons_self)
  have bRy : st.black (k.S₀.bbRy k.pl) = true := by
    rw [← hblack]
    exact inv.root_black (v := ⟨k.S₀.bbRy k.pl, _, k.pl.Ty⟩)
      (by rw [core.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, vX, hvX, -, -, hMX, hclX⟩ := sb_end_data h.den h.uinv h.pieces h.spot hwX (z := e₀)
    (by rw [← he]; simp) bRx
  have hE₂ : (e (k.S₀.bbE₂ k.pl)).val = r.graph.sbE₂ d := by
    show (e (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁)).val = _
    rw [hS, he, hFe, h.dart]; rfl
  obtain ⟨-, vY, hvY, -, -, hMY, hclY⟩ := sb_end_data h.den h.uinv h.pieces h.spot hwY (z := k.S₀.bbE₂ k.pl)
    (by simp) bRy
  rw [h.dart] at hMX hclX
  rw [hE₂] at hMY hclY
  simp only at hclX hclY
  rw [hRx] at hclX
  rw [hRy] at hclY
  exact ⟨vX.tree, vY.tree, hMX.2, hMY.2, h.legs_off_JI hvX hMX, h.legs_off_JI hvY hMY, hclX, hclY, hcP, hcQ,
    hmP, hmQ, hgX, hgY, a, b, hpa, hpb⟩

/-- **The merged face after the shaded bigon, whichever face across the bigon is outer**: its legs after the move
are the legs of the closings' reading of the record after the move; when a face across the bigon is outer it is the
one face piece of the state, before and after the cleaning, and its outer map is the content of the closings; when
both are inner it is the first inner white face, before and after the cleaning, and its map is that content. -/
theorem merged_cases (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    (hK : K.DetachedLocal) {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) :
    itemLegs ((k.final Kt).deco.reading
        (pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂))) =
      readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1 ∧
    ((st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) →
      (k.next Kt).strip.pieces =
          [.face (pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂))] ∧
        ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (r.sbCl d).2.1, ℓ n < K.A.dim (st.ltr n).1) →
          (k.final Kt).outerMap ((itemLegs (k.final Kt).frame.outerReading).map ℓ) =
            (nodeValue K (r.sb d) (r.sbCl d).2.2).f ((readingLegs (r.sb d).program
              (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1).map ℓ) []) ∧
    (¬ (st.OuterP (st.S.right e₀) ∨ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) →
      ∃ w' rest', (k.final Kt).whites = w' :: rest' ∧
        w'.ds = pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∧
        pullList (k.move₁.cut k.S₀.C).flag (k.pl.w₁ :: k.pl.L₁ ++ k.pl.w₂ :: k.pl.L₂) ∈
          (k.next Kt).strip.whites.map (·.ds) ∧
        ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (r.sbCl d).2.1, ℓ n < K.A.dim (st.ltr n).1) →
          w'.R ((readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (r.sbCl d).2.1).map ℓ) =
            (nodeValue K (r.sb d) (r.sbCl d).2.2).f ((readingLegs (r.sb d).program
              (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1).map ℓ) []) := by
  have H := h.graftIn hv
  obtain ⟨X₀, Y₀, hX, hY, hdisX, hdisY, hTx, hTy, hcP, hcQ, hmP, hmQ, hgX, hgY, a, b, hpa, hpb⟩ := h.end_inputs hv
  have hUs := SBCase.Valid.strip_uinv laws h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨hf₁, hf₂⟩ := h.faces_mem
  have hst := OState.openInv_liftAt h.uinv h.pieces h.spot
  have mv : BigonAt (st.liftAt c).S (st.liftAt c).OuterP e₀ := h.bigon
  cases hv with
  | inner pl move₁ h₁ h₂ dat fresh he =>
    have inv₁ := hst.inv.bbNorm mv h.black h₁ h₂
    have hLm : pullList (move₁.cut ((st.liftAt c).bbNorm e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) ∈
        (SBCase.next Kt (sbInnerCase ((st.liftAt c).bbNorm e₀) pl move₁)).strip.whites.map (·.ds) := by
      rw [SBCase.inner_whites]
      exact List.mem_map_of_mem List.mem_cons_self
    have hnd := uinv_reading_legs_nodup hUs (List.mem_append_left _ hLm)
    have hr := SBCase.inner_reading inv₁ dat move₁ fresh
    rw [show (SBCase.next Kt (sbInnerCase ((st.liftAt c).bbNorm e₀) pl move₁)).strip.deco.reading
      (pullList (move₁.cut ((st.liftAt c).bbNorm e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      (SBCase.next Kt (sbInnerCase ((st.liftAt c).bbNorm e₀) pl move₁)).strip.frame.dc.reading
      (pullList (move₁.cut ((st.liftAt c).bbNorm e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) from rfl,
      hr] at hnd
    obtain ⟨w', rest', hw, hds, hlegs, hval⟩ := sb_inner_merged_value laws hK h.den h.uinv h.clean h.pieces h.spot
      h.run h.stage h.bigon h.black h₁ h₂ dat inv₁ move₁ fresh he h.dart hnd hf₁ hf₂ h.shape h.faceShape h.R₁ h.R₂
      h.blocks _ rfl H X₀ Y₀ hX hY hdisX hdisY h.shape.rootX h.shape.rootY hTx hTy hcP hcQ hmP hmQ hgX hgY hpa hpb
    refine ⟨by rw [← hds]; exact hlegs, fun hout => (hout.elim h₁ h₂).elim, fun _ => ⟨w', rest', hw, hds, hLm, hval⟩⟩
  | out₁ pl move₁ h₁ h₂ dat fresh A B ho ho' he =>
    have inv₁ := hst.inv.bbNormO₁ h.black h₁ h₂
    have hp₁ : ((st.liftAt c).bbNormO₁ e₀).pieces =
        st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
    rw [h.pieces, pieces_rotateBy_face] at hp₁
    have hpc := dat.piece
    rw [hp₁, List.mem_singleton] at hpc
    have hpS : (SBCase.next Kt (sbOut₁Case ((st.liftAt c).bbNormO₁ e₀) pl move₁ (itemLegs A).length)).strip.pieces =
        [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))] := by
      show (((st.liftAt c).bbNormO₁ e₀).bbPieces₁ pl).map (Piece.pullTo _) = _
      unfold OState.bbPieces₁
      rw [hp₁, ← hpc]
      simp [Piece.replaceFace, Piece.pullTo]
    have hnd := uinv_reading_legs_nodup hUs
      (L := pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))
      (List.mem_append_right _ (by rw [hpS]; simp [facePieces]))
    have hr := SBCase.out₁_reading inv₁ dat move₁ fresh (((st.liftAt c).bbNormO₁ e₀).bbOuterMap₁ pl (itemLegs A).length)
    rw [show (SBCase.next Kt (sbOut₁Case ((st.liftAt c).bbNormO₁ e₀) pl move₁ (itemLegs A).length)).strip.deco.reading
      (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      (SBCase.next Kt (sbOut₁Case ((st.liftAt c).bbNormO₁ e₀) pl move₁ (itemLegs A).length)).strip.frame.dc.reading
      (pullList (move₁.cut ((st.liftAt c).bbNormO₁ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) from rfl,
      hr] at hnd
    obtain ⟨-, hlegs, hval⟩ := sb_out₁_merged_value laws hK h.den h.uinv h.clean h.pieces h.spot h.run h.stage
      h.black h₁ h₂ move₁ dat inv₁ fresh A B ho ho' he h.dart hnd h.shape h.faceShape h.R₁ h.R₂ h.blocks _ rfl H
      X₀ Y₀ hX hY hdisX hdisY h.shape.rootX h.shape.rootY hTx hTy hcP hcQ hmP hmQ hgX hgY hpa hpb
    exact ⟨hlegs, fun _ => ⟨hpS, hval⟩, fun hn => (hn (.inl h₁)).elim⟩
  | out₂ pl move₁ h₁ h₂ dat fresh A B ho ho' he =>
    have inv₁ := hst.inv.bbNormO₂ h.black h₁
    have hp₁ : ((st.liftAt c).bbNormO₂ e₀).pieces =
        st.pieces.map (Piece.rotateBy (bbTurn (st.liftAt c).S e₀)) := rfl
    rw [h.pieces, pieces_rotateBy_face] at hp₁
    have hpc := dat.piece
    rw [hp₁, List.mem_singleton] at hpc
    have hpS : (SBCase.next Kt (sbOut₂Case ((st.liftAt c).bbNormO₂ e₀) pl move₁ (itemLegs A).length)).strip.pieces =
        [.face (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))] := by
      show (((st.liftAt c).bbNormO₂ e₀).bbPieces₂ pl).map (Piece.pullTo _) = _
      unfold OState.bbPieces₂
      rw [hp₁, ← hpc]
      simp [Piece.replaceFace, Piece.pullTo]
    have hnd := uinv_reading_legs_nodup hUs
      (L := pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂))
      (List.mem_append_right _ (by rw [hpS]; simp [facePieces]))
    have hr := SBCase.out₂_reading inv₁ dat move₁ fresh (((st.liftAt c).bbNormO₂ e₀).bbOuterMap₂ pl (itemLegs A).length)
    rw [show (SBCase.next Kt (sbOut₂Case ((st.liftAt c).bbNormO₂ e₀) pl move₁ (itemLegs A).length)).strip.deco.reading
      (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) =
      (SBCase.next Kt (sbOut₂Case ((st.liftAt c).bbNormO₂ e₀) pl move₁ (itemLegs A).length)).strip.frame.dc.reading
      (pullList (move₁.cut ((st.liftAt c).bbNormO₂ e₀).C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂)) from rfl,
      hr] at hnd
    obtain ⟨-, hlegs, hval⟩ := sb_out₂_merged_value laws hK h.den h.uinv h.clean h.pieces h.spot h.run h.stage
      h.black h₁ h₂ move₁ dat inv₁ fresh A B ho ho' he h.dart hnd h.shape h.faceShape h.R₁ h.R₂ h.blocks _ rfl H
      X₀ Y₀ hX hY hdisX hdisY h.shape.rootX h.shape.rootY hTx hTy hcP hcQ hmP hmQ hgX hgY hpa hpb
    exact ⟨hlegs, fun _ => ⟨hpS, hval⟩, fun hn => (hn (.inr h₂)).elim⟩

end SbAt

end SymPlGH.Paper.Section14Record
