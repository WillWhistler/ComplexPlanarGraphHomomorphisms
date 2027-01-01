module

public import SymPlGH.Paper.Section14RecordMoveShadedDenotesReadouts

/-!
# The letters, legs, corners and readout leaves after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

The state after the shaded bigon (`SBCase.final`) keeps the letters of the legs of the state before it
(`SBCase.Valid.final_ltr`); the roots of the new trees of `x` and `y` lie on the shores `L` and `R`
(`SbAt.root_x_shore`, `SbAt.root_y_shore`). So every readout leaf of a tree of the record after the move reads the
string of its node on its legs (`SbAt.after_readouts`), and the letters, legs and corners of that state are those of
the trees of the record after the move (`SbAt.after_fields`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The state after the shaded bigon keeps the letters of the legs.** -/
theorem SBCase.Valid.final_ltr {Kt : OpenKit} {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {c e₀ : D}
    {k : SBCase D} (h : SBCase.Valid Kt st c e₀ k) : (k.final Kt).ltr = st.ltr := by
  show ((k.next Kt).strip.clean₃ Kt).ltr = st.ltr
  rw [(clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.1]; cases h <;> rfl

namespace SbAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c e₀ : D}

/-- The shore of a dart after the shaded bigon is the shore of the dart it comes from. -/
theorem final_shore {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (y : k.Dart) :
    (k.final Kt).C.shore y = st.C.shore ((k.move₁.cut k.S₀.C).flag y) := by
  rw [(SBCase.final_kept (Kt := Kt) k).2.1]
  show (k.move₁.cut k.S₀.C).colouring.shore y = _
  rw [(k.move₁.cut k.S₀.C).shore y, (SBCase.Valid.base hv).2.1]

/-- The colour of a dart after the shaded bigon is the colour of the dart it comes from. -/
theorem final_colour {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) (y : k.Dart) :
    (k.final Kt).C.faceColour y = st.C.faceColour ((k.move₁.cut k.S₀.C).flag y) := by
  rw [(SBCase.final_kept (Kt := Kt) k).2.2.1]
  show (k.move₁.cut k.S₀.C).colouring.faceColour y = _
  rw [(k.move₁.cut k.S₀.C).faceColour y, (SBCase.Valid.base hv).2.2.1]

/-- **The root of the new tree of `x` lies on the shore `L`**, and that of `y` on the shore `R`. -/
theorem root_shores (h : SbAt Kt K letters decs PM r d nm e st ds c e₀) {k : SBCase D}
    (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (e' : k.Dart ≃ Fin (r.sbF d ops).graph.count)
    (he' : ∀ z, (e' z).val = rankBelow (ubKeep r.graph d) (e ((k.move₁.cut k.S₀.C).flag z))) :
    (∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (r.sbParts d).vx.1.1 → (k.final Kt).C.shore y = false) ∧
    (∀ y, (e' y).val = rankBelow (ubKeep r.graph d) (r.sbParts d).vy.1.1 → (k.final Kt).C.shore y = true) := by
  obtain ⟨inv, core, he, -, -, -⟩ := SBCase.Valid.inv_core h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨a, b, -, -, hra, -, hrb, -⟩ := SBCase.Valid.next_verts h.uinv h.pieces h.spot h.bigon h.black hv
  obtain ⟨hS, -, -, -⟩ := SBCase.Valid.base hv
  have hd' := h.den
  obtain ⟨-, ⟨hL, hR, -⟩, -⟩ := hd'
  have hFe : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z) := sb_enum_face hL hR
  have hRe₂ : k.S₀.bbRe₂ k.pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show k.S₀.S.right (SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁) = _; rw [hS, he]
  have hRe₁ : k.S₀.bbRe₁ k.pl = st.S.right e₀ := by
    show k.S₀.S.right k.pl.e₁ = _; rw [hS, he]
  have hP : (e (k.S₀.bbRe₂ k.pl)).val = r.graph.sbP d := by rw [hRe₂, hR, hFe, h.dart]; rfl
  have hQ : (e (k.S₀.bbRe₁ k.pl)).val = r.graph.sbQ d := by rw [hRe₁, hR, h.dart]; rfl
  have hRx : (e (k.S₀.bbRx k.pl)).val = (r.sbParts d).vx.1.1 := by
    rw [show (r.sbParts d).vx.1.1 = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) from sbRerootAt_root _ _ _ _]
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₂ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hP]
  have hRy : (e (k.S₀.bbRy k.pl)).val = (r.sbParts d).vy.1.1 := by
    rw [show (r.sbParts d).vy.1.1 = r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) from sbRerootAt_root _ _ _ _]
    show (e (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.bbRe₁ k.pl)))).val = _
    rw [hS, ← h.linv_enum, ← h.linv_enum, hQ]
  have cycX := inv.records.vertCycle (k.S₀.bbRx k.pl, k.pl.dsX ++ [k.pl.e₁, k.S₀.bbRe₂ k.pl, k.S₀.bbH₂ k.pl])
    (by rw [core.verts]; exact List.mem_cons_self)
  have cycY := inv.records.vertCycle (k.S₀.bbRy k.pl, k.pl.dsY ++ [k.S₀.bbE₂ k.pl, k.S₀.bbRe₁ k.pl, k.S₀.bbH₁ k.pl])
    (by rw [core.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  simp only at cycX cycY
  rw [hS] at cycX cycY
  have shX : st.C.shore (k.S₀.bbRx k.pl) = false := by
    rw [← h.shore, ← he]
    exact shore_of_sameCycle_left (Equiv.Perm.sameCycle_inv.mp (cycX.sameCycle_of_mem List.mem_cons_self (by simp)))
  have shY : st.C.shore (k.S₀.bbRy k.pl) = true := by
    have h₂ : st.C.shore (SymPlGH.Decision.Even.Open.facePerm st.S e₀) = true := by
      rw [st.C.shore_at_next_face, h.shore]; rfl
    rw [← h₂]
    have hE₂ : k.S₀.bbE₂ k.pl = SymPlGH.Decision.Even.Open.facePerm st.S e₀ := by
      show SymPlGH.Decision.Even.Open.facePerm k.S₀.S k.pl.e₁ = _; rw [hS, he]
    rw [← hE₂]
    exact shore_of_sameCycle_left (Equiv.Perm.sameCycle_inv.mp (cycY.sameCycle_of_mem List.mem_cons_self (by simp)))
  have kA := SBCase.Valid.keep hv h.den h.dart h.faceShape.FF a.root
  have kB := SBCase.Valid.keep hv h.den h.dart h.faceShape.FF b.root
  rw [hra] at kA
  rw [hrb] at kB
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hk := SBCase.Valid.keep hv h.den h.dart h.faceShape.FF y
    rw [he', ← hRx] at hy
    have hfl : (k.move₁.cut k.S₀.C).flag y = k.S₀.bbRx k.pl :=
      e.injective (Fin.ext (rankBelow_injective _ hk kA hy))
    rw [final_shore hv, hfl, shX]
  · have hk := SBCase.Valid.keep hv h.den h.dart h.faceShape.FF y
    rw [he', ← hRy] at hy
    have hfl : (k.move₁.cut k.S₀.C).flag y = k.S₀.bbRy k.pl :=
      e.injective (Fin.ext (rankBelow_injective _ hk kB hy))
    rw [final_shore hv, hfl, shY]

/-- **Every readout leaf of a tree of the record after the shaded bigon reads the string of its node on its legs**,
under the naming after the move and the letters of the state after it. -/
theorem after_readouts (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    ∀ t ∈ (r.sbF d ops).rtrees, ∀ o ∈ t.readoutLeaves,
      (names (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) o.1 readSide 0
        ((r.sbF d ops).program.word o.2.2.1).length).map (k.final Kt).ltr = (r.sbF d ops).program.word o.2.2.1 := by
  obtain ⟨hU, -, -⟩ := hv.final_spec laws h.uinv h.pieces h.spot h.bigon h.black
  obtain ⟨e', he', -⟩ := h.after_darts hv ops
  obtain ⟨vs, hvs, hF⟩ := h.after_verts hv ops e' he'
  have hFr := h.after_fringes hv ops e' he'
  obtain ⟨shX, shY⟩ := h.root_shores hv ops e' he'
  set nm' := sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  have hltr : (k.final Kt).ltr = st.ltr := SBCase.Valid.final_ltr hv
  obtain ⟨m₂, hm₂, -⟩ := Record.sbF_program r d ops
  obtain ⟨m₁, hm₁⟩ := (Record.sb_extends h.run d).program
  have hmm : (r.sbF d ops).program = r.program ++ (m₁ ++ m₂) := by rw [hm₂, hm₁, List.append_assoc]
  have hd' := h.den
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs₀, hvs₀, hF₀⟩, -⟩, -, hrd₀, -⟩ := hd'
  have kept : ∀ {sd : Bool} {T : CTree} {t : RTree}, CTree.Matches Kt sd T (t.toCTree (r.sbF d ops).program nm') →
      T.WF (Kt.strand sd) letters → T.word (Kt.strand sd) = T.legs.map (k.final Kt).ltr →
      t.toCTree (r.sbF d ops).program nm' = t.toCTree r.program nm → t ∈ r.trees → t ∈ r.rtrees →
      ∀ o ∈ t.readoutLeaves, (names nm' o.1 readSide 0 ((r.sbF d ops).program.word o.2.2.1).length).map
        (k.final Kt).ltr = (r.sbF d ops).program.word o.2.2.1 := by
    intro sd T t hm hwf hw hkeep ht ht'
    refine names_of_kept hm hwf hw hkeep ⟨_, hmm⟩ h.run.backward (h.run.treesBelow t ht) (h.run.fit t ht) ?_
    intro o ho
    rw [hltr]
    exact hrd₀ t ht' o ho
  have hB := Record.sb_backward h.run d
  have fresh : ∀ {sd : Bool} {T : CTree} {t : RTree}, CTree.Matches Kt sd T (t.toCTree (r.sbF d ops).program nm') →
      T.WF (Kt.strand sd) letters → T.word (Kt.strand sd) = T.legs.map (k.final Kt).ltr → t ∈ (r.sb d).trees →
      (∀ o ∈ t.readoutLeaves, ReadoutOk (Kt.strand sd) (r.sb d).program o) →
      ∀ o ∈ t.readoutLeaves, (names nm' o.1 readSide 0 ((r.sbF d ops).program.word o.2.2.1).length).map
        (k.final Kt).ltr = (r.sbF d ops).program.word o.2.2.1 := by
    intro sd T t hm hwf hw ht ok
    have hfine := Record.sb_trees_fine h.run d t ht
    refine names_of_matches hm hwf hw ?_ ?_
    · rw [hm₂]; exact RTree.readoutsFit_of_append _ m₂ hB _ hfine.1 hfine.2
    · intro o ho
      rw [hm₂]
      exact (ok o ho).append m₂ hB (RTree.readoutLeaves_spec_m2d _ hfine.1 o ho).2
  obtain ⟨okx, oky⟩ := h.end_readoutOk
  have hix := h.shape.ix_lt
  have hiy := h.shape.iy_lt
  intro t ht
  have ht' : t ∈ (r.sbF d ops).vertexTrees.map Prod.snd ∨
      t ∈ (r.sbF d ops).stretches.flatMap fun s => s.2.map Prod.snd := by
    simpa [Record.rtrees] using ht
  rcases ht' with ht' | ht'
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨u, hu', hum⟩ := forall₂_mem_right_m2d hF w hw
    have huf : u ∈ (k.final Kt).verts := hvs.mem_iff.mp hu'
    have hok := hU.tree_ok u huf
    have hwm := hw
    rw [show (r.sbF d ops).vertexTrees = (r.sb d).vertexTrees from rfl, Record.sb_vertexTrees] at hwm
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hwm
    have hsbt : ∀ t' ∈ [(r.sbParts d).nx.1, (r.sbParts d).ny.1], t' ∈ (r.sb d).trees := by
      intro t' ht''
      unfold Record.trees
      refine List.mem_append_left _ ?_
      rw [Record.sb_vertexTrees, List.map_map]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht''
      rcases ht'' with rfl | rfl
      · exact List.mem_map.mpr ⟨_, mem_set_set_sb _ hix h.shape.ix_ne _ ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1), rfl⟩
      · exact List.mem_map.mpr ⟨_, mem_set_sb _ (by simpa using hiy) _, rfl⟩
    rcases List.mem_or_eq_of_mem_set hw₀ with hw₀' | hw₀'
    · rcases List.mem_or_eq_of_mem_set hw₀' with hw₀'' | hw₀''
      · obtain ⟨v, hv', hvm⟩ := forall₂_mem_right_m2d hF₀ w₀ hw₀''
        have hkeep := h.vert_keep (hvs₀.mem_iff.mp hv') hw₀'' hvm.2 ops k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy
        have htt := vertex_mem_trees r hw₀''
        exact kept hum.2 hok.1 hok.2.1 hkeep htt.1 htt.2
      · subst hw₀''
        have hsu := shX u.root hum.1
        rw [hsu] at hum hok
        exact fresh hum.2 hok.1 hok.2.1 (hsbt _ (by simp))
          (Record.sb_readoutOk_x h.run d _ okx)
    · subst hw₀'
      have hsu := shY u.root hum.1
      rw [hsu] at hum hok
      exact fresh hum.2 hok.1 hok.2.1 (hsbt _ (by simp)) (Record.sb_readoutOk_y h.run d _ oky)
  · obtain ⟨s, hs, hgs⟩ := List.mem_flatMap.mp ht'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgs
    have hs' := hs
    rw [show (r.sbF d ops).stretches = (r.sb d).stretches from rfl, Record.sb_stretches] at hs'
    obtain ⟨s₀, hs₀f, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨hs₀, hk⟩ := List.mem_filter.mp hs₀f
    have hkey := Record.sb_stretchesKeyed h.run.stretchesKeyed d
    set z := e'.symm ⟨_, hkey.2 _ hs⟩ with hz
    have hez : (e' z).val = rankBelow (ubKeep r.graph d) s₀.1 := by rw [hz, Equiv.apply_symm_apply]
    have hl : (r.sbF d ops).stretches.lookup (e' z).val = some s₀.2 := by
      rw [hez]; exact lookup_of_mem_nodup hkey.1 hs
    have hF' := hFr z
    rw [hl, Option.getD_some] at hF'
    obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d hF' g hg
    have hok := hU.fringe_ok z f hf
    have hkeep := h.stretch_keep hs₀ (by simpa using hk) hg ops k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy
    have hgt : g.2 ∈ r.trees ∧ g.2 ∈ r.rtrees := by
      have hm : g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd :=
        List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg⟩
      exact ⟨List.mem_append_right _ hm, List.mem_append_right _ hm⟩
    exact kept hfg.2 hok.2.1 hok.2.2.1 hkeep hgt.1 hgt.2

/-- **The letters, legs and corners of the state after the shaded bigon are those of the trees of the record after
the move.** -/
theorem after_fields (laws : KitLaws Kt letters decs) (h : SbAt Kt K letters decs PM r d nm e st ds c e₀)
    {k : SBCase D} (hv : SBCase.Valid Kt st c e₀ k) {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    (∀ t ∈ (r.sbF d ops).strandTrees (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy),
      ∀ a ∈ t.2.legs.zip (t.2.word (Kt.strand t.1)), (k.final Kt).ltr a.1 = a.2) ∧
    (k.final Kt).legs.Perm (((r.sbF d ops).ctrees (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).flatMap
      CTree.legs) ∧
    (k.final Kt).corners.Perm (((r.sbF d ops).ctrees (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)).flatMap
      CTree.leaves ++ (k.final Kt).verts.map fun v => (k.final Kt).cname v.root) := by
  obtain ⟨hU, -, -⟩ := hv.final_spec laws h.uinv h.pieces h.spot h.bigon h.black
  obtain ⟨e', he', -, -, hS, -, -⟩ := h.after_darts hv ops
  have hV := h.after_verts hv ops e' he'
  have hFr := h.after_fringes hv ops e' he'
  have hkey : ((r.sbF d ops).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (r.sbF d ops).stretches, s.1 < (r.sbF d ops).graph.count :=
    Record.sb_stretchesKeyed h.run.stretchesKeyed d
  have hW : ∀ z, (k.final Kt).C.faceColour z = false → (k.final Kt).deco.fringeLegs z = [] := by
    intro z hz
    have hfr := SBCase.Valid.final_fringes hv h.den h.run h.uinv h.clean z
    have hcol : st.C.faceColour ((k.move₁.cut k.S₀.C).flag z) = false := by rw [← final_colour hv]; exact hz
    rw [deco_fringeLegs_m2d, hfr, fringes_nil_of_white h.den h.run hcol]
    rfl
  exact ⟨letters_of_darts hU e' hV hFr hkey hS, legs_of_darts hU e' hV hFr hkey hW,
    corners_of_darts hU e' hV hFr hkey⟩

end SbAt

end SymPlGH.Paper.Section14Record
