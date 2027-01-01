module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotesParts
public import SymPlGH.Paper.Section14RecordMoveWLPDenotesLegs

/-!
# The record after the move describes the state after the move (Lemma 14.11, Lemma 14.23): the assembly

`wlp_denotesE`: the record after the move at the doubled leaf, with the legs named by `leafNaming`, describes the
stripped state after the move of a folded white petal, when the emitted vector of the record reads the map `c · L` of
the term and its readout leaf the decoder of the term.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Main

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

/-- The stored form of the emitted vector: the last form of the emission. -/
def wlpEForm (lk : LeafEmission) (r : Record) (d : ℕ) : BVForm :=
  (lk.forms r d).getLastD ⟨(r.exprs ++ lk.exprs r d).length - 1, none, none, 0⟩

/-- The value of the emitted vector, on the record with the program and the expressions of the emission. -/
def wlpEVal (K : RecordKit) (lk : LeafEmission) (r : Record) (d : ℕ) : NVal :=
  nodeValue K { r with program := r.program ++ lk.prog r d, exprs := r.exprs ++ lk.exprs r d } (wlpEForm lk r d).node

/-- The trees of a forest without equality tensors at their roots are no COPY vertices. -/
theorem noEquality_not_copy (ws : WordProgram) (nm : Naming) :
    ∀ th : RForest, th.NoEquality → ∀ t ∈ (th.toCForest ws nm).toList, ¬ CTree.IsCopy t
  | .nil, _, t, ht => by simp [RForest.toCForest, CForest.toList] at ht
  | .cons a rest, h, t, ht => by
    simp only [RForest.toCForest, CForest.toList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have ha := h.1
      cases a with
      | equality cs => exact ha.elim
      | crossing k p inv c => exact id
      | readout key k p d =>
        simp only [RTree.toCTree]
        cases (peel ws p d).1 with
        | nil => exact id
        | cons X Xs => exact id
      | corner c => exact id
    · exact noEquality_not_copy ws nm rest h.2 t ht

include inv dat in
/-- **The record after the move describes the stripped state after the move.** -/
theorem wlp_denotesE {K : RecordKit} {r r' : Record} {nm : Naming} {lk : LeafEmission}
    {Kt' : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt' letters bank Gen)
    (e : Dt ≃ Fin r.graph.count) (hD : DenotesE Kt K r nm e c.strip) (hK : K.DetachedLocal)
    (hI : StageInv K letters r) (hT : LeafTrees r (e pl.d).val)
    (hFc : ∀ U cz th, hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th) →
      LeafFaces r (e pl.d).val U ∧ th.NoEquality)
    (hkp : ∀ f ∈ r.faces, (e pl.d).val ∉ f.1 → ∀ i ∈ f.1, r.graph.leafKeep (e pl.d).val i = true)
    (hdout : (e pl.d).val ∉ r.outerDarts)
    (h : wlpStep ops lk r (e pl.d).val = some r')
    (hlkB : Backward (r.program ++ lk.prog r (e pl.d).val))
    (hlkE : ∀ x ∈ lk.exprs r (e pl.d).val, x.NodesBelow (r.program ++ lk.prog r (e pl.d).val).length)
    (hEn : (wlpEForm lk r (e pl.d).val).node < (r.exprs ++ lk.exprs r (e pl.d).val).length)
    (hro : (lk.readout r (e pl.d).val = none ∧ pl.Tdec = []) ∨ ∃ k p, lk.readout r (e pl.d).val = some (k, p) ∧
      pl.Tdec = [.decoder k pl.n] ∧ p < (r.program ++ lk.prog r (e pl.d).val).length ∧
      (r.program ++ lk.prog r (e pl.d).val).word p = pl.n.map c.ltr)
    (hEl : (wlpEVal K lk r (e pl.d).val).tgt.length = pl.y'.length + pl.n.length + (stackSecond pl.ps).length)
    (hEf : ∀ a b u, a.length = pl.y'.length → b.length = pl.n.length → u.length = (stackSecond pl.ps).length →
      Valid Kt.dim (pl.y'.map c.ltr) a → Valid Kt.dim (pl.n.map c.ltr) b →
      Valid Kt.dim ((wlpEVal K lk r (e pl.d).val).tgt.drop (pl.y'.length + pl.n.length)) u →
      (wlpEVal K lk r (e pl.d).val).f (a ++ b ++ u) [] = pl.c * pl.L (u ++ a) b)
    (hEw : ((wlpEVal K lk r (e pl.d).val).tgt.drop (pl.y'.length + pl.n.length)).map Prod.fst =
      (((stackSecond pl.ps).map c.ltr).map Prod.fst).reverse) :
    ∃ e' : (move.cut c.C).Dart ≃ Fin r'.graph.count,
      DenotesE Kt K r' (leafNaming nm r.freshKey pl.n (wlpRename c pl)) e' (c.lpNext Kt move).strip := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, hvs, hfr, hfold⟩, hlet, hrw, hlegs, hcor⟩ := hD
  obtain ⟨U, cz, th, hs, hg, hv, hst, hq, hprog, hexprs, hfaces, hforms⟩ := wlpStep_all h
  obtain ⟨⟨mx, hmx⟩, -⟩ := wlpContent_ext ops lk r (e pl.d).val U (r.wlpNew lk (e pl.d).val)
  have hp : r'.program = r.program ++ (lk.prog r (e pl.d).val ++ mx) := by
    rw [hprog, hmx, List.append_assoc]
  obtain ⟨hFU, hthne⟩ := hFc U cz th hs
  set σ := wlpRename c pl with hσdef
  set nm' := leafNaming nm r.freshKey pl.n σ with hnm'
  have inj : ∀ a b : Dt, (e a).val = (e b).val ↔ a = b := fun a b =>
    ⟨fun h => e.injective (Fin.ext h), fun h => h ▸ rfl⟩
  have r₂e : r.graph.leafR₂ (e pl.d).val = (e (c.lpR₂ pl)).val := by
    unfold DartCode.leafR₂ OState.lpR₂
    rw [show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm,
      show r.graph.R (e (c.S.left pl.d)) = _ from (hR _).symm]
    rfl
  have kie : r.graph.leafKi (e pl.d).val = (e (c.lpKi pl)).val := leafKi_enum e hL hR pl.d
  -- the enumeration after the move
  obtain ⟨e₀, he₀, hL₀, hR₀, hS₀, hC₀⟩ := leafGraph_enum e hL hR hSh hC move
  let e' : (move.cut c.C).Dart ≃ Fin r'.graph.count := e₀.trans (finCongr (by rw [hg]))
  have he' : ∀ y, (e' y).val = (e₀ y).val := fun y => rfl
  have hgL : r'.graph.left = (r.graph.leafGraph (e pl.d).val).left := by rw [hg]
  have hgR : r'.graph.right = (r.graph.leafGraph (e pl.d).val).right := by rw [hg]
  have hgS : r'.graph.shore = (r.graph.leafGraph (e pl.d).val).shore := by rw [hg]
  have hgC : r'.graph.shaded = (r.graph.leafGraph (e pl.d).val).shaded := by rw [hg]
  have hgN : r'.graph.cornerNames = (r.graph.leafGraph (e pl.d).val).cornerNames := by rw [hg]
  -- the trees of the record
  have hTrees : ∀ t ∈ r.trees, t.NodesBelow r.program.length := hI.treesBelow
  have tree_eq : ∀ t ∈ r.trees, t.toCTree r'.program nm' = (t.toCTree r.program nm).mapLegs σ := fun t ht => by
    rw [hp]
    exact toCTree_leafNaming nm r.freshKey pl.n σ r.program (lk.prog r (e pl.d).val ++ mx) hI.backward t
      (hTrees t ht) (freshKey_not_mem r ht)
  have tree_fix : ∀ t ∈ r.trees, (∀ x ∈ (t.toCTree r.program nm).legs, x ∉ intervalLegs (c.lpInterval pl)) →
      t.toCTree r'.program nm' = t.toCTree r.program nm := fun t ht hx => by
    rw [tree_eq t ht]
    exact CTree.mapLegs_of_fix σ _ fun x h => renameTo_of_not_mem (hx x h)
  -- the hub
  have hs' : hubSplit (r.vertexTreeAt (e (c.lpR₂ pl)).val) = some (U, cz, th) := r₂e ▸ hs
  have hhubmem : r.vertexTreeAt (e (c.lpR₂ pl)).val ∈ r.trees := by
    obtain ⟨w, hw, hroot, -⟩ := wlp_vertex_of_state hvs dat.mem_h
    rw [show (e (c.lpR₂ pl)).val = w.1 from hroot, vertexTreeAt_of_mem hT.vertexKeys hw]
    exact mem_trees_of_vertex hw
  have hhub_fix : (r.vertexTreeAt (e (c.lpR₂ pl)).val).toCTree r'.program nm' =
      (r.vertexTreeAt (e (c.lpR₂ pl)).val).toCTree r.program nm := by
    refine tree_fix _ hhubmem fun x hx hxI => ?_
    have hM := wlp_hub_old dat e hvs hT.vertexKeys
    rw [← hM.1.legs, CTree.legs_stripMarks, OState.lpH_legs] at hx
    have nd := dat.del_nodup inv
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 x hx x hxI rfl
      · exact (List.nodup_append.mp nd).2.2 x hx x (List.mem_append_right _ hxI) rfl
    · exact dat.th_off inv hx (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hxI)))
  have hth : th.toCForest r'.program nm' = th.toCForest r.program nm := by
    rcases hubSplit_shape hs' with ht | ⟨rfl, -⟩
    · rw [ht] at hhub_fix
      simp only [RTree.toCTree, RForest.toCForest, CTree.copy.injEq, CForest.cons.injEq] at hhub_fix
      exact hhub_fix.2
    · rfl
  have hdec : (pl.Tdec = [] ∧ wlpReadout lk r (e pl.d).val = none ∧
      ∀ t ∈ (th.toCForest r.program nm).toList, ¬ CTree.IsCopy t) ∨
      ∃ key k p n, pl.Tdec = [.decoder k n] ∧ wlpReadout lk r (e pl.d).val = some (key, k, p) ∧
        (RTree.readout key k p 0).toCTree r'.program nm' = .decoder k n := by
    rcases hro with ⟨h₁, h₂⟩ | ⟨k, p, h₁, h₂, h₃⟩
    · exact .inl ⟨h₂, by simp [wlpReadout, h₁], noEquality_not_copy _ _ th hthne⟩
    · obtain ⟨hpl, h₃⟩ := h₃
      refine .inr ⟨r.freshKey, k, p, pl.n, h₂, by simp [wlpReadout, h₁], ?_⟩
      refine toCTree_leafNaming_readout nm r.freshKey pl.n σ r'.program k p ?_
      rw [hp, ← List.append_assoc, WordProgram.word_append _ _ hpl, h₃, List.length_map]
  obtain ⟨hcz, hcross, hhubM⟩ := wlp_hub_facts inv dat e hvs hT.vertexKeys hs' hth (wlpReadout lk r (e pl.d).val)
    hdec (c.C.shore (c.lpKi pl))
  have hfr₀ : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val) := hfr
  have hIntRel : List.Forall₂ (FringeRel Kt r.program nm) (c.lpInterval pl) (r.leafInterval (e pl.d).val) := by
    obtain ⟨wU, hwU, hrootU, hmU⟩ := wlp_vertex_of_state hvs dat.memU
    have e₁ : r.vertexTreeAt (e pl.d).val = wU.2 := by
      rw [show (e pl.d).val = wU.1 from hrootU]; exact vertexTreeAt_of_mem hT.vertexKeys hwU
    have e₂ : CTree.stripMarks pl.Tu = pl.Tu := by
      have hl := (dat.u_legs inv).2
      exact CTree.stripMarks_of_not (by rw [hl]; simp) (by rw [hl]; simp)
    have hTu : CTree.Matches Kt (c.C.shore pl.d) pl.Tu ((r.vertexTreeAt (e pl.d)).toCTree r.program nm) := by
      rw [e₁]
      have := hmU
      simp only [stripV, OState.lpU, e₂] at this
      exact this
    unfold OState.lpInterval Record.leafInterval
    rw [show r.graph.R (e pl.d) = (e (c.S.right pl.d)).val from (hR _).symm,
      show r.graph.L (e pl.d) = (e (c.S.left pl.d)).val from (hL _).symm]
    exact List.rel_append (hfr₀ _) (List.Forall₂.cons ⟨hSh pl.d, hSh pl.d ▸ hTu⟩ (hfr₀ _))
  have hIntTrees : ∀ t ∈ r.leafInterval (e pl.d).val, t.2 ∈ r.trees := fun t ht => by
    unfold Record.leafInterval at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact mem_trees_of_stretchAt ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact mem_trees_of_vertex hT.leafTree
    · exact mem_trees_of_stretchAt ht
  have hshR : r.graph.shadedAt (r.graph.R (r.graph.leafKi (e pl.d).val)) = true := by
    rw [kie, show r.graph.R (e (c.lpKi pl)) = (e (c.S.right (c.lpKi pl))).val from (hR _).symm]
    obtain ⟨Fr', hFr⟩ := dat.shapeF inv
    have hm : c.S.right (c.lpKi pl) ∈ (c.S.right pl.d :: c.S.left pl.d :: pl.Fr) := by rw [hFr]; simp
    have := (inv.records.blackCycle _ dat.memF).2 _ hm
    show r.graph.shaded.getD _ false = true
    rw [← hC]; exact this
  set Fv := (r.vertexTrees.filter fun v => !decide (v.1 ∈ [r.graph.leafR₂ (e pl.d).val, (e pl.d).val])).map Prod.snd
    with hFv
  set Ok := ((r.graph.leafKept (e pl.d).val).flatMap r.stretchAt).map Prod.snd with hOk
  set It := (r.leafInterval (e pl.d).val).map Prod.snd with hIt
  set hubT := r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val) with hhubT
  have hperm : r.rtrees.Perm (hubT :: (Fv ++ Ok ++ It)) := by
    refine (wlpStep_rtrees_perm hI h hT.fromMap hT.dart hT.leafL hT.vertexKeys hT.leafTree hT.noStretch
      hT.keepBefore.1 hshR hs).trans (List.Perm.cons _ ?_)
    rw [List.append_assoc]
    exact List.Perm.append_left _ (wlp_leafStretches_split hT hshR)
  have hrt' : r'.rtrees.Perm (hubAfter (wlpReadout lk r (e pl.d).val) th :: (Fv ++ Ok ++ It)) := by
    rw [wlpStep_rtrees h hs, List.append_assoc]
    exact List.Perm.cons _ (List.Perm.append_left _ (wlp_leafStretches_split hT hshR))
  have hsubT : ∀ t ∈ Fv ++ Ok ++ It, t ∈ r.trees := fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        exact mem_trees_of_vertex (List.mem_filter.mp hw).1
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hw
        exact mem_trees_of_stretchAt hi
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      exact hIntTrees w hw
  have hroN : (wlpReadout lk r (e pl.d).val = none ∧ pl.n = []) ∨ ∃ key k p,
      wlpReadout lk r (e pl.d).val = some (key, k, p) ∧ (RTree.readout key k p 0).toCTree r'.program nm' =
        .decoder k pl.n := by
    rcases hdec with ⟨h₁, h₂, -⟩ | ⟨key, k, p, n, h₁, h₂, h₃⟩
    · refine .inl ⟨h₂, ?_⟩
      rcases dat.dec with ⟨-, hn, -⟩ | ⟨dd, -, hT', -⟩
      · exact hn
      · rw [h₁] at hT'; exact absurd hT' (by simp)
    · rcases dat.dec with ⟨hT', -, -⟩ | ⟨dd, -, hT', -⟩
      · rw [h₁] at hT'; exact absurd hT' (by simp)
      · rw [h₁] at hT'
        simp only [List.cons.injEq, CTree.decoder.injEq, and_true] at hT'
        obtain ⟨-, rfl⟩ := hT'
        exact .inr ⟨key, k, p, h₂, h₃⟩
  refine ⟨e', hdim, ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, ?_, fun y => ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hgL, he', he']; exact hL₀ y
  · rw [hgR, he', he']; exact hR₀ y
  · rw [hgS, he']; exact hS₀ y
  · rw [hgC, he']; exact hC₀ y
  · -- the names of the shaded corners
    have hkir : c.S.left⁻¹ (c.S.right pl.d) ≠ c.S.right (c.S.left pl.d) := by
      have hnd := (dat.cyc_h inv).nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact fun h => hnd.1.2.1 h.symm
    have hb : c.black ((move.cut c.C).flag y) = true := by
      rw [← c.onCut_black (move.cut c.C) (c.lpData Kt move)]; exact hy
    rw [hgN, he', leafGraph_cornerNames e hL hR move hkir e₀ he₀ y]
    show c.lpCname pl ((move.cut c.C).flag y) = _
    unfold OState.lpCname
    split_ifs with hk
    · rw [show (move.cut c.C).flag y = c.lpKi pl from hk, Function.update_self]
      exact hN _ (dat.black_r₂ inv)
    · rw [Function.update_of_ne (show (move.cut c.C).flag y ≠ c.lpKi pl from hk)]
      exact hN _ hb
  · -- the trees of the vertices
    rw [hv]
    refine wlp_verts inv dat move e hL hR hvs e' (fun y => by rw [he']; exact he₀ y) r'.program nm' _ hhubM
      fun w hw h₁ h₂ => tree_fix w.2 (mem_trees_of_vertex hw) fun x hx hxI => ?_
    rw [r₂e] at h₂
    exact wlp_rest_legs_off inv dat hvs hw h₁ h₂ x hx
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hxI)))
  · -- the fringes
    have hfr' : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val) := hfr
    obtain ⟨wU, hwU, hrootU, hmU⟩ := wlp_vertex_of_state hvs dat.memU
    have hTu : CTree.Matches Kt (c.C.shore pl.d) pl.Tu ((r.vertexTreeAt (e pl.d)).toCTree r.program nm) := by
      have e₁ : r.vertexTreeAt (e pl.d).val = wU.2 := by
        rw [show (e pl.d).val = wU.1 from hrootU]; exact vertexTreeAt_of_mem hT.vertexKeys hwU
      rw [e₁]
      have e₂ : CTree.stripMarks pl.Tu = pl.Tu := by
        have hl := (dat.u_legs inv).2
        exact CTree.stripMarks_of_not (by rw [hl]; simp) (by rw [hl]; simp)
      have := hmU
      simp only [stripV, OState.lpU, e₂] at this
      exact this
    have hsR : r.graph.shadedAt (e (c.S.right (c.lpKi pl))).val = true := by
      obtain ⟨Fr', hFr⟩ := dat.shapeF inv
      have hm : c.S.right (c.lpKi pl) ∈ (c.S.right pl.d :: c.S.left pl.d :: pl.Fr) := by
        rw [hFr]; simp
      have := (inv.records.blackCycle _ dat.memF).2 _ hm
      show r.graph.shaded.getD _ false = true
      rw [← hC]
      exact this
    have hun : ∀ x, r.graph.shadedAt (e x).val = false → r.stretchAt (e x).val = [] := by
      intro x hx
      unfold Record.stretchAt
      cases hl : r.stretches.lookup (e x).val with
      | none => rfl
      | some v =>
        have := hI.stretchesShaded _ (mem_of_lookup_some hl)
        exact absurd this (by simp only [DartCode.shadedAt] at hx; rw [hx]; decide)
    rw [hst, he']
    refine wlp_fringes move e hL hR hfr' hTu (hSh pl.d) e₀ he₀ hsR hun r'.program nm'
      (fun x h₁ h₂ t ht => tree_fix t.2 (mem_trees_of_stretchAt ht) fun z hz hzI =>
        wlp_stretch_legs_off inv dat hfr' hC hI.stretchesShaded h₁ h₂ ht z hz
          (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hzI))))
      (fun t ht => tree_eq t.2 ?_) y
    unfold Record.leafInterval at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact mem_trees_of_stretchAt ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact mem_trees_of_vertex hT.leafTree
    · exact mem_trees_of_stretchAt ht
  · -- the faces
    have hfr' : ∀ x, List.Forall₂ (FringeRel Kt r.program nm) (c.fringes x) (r.stretchAt (e x).val) := hfr
    set ki := r.graph.leafKi (e pl.d).val with hkidef
    set S := r.stretchItems (r.graph.R ki) with hSdef
    set newI := r.wlpNew lk (e pl.d).val with hnewI
    set x := wlpContent ops lk r (e pl.d).val U newI with hxdef
    obtain ⟨-, ⟨me, hme⟩⟩ := wlpContent_ext ops lk r (e pl.d).val U newI
    have hext : r.Extends r' := ⟨⟨_, hp⟩, ⟨lk.exprs r (e pl.d).val ++ me, by
      rw [hexprs, hme, List.append_assoc]⟩⟩
    have hnodeEq : ∀ n, nodeValue K r' n = nodeValue K x.1 n := fun n => by
      unfold nodeValue; rw [hprog, hexprs]
    have hRki : r.graph.R ki = (e (c.S.right (c.lpKi pl))).val := by
      show r.graph.R (r.graph.leafKi (e pl.d).val) = _
      rw [show r.graph.leafKi (e pl.d).val = (e (c.lpKi pl)).val from leafKi_enum e hL hR pl.d]
      exact (hR _).symm
    -- the legs of old items
    have hlegsOld : ∀ F ∈ r.faces, ∀ its ∈ F.2.1, ∀ l : List RItem, (∀ it ∈ l, it ∈ its) →
        readingLegs r'.program nm' l = (readingLegs r.program nm l).map σ := fun F hF its hits l hl => by
      rw [hp]; exact readingLegs_wlp hI.treesBelow hI.itemsOfTrees _ nm pl.n σ hF hits l hl
    have hfixL : ∀ F ∈ r.faces, ∀ (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
        FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd →
        L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces → ∀ its ∈ F.2.1, ∀ l : List RItem, (∀ it ∈ l, it ∈ its) →
        readingLegs r'.program nm' l = readingLegs r.program nm l := fun F hF L R rd hf hL its hits l hl => by
      rw [hlegsOld F hF its hits l hl]
      exact map_of_fix fun z hz => renameTo_of_not_mem fun hzI =>
        faceMatch_not_petal inv dat hf hL its hits z (readingLegs_sub _ _ hl hz) (List.mem_append_right _ hzI)
    -- the interval
    have hIntItems : ∀ it ∈ (r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems),
        it.node < r.program.length ∧ it.key ≠ r.freshKey := fun it hit => by
      obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp hit
      exact ⟨RTree.ritems_node_below t.2 (hI.treesBelow _ (hIntTrees t ht)) it hit',
        fun hk => freshKey_not_mem r (hIntTrees t ht) (hk ▸ RTree.key_of_ritems t.2 it hit')⟩
    have hIntLegs : readingLegs r.program nm ((r.leafInterval (e pl.d).val).flatMap (fun t => t.2.ritems)) =
        intervalLegs (c.lpInterval pl) :=
      stretch_readingLegs hIntRel fun t ht => hI.fit _ (hIntTrees t ht)
    have hnew : readingLegs r'.program nm' newI = pl.y' ++ pl.n := by
      rw [hnewI, Record.wlpNew, readingLegs_app]
      congr 1
      · rw [hp, readingLegs_leafNaming _ _ nm _ pl.n σ _ hIntItems, hIntLegs]
        have nd := dat.del_nodup inv
        exact map_renameTo _ _ (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 (dat.len_y' inv).symm
      · rcases hro with ⟨h₁, h₂⟩ | ⟨k, p, h₁, h₂, hpl, h₃⟩
        · have hn : pl.n = [] := by
            rcases dat.dec with ⟨-, hn, -⟩ | ⟨dd, -, hT', -⟩
            · exact hn
            · rw [h₂] at hT'; exact absurd hT' (by simp)
          simp [wlpReadout, h₁, readoutItems, hn, readingLegs]
        · simp only [wlpReadout, h₁, Option.map_some, readoutItems]
          refine readout_readingLegs _ nm _ pl.n σ p ?_
          rw [hp, ← List.append_assoc, WordProgram.word_append _ _ hpl, h₃, List.length_map]
    -- the face beyond: the entries
    have hS : readingLegs r.program nm S = c.deco.fringeLegs (c.S.right (c.lpKi pl)) := by
      show readingLegs r.program nm ((r.stretchAt (r.graph.R ki)).flatMap fun t => t.2.ritems) = _
      rw [hRki]
      exact stretch_readingLegs (hfr' _) fun t ht => hI.fit _ (mem_trees_of_stretchAt ht)
    have hBE : ∀ F ∈ r.faces, ki ∈ F.1 → ∀ (L : List Dt) (R : List ℕ → ℂ)
        (rd : List SymPlGH.Decision.Even.Open.Item),
        FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd →
        L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces →
        ∃ (hi : F.1.idxOf ki < F.2.1.length),
          (∀ (k : ℕ) (hk : k < F.2.1.length), k ≠ F.1.idxOf ki →
            readingLegs r'.program nm' (dropSide U true F.2.1[k]) = readingLegs r.program nm F.2.1[k]) ∧
          ∃ Rest, readingLegs r.program nm F.2.1[F.1.idxOf ki] =
              c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ stackSecond pl.ps ++ Rest ∧
            readingLegs r'.program nm' ((fun en => en.take S.length ++ newI ++ en.drop S.length)
              (dropSide U true F.2.1[F.1.idxOf ki])) =
              c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ (pl.y' ++ pl.n) ++ Rest := by
      intro F hF hk L R rd hf hL
      obtain ⟨hi, rest, hX⟩ := beyond_entry_shape hI.facesNodup.1 hI.facesNodup.2.2 hI.entriesStart hFU hF hk
      exact ⟨hi, wlp_beyond_entry_legs F.2.1 _ hi U S rest newI hX (face_keySide_nodup hI.keyed hF)
        (readingLegs r.program nm) (readingLegs r'.program nm') (readingLegs_app _ _) (readingLegs_app _ _)
        (fun l ⟨its, hits, hl'⟩ => hfixL F hF L R rd hf hL its hits l hl') _ _ _ hS (far_readingLegs hcross) hnew⟩
    refine wlp_faces inv dat move e hL hR hdim hfold e' (fun y => by rw [he']; exact he₀ y) (dropSide U true)
      (fun en => en.take S.length ++ newI ++ en.drop S.length) x.2.node ?_
      (fun F hF hd j hj => ⟨hI.facesNodup.2.1 F hF j hj, hkp F hF hd j hj⟩) hI.facesNodup.2.2 ?_ ?_ ?_ ?_
      ((wlpEVal K lk r (e pl.d).val).tgt.drop (pl.y'.length + pl.n.length)) hEw
      (fun z => (wlpEVal K lk r (e pl.d).val).f z []) hEf ?_
      (fun outer inner h => by rw [Record.outerDarts, h] at hdout; exact hdout)
    · -- the faces of the record after the move
      rw [hfaces, ← kie]
      refine List.filterMap_congr rfl fun F hF => ?_
      by_cases h₁ : (e pl.d).val ∈ F.1
      · simp [h₁]
      · by_cases h₂ : ki ∈ F.1
        · rw [if_neg h₁, if_neg h₁, if_pos h₂, if_pos h₂, faceWith_eq hI.facesNodup.1 hF h₂]
        · rw [if_neg h₁, if_neg h₁, if_neg h₂, if_neg h₂]
    · -- untouched faces
      intro F hF hd hk L R rd hf hL
      refine ⟨fun its hits => hfixL F hF L R rd hf hL its hits its fun _ h => h, ?_⟩
      funext l
      unfold contentMap
      rw [nodeValue_extend hK hext hI.backward hI.exprsBelow F.2.2 (content_lt_wlp hI.contentItems hF)]
    · intro F hF hk L R rd hf hL
      rw [← kie] at hk ⊢
      obtain ⟨-, h₁, -⟩ := hBE F hF hk L R rd hf hL
      exact h₁
    · intro F hF hk L R rd hf hL
      rw [← kie] at hk ⊢
      obtain ⟨hi, -, h₂⟩ := hBE F hF hk L R rd hf hL
      exact fun _ => h₂
    · intro F hF hk L R rd hf hL Pre Suf h'
      exact wlp_beyond_nodup inv dat hf hL Pre _ Suf h'
    · -- the content of the face beyond
      intro F hF hk Pre Suf hPre hOL hNL l hl
      rw [← kie] at hk hPre
      have hfw := faceWith_eq hI.facesNodup.1 hF hk
      obtain ⟨hi, rest, hX⟩ := beyond_entry_shape hI.facesNodup.1 hI.facesNodup.2.2 hI.entriesStart hFU hF hk
      have hsplitR := faceReading_beyond_split hfw hi hX
      have hfaceIt : ∀ it ∈ Record.faceReading F, it.node < r.program.length := fun it hit =>
        (item_node_key hI.treesBelow hI.itemsOfTrees (List.mem_flatMap.mpr ⟨F, hF, by
          obtain ⟨its, hits, hit'⟩ := List.mem_flatten.mp hit
          exact List.mem_flatten.mpr ⟨its, List.mem_reverse.mp hits, hit'⟩⟩)).1
      have hPreL : readingLegs r.program nm (r.wlpPre (e pl.d).val) = Pre := by
        rw [hPre]; unfold Record.wlpPre
        rw [hfw, readingLegs_app, readingLegs_flatten, List.map_reverse, hS]
      have hSufL : readingLegs r.program nm (r.wlpSuf (e pl.d).val U) = Suf := by
        have h₀ := hOL
        rw [hsplitR, readingLegs_app, readingLegs_app, hPreL, far_readingLegs hcross] at h₀
        exact List.append_cancel_left h₀
      have huL : wlpULen r.program U = (stackSecond pl.ps).length := by
        rcases U with _ | ⟨k, p, inv⟩
        · rw [hcross.2.2]; rfl
        · rw [hcross.2.2, length_names, length_crossWord]; rfl
      set ws := r.program ++ lk.prog r (e pl.d).val with hws
      have hp' : r'.program = ws ++ mx := by rw [hp, hws, List.append_assoc]
      have hnewNodes : ∀ it ∈ newI, it.node < ws.length := fun it hit => by
        rw [hnewI, Record.wlpNew] at hit
        rcases List.mem_append.mp hit with hit | hit
        · have := (hIntItems it hit).1; rw [hws, List.length_append]; omega
        · rcases hro with ⟨h₁, -⟩ | ⟨k, p, h₁, -, hpl, -⟩
          · simp [wlpReadout, h₁, readoutItems] at hit
          · simp only [wlpReadout, h₁, Option.map_some, readoutItems, List.mem_singleton] at hit
            subst hit; exact hpl
      have hnewL : (readingLegs ws nm' newI).length = pl.y'.length + pl.n.length := by
        rw [← readingLegs_progExt ws mx nm' newI hnewNodes, ← hp', hnew, List.length_append]
      have hSufNodes : ∀ it ∈ r.wlpSuf (e pl.d).val U, it.node < r.program.length := fun it hit =>
        hfaceIt it (by rw [hsplitR]; exact List.mem_append_right _ hit)
      have hSufLen : (readingLegs ws nm' (r.wlpSuf (e pl.d).val U)).length = Suf.length := by
        rw [readingLegs_length_naming ws nm' nm, hws, readingLegs_progExt _ _ nm _ hSufNodes, hSufL]
      have hpre : ∀ it ∈ r.wlpPre (e pl.d).val, it.node < r.program.length := fun it hit =>
        hfaceIt it (by rw [hsplitR]; exact List.mem_append_left _ (List.mem_append_left _ hit))
      have hsuf : ∀ it ∈ newI ++ r.wlpSuf (e pl.d).val U, it.node < ws.length := fun it hit => by
        rcases List.mem_append.mp hit with hit | hit
        · exact hnewNodes it hit
        · have := hSufNodes it hit; rw [hws, List.length_append]; omega
      have hU : ∀ k p inv, U = some (k, p, inv) → p < r.program.length := by
        intro k p inv hU'
        subst hU'
        have hb := hTrees _ hhubmem
        rcases hubSplit_shape hs' with ht | ⟨-, ht⟩ <;> rw [ht] at hb
        · exact hb.1.1
        · exact hb.1
      have hρ : (r.faceWith ki).2.2 < r.exprs.length := by rw [hfw]; exact content_lt_wlp hI.contentItems hF
      have hV : (nodeValue K r F.2.2).tgt.length = Pre.length + (stackSecond pl.ps).length + Suf.length := by
        rw [content_tgt_length_wlp hI.typed hI.contentItems nm hF, hOL]; simp; omega
      have hlen_l : l.length = Pre.length + pl.y'.length + pl.n.length + Suf.length := by
        rw [hl.length_eq.symm]; simp; omega
      have hEl' : (wlpEVal K lk r (e pl.d).val).tgt.length =
          pl.y'.length + pl.n.length + (stackSecond pl.ps).length := hEl
      have hcl : itemsLetters ws newI + 2 * wlpULen r.program U ≤
          (wlpEVal K lk r (e pl.d).val).tgt.length + (nodeValue K r (r.faceWith ki).2.2).tgt.length := by
        rw [itemsLetters_eq_legs ws nm', hnewL, huL, hEl', hfw, hV]; omega
      have A := wlpContent_val ops hK lk r (e pl.d).val U newI hI.backward hI.exprsBelow hlkB hlkE hρ hEn hpre hsuf hU
        hcl
      change (nodeValue K x.1 x.2.node).Agree (NVal.rotateOut
        (itemsString ws ((newI ++ r.wlpSuf (e pl.d).val U).map r.wlpItemPair)).length
        (NVal.closeOut K.A.dim (itemsLetters ws newI) (wlpULen r.program U)
          ((wlpEVal K lk r (e pl.d).val).tensor (NVal.rotateOut
            (itemsString r.program ((r.wlpPre (e pl.d).val).map r.wlpItemPair)).length
            (nodeValue K r (r.faceWith ki).2.2))))) at A
      have hk₁ : (itemsString r.program ((r.wlpPre (e pl.d).val).map r.wlpItemPair)).length = Pre.length := by
        rw [itemsString_length_legs r.program nm, hPreL]
      have hk₂ : itemsLetters ws newI = pl.y'.length + pl.n.length := by rw [itemsLetters_eq_legs ws nm', hnewL]
      have hk₃ : (itemsString ws ((newI ++ r.wlpSuf (e pl.d).val U).map r.wlpItemPair)).length =
          pl.y'.length + pl.n.length + Suf.length := by
        rw [itemsString_length_legs ws nm', readingLegs_app, List.length_append, hnewL, hSufLen]
      have hlA : l.length = (nodeValue K x.1 x.2.node).tgt.length := by
        rw [A.2.1]
        simp only [NVal.rotateOut, NVal.closeOut, NVal.tensor, List.length_append, List.length_drop,
          List.length_take]
        rw [hEl', hfw, hV, hk₁, hk₂, huL, hlen_l]
        omega
      unfold contentMap
      rw [hnodeEq, A.2.2 l [] hlA, hk₃, hk₂, huL, hk₁, hfw]
      rw [wlp_content_at K.A.dim _ _ _ _ _ (stackSecond pl.ps).length Pre.length pl.y'.length pl.n.length
        Suf.length rfl rfl rfl hEl' hV l hlen_l, hdim]
  · -- the letters
    have hσ := ltr_wlpRename inv dat (c := c) (pl := pl)
    obtain ⟨wH, hwH, hrootH, -⟩ := wlp_vertex_of_state hvs dat.mem_h
    have hwH₂ : wH.2 = hubT := by
      rw [hhubT, r₂e, show (e (c.lpR₂ pl)).val = wH.1 from hrootH, vertexTreeAt_of_mem hT.vertexKeys hwH]
    have hshoreOld : r.graph.shore.getD wH.1 false = c.C.shore (c.lpR₂ pl) := by
      rw [← hrootH]; exact (hSh _).symm
    obtain ⟨yK, hyK⟩ := dat.surv_hub inv move (x := c.lpKi pl) List.mem_cons_self
    have hshoreNew : r'.graph.shore.getD (r.graph.leafRank (e pl.d).val (r.graph.leafKi (e pl.d).val)) false =
        c.C.shore (c.lpR₂ pl) := by
      rw [hgS, show r.graph.leafRank (e pl.d).val (r.graph.leafKi (e pl.d).val) = (e₀ yK).val by
        rw [he₀ yK]; show _ = r.graph.leafRank _ (e ((move.cut c.C).flag yK)).val; rw [hyK, kie], ← hS₀ yK]
      exact ((move.cut c.C).shore yK).trans (by rw [hyK]; exact dat.shore_ki inv)
    have holdHub : ∀ a ∈ (hubT.toCTree r.program nm).legs.zip ((hubT.toCTree r.program nm).word
        (Kt.strand (c.C.shore (c.lpR₂ pl)))), c.ltr a.1 = a.2 := by
      have := hlet (r.graph.shore.getD wH.1 false, wH.2.toCTree r.program nm)
        (List.mem_append_left _ (List.mem_map_of_mem hwH))
      rw [hwH₂, hshoreOld] at this
      exact this
    -- the letters of the further legs of the hub
    have hthLet : ∀ a ∈ (th.toCForest r.program nm).legs.zip ((th.toCForest r.program nm).word
        (Kt.strand (c.C.shore (c.lpR₂ pl)))), c.ltr a.1 = a.2 := by
      rcases hubSplit_shape hs with ht | ⟨rfl, -⟩
      · rw [ht] at holdHub
        refine zip_letters_right c.ltr ?_ holdHub
        rcases U with _ | ⟨k, p, inv'⟩
        · rfl
        · simp [RTree.toCTree, hubFirst, CTree.legs, CTree.word, length_names, Decision.Even.Open.length_dualWord]
      · intro a ha; simp [RForest.toCForest, CForest.legs] at ha
    refine wlp_letters h pl.n σ c.ltr hσ hI.backward hI.treesBelow ?_ hlet ?_ ⟨_, hT.leafTree, rfl, rfl⟩
    · intro w hw h₁ h₂
      obtain ⟨u, hu, hroot, -⟩ := wlp_state_of_vertex hvs hw
      rw [r₂e] at h₂
      have hur : u ∈ pl.restV := by
        rw [dat.verts] at hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd hroot.symm (by simpa [stripV, OState.lpH] using h₂)
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd hroot.symm (by simpa [stripV, OState.lpU] using h₁)
        · exact hu
      rw [← show (e u.root).val = w.1 from hroot]
      exact ⟨(e u.root).isLt, (leafKeep_iff e hL hR move u.root).1
        (dat.surv_rest inv move hur (x := u.root) List.mem_cons_self)⟩
    · intro th₀ U₀ cz₀ hs₀ a ha
      rw [hs] at hs₀
      simp only [Option.some.injEq, Prod.mk.injEq] at hs₀
      obtain ⟨rfl, rfl, rfl⟩ := hs₀
      rw [hshoreNew, hubAfter_toCTree_legs _ _ pl.n th _ hroN, hubAfter_toCTree_word _ _ _ pl.n th _ hroN, hth] at ha
      rcases hroN with ⟨h₁, h₂⟩ | ⟨key, k, p, h₁, h₂⟩
      · rw [h₁, h₂] at ha
        exact hthLet a (by simpa [wlpRoWord] using ha)
      · rw [h₁] at ha
        have hdk : Kt.decWord (c.C.shore (c.lpR₂ pl)) k = pl.n.map c.ltr := by
          rcases hdec with ⟨-, h₃, -⟩ | ⟨key', k', p', n', hT₁, h₃, -⟩
          · rw [h₁] at h₃; exact absurd h₃ (by simp)
          · rw [h₁] at h₃
            simp only [Option.some.injEq, Prod.mk.injEq] at h₃
            obtain ⟨-, rfl, -⟩ := h₃
            rcases dat.dec with ⟨hT', -, -⟩ | ⟨dd, -, hT', hw, -⟩
            · rw [hT₁] at hT'; exact absurd hT' (by simp)
            · rw [hT₁] at hT'
              simp only [List.cons.injEq, CTree.decoder.injEq, and_true] at hT'
              obtain ⟨rfl, rfl⟩ := hT'
              exact hw
        refine zip_letters_join c.ltr ?_ ?_ hthLet a ha
        · show pl.n.length = (Kt.decWord (c.C.shore (c.lpR₂ pl)) k).length
          rw [hdk, List.length_map]
        · show ∀ a ∈ pl.n.zip (Kt.decWord (c.C.shore (c.lpR₂ pl)) k), c.ltr a.1 = a.2
          rw [hdk]; exact zip_letters_map c.ltr pl.n
  · -- the readout leaves
    have hσ := ltr_wlpRename inv dat (c := c) (pl := pl)
    refine wlp_readoutWords h pl.n σ c.ltr hσ hI.treesBelow hrw ?_ ⟨_, hT.leafTree, rfl, rfl⟩
    intro th₀ U₀ cz₀ hs₀ o ho
    rw [hs] at hs₀
    simp only [Option.some.injEq, Prod.mk.injEq] at hs₀
    obtain ⟨rfl, rfl, rfl⟩ := hs₀
    rw [hubAfter_readoutLeaves] at ho
    rcases List.mem_append.mp ho with ho | ho
    · rcases hro with ⟨h₁, -⟩ | ⟨k, p, h₁, -, hpl, h₃⟩
      · simp [wlpReadout, h₁, wlpRoLeaves] at ho
      · simp only [wlpReadout, h₁, Option.map_some, wlpRoLeaves, List.mem_singleton] at ho
        subst ho
        have hw : r'.program.word p = pl.n.map c.ltr := by
          rw [hp, ← List.append_assoc, WordProgram.word_append _ _ hpl, h₃]
        simp only
        rw [hw, List.length_map]
        simp only [names, leafNaming, if_true, Nat.zero_add]
        refine List.ext_getElem (by simp) fun j h₁' h₂' => ?_
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₂')]
    · have hoT : o ∈ hubT.readoutLeaves := by
        rcases hubSplit_shape hs with ht | ⟨rfl, -⟩
        · rw [ht]
          rcases U with _ | ⟨k, p, inv'⟩ <;> simp [RTree.readoutLeaves, RForest.readoutLeaves, hubFirst, ho]
        · simp [RForest.readoutLeaves] at ho
      obtain ⟨wH, hwH, hrootH, -⟩ := wlp_vertex_of_state hvs dat.mem_h
      have hwH₂ : wH.2 = hubT := by
        rw [hhubT, r₂e, show (e (c.lpR₂ pl)).val = wH.1 from hrootH, vertexTreeAt_of_mem hT.vertexKeys hwH]
      have hmemT : hubT ∈ r.trees := hwH₂ ▸ mem_trees_of_vertex hwH
      have hmemR : hubT ∈ r.rtrees := List.mem_append_left _ (hwH₂ ▸ List.mem_map_of_mem hwH)
      have := readoutWords_old (more := lk.prog r (e pl.d).val ++ mx) (n := pl.n) hσ hmemT (hTrees _ hmemT)
        (hrw hubT hmemR) o hoT
      rw [hp]; exact this
  · -- the legs
    set T := fun t : RTree => t.toCTree r.program nm with hT₀
    have hhubL : (T hubT).legs = stackFirst pl.ps ++ stackSecond pl.ps ++ (th.toCForest r.program nm).legs := by
      rcases hubSplit_shape hs with ht | ⟨rfl, ht⟩
      · rw [hT₀]; simp only; rw [ht]
        rcases U with _ | ⟨k, p, inv'⟩
        · rw [hcross.2.1, hcross.2.2]; simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.legs, CForest.legs]
        · rw [hcross.2.1, hcross.2.2]; simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.legs, CForest.legs]
      · rw [hT₀]; simp only; rw [ht]
        rcases U with _ | ⟨k, p, inv'⟩
        · rw [hcross.2.1, hcross.2.2]; simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.legs, CForest.legs]
        · rw [hcross.2.1, hcross.2.2]; simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.legs, CForest.legs]
    have hIL : (It.map T).flatMap CTree.legs = intervalLegs (c.lpInterval pl) := by
      rw [hIt, List.map_map, List.flatMap_map]
      exact fringe_tree_legs hIntRel
    set thL := (th.toCForest r.program nm).legs with hthLdef
    set O := (Fv.map T).flatMap CTree.legs ++ (Ok.map T).flatMap CTree.legs with hOdef
    have h₀ : c.legs.Perm (stackFirst pl.ps ++ stackSecond pl.ps ++ thL ++ intervalLegs (c.lpInterval pl) ++ O) := by
      refine hlegs.trans ?_
      rw [ctrees_eq_rtrees_map, List.flatMap_map]
      refine (List.Perm.flatMap_right _ hperm).trans ?_
      rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append]
      have e₁ : hubT.toCTree r.program nm = T hubT := rfl
      have eF : (Fv.flatMap fun t => (t.toCTree r.program nm).legs) = (Fv.map T).flatMap CTree.legs :=
        (List.flatMap_map _ _ _).symm
      have eO : (Ok.flatMap fun t => (t.toCTree r.program nm).legs) = (Ok.map T).flatMap CTree.legs :=
        (List.flatMap_map _ _ _).symm
      have eI : (It.flatMap fun t => (t.toCTree r.program nm).legs) = (It.map T).flatMap CTree.legs :=
        (List.flatMap_map _ _ _).symm
      rw [e₁, hhubL, eF, eO, eI, hIL]
      exact List.perm_iff_count.mpr fun z => by simp only [List.count_append, hOdef]; omega
    have hnd : (stackFirst pl.ps ++ stackSecond pl.ps ++ thL ++ intervalLegs (c.lpInterval pl) ++ O).Nodup :=
      h₀.nodup_iff.mp inv.legs_nodup
    have hσI : (intervalLegs (c.lpInterval pl)).map σ = pl.y' := by
      have nd := dat.del_nodup inv
      exact map_renameTo _ _ (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1 (dat.len_y' inv).symm
    have hP := wlp_legs_perm c.legs (stackFirst pl.ps) (stackSecond pl.ps) thL (intervalLegs (c.lpInterval pl)) O
      pl.y' pl.n σ h₀ hnd hσI fun z hz => renameTo_of_not_mem hz
    show (c.legs.filter (fun m => decide (m ∉ stackFirst pl.ps ++ stackSecond pl.ps ++ intervalLegs (c.lpInterval pl))) ++
      (pl.y' ++ pl.n)).Perm _
    refine hP.trans ?_
    rw [ctrees_eq_rtrees_map, List.flatMap_map]
    refine List.Perm.trans ?_ (List.Perm.flatMap_right _ hrt').symm
    rw [List.flatMap_cons, hubAfter_toCTree_legs _ _ pl.n th _ hroN, hth]
    have hThL : thL = (CForest.ofList pl.Th).legs := by
      have e₀ := (wlp_hub_old dat e hvs hT.vertexKeys).1.legs
      rw [CTree.legs_stripMarks, OState.lpH_legs, ← r₂e] at e₀
      have e₁ : (T hubT).legs = (hubT.toCTree r.program nm).legs := rfl
      rw [← e₁, hhubL] at e₀
      exact (List.append_cancel_left e₀).symm
    have hthfix : thL.map σ = thL := map_of_fix fun z hz => renameTo_of_not_mem fun hzI =>
      dat.th_off inv (hThL ▸ hz) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hzI)))
    rw [hthfix]
    have hrest : (Fv ++ Ok ++ It).flatMap (fun t => (t.toCTree r'.program nm').legs) =
        ((Fv.map T).flatMap CTree.legs ++ (Ok.map T).flatMap CTree.legs ++ intervalLegs (c.lpInterval pl)).map σ := by
      rw [← hIL, ← List.flatMap_append, ← List.flatMap_append, ← List.map_append, ← List.map_append,
        List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun t ht => ?_
      rw [tree_eq t (hsubT t ht), CTree.legs_mapLegs]
    rw [hrest]
    exact List.perm_iff_count.mpr fun z => by simp only [hOdef, hthLdef, List.map_append, List.count_append]; omega
  · -- the corners
    set T := fun t : RTree => t.toCTree r.program nm with hT₀
    set thK := (th.toCForest r.program nm).leaves
    have hhubK : (T hubT).leaves = cz :: thK := by
      rcases hubSplit_shape hs with ht | ⟨rfl, ht⟩
      · rw [hT₀]; simp only; rw [ht]
        rcases U with _ | ⟨k, p, inv'⟩ <;>
          simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.leaves, CForest.leaves, thK]
      · rw [hT₀]; simp only; rw [ht]
        rcases U with _ | ⟨k, p, inv'⟩ <;>
          simp [RTree.toCTree, hubFirst, RForest.toCForest, CTree.leaves, CForest.leaves, thK]
    have hIK : (It.map T).flatMap CTree.leaves = [] := by
      rw [hIt, List.map_map, List.flatMap_map]
      exact fringe_tree_leaves hIntRel fun f hf => (dat.interval_ok inv f hf).1
    set K := (Fv.map T).flatMap CTree.leaves ++ (Ok.map T).flatMap CTree.leaves
    set roots := pl.restV.map fun v => c.cname v.root
    have hrootsOld : c.strip.verts.map (fun v => c.strip.cname v.root) =
        c.cname (c.lpR₂ pl) :: c.cname pl.d :: roots := by
      rw [strip_verts, dat.verts]
      simp only [List.map_cons, List.map_map, stripV, OState.lpH, OState.lpU, roots]
      rfl
    have h₀ : c.corners.Perm (cz :: thK ++ K ++ c.cname (c.lpR₂ pl) :: c.cname pl.d :: roots) := by
      refine hcor.trans ?_
      rw [hrootsOld, ctrees_eq_rtrees_map, List.flatMap_map]
      have e₁ : (r.rtrees.flatMap fun t => (t.toCTree r.program nm).leaves).Perm (cz :: thK ++ K) := by
        refine (List.Perm.flatMap_right _ hperm).trans ?_
        rw [List.flatMap_cons, List.flatMap_append, List.flatMap_append]
        have e₂ : (hubT.toCTree r.program nm).leaves = (T hubT).leaves := rfl
        have eF : (Fv.flatMap fun t => (t.toCTree r.program nm).leaves) = (Fv.map T).flatMap CTree.leaves :=
          (List.flatMap_map _ _ _).symm
        have eO : (Ok.flatMap fun t => (t.toCTree r.program nm).leaves) = (Ok.map T).flatMap CTree.leaves :=
          (List.flatMap_map _ _ _).symm
        have eI : (It.flatMap fun t => (t.toCTree r.program nm).leaves) = (It.map T).flatMap CTree.leaves :=
          (List.flatMap_map _ _ _).symm
        rw [e₂, hhubK, eF, eO, eI, hIK]
        simp [K, List.append_assoc]
      exact (e₁.append_right _).trans (by simp [List.append_assoc])
    have hc := wlp_corners_perm c.corners thK K roots cz (c.cname (c.lpR₂ pl)) (c.cname pl.d) h₀
    show ((c.corners.erase (c.cname (c.lpKi pl))).erase (c.cname pl.d)).Perm _
    rw [hcz]
    refine hc.trans ?_
    rw [lp_root_names inv dat move, ctrees_eq_rtrees_map, List.flatMap_map]
    refine List.Perm.symm ((List.Perm.append_right _ (List.Perm.flatMap_right _ hrt')).trans ?_)
    rw [List.flatMap_cons]
    rw [hubAfter_toCTree_leaves _ _ pl.n th _ hroN, hth]
    have hrestK : (Fv ++ Ok ++ It).flatMap (fun t => (t.toCTree r'.program nm').leaves) = K := by
      have e₃ : (Fv ++ Ok ++ It).flatMap (fun t => (t.toCTree r'.program nm').leaves) =
          ((Fv ++ Ok ++ It).map T).flatMap CTree.leaves := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun t ht => ?_
        rw [tree_eq t (hsubT t ht), CTree.leaves_mapLegs]
      rw [e₃, List.map_append, List.map_append, List.flatMap_append, List.flatMap_append, hIK, List.append_nil]
    rw [hrestK]

end Main

end SymPlGH.Paper.Section14Record
