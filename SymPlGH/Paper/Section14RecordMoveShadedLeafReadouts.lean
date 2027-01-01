module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafDenotes
public import SymPlGH.Paper.Section14RecordMoveShadedReadouts

/-!
# The readout leaves after the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon every readout leaf of a tree of the record after the move reads the string of its node on
its legs (`SLCase.Valid.readoutWords`): the trees kept stand for their old trees (`sl_stretch_keep`, `sl_vert_keep`),
and the new tree of the hub is the normal form of a tree whose readout leaves are those of the old tree of the hub and
of the hanging trees of the bigon on its side.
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

/-- **A hanging tree on a dart that survives the shaded doubled leaf stands for the same tree after the move**, on
any extension of the program and the naming after the move. -/
theorem sl_stretch_keep (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {y : D} (ha : Applies r .shadedLeaf (e y).val) {s₀ : ℕ × List (Bool × RTree)} (hs₀ : s₀ ∈ r.stretches)
    (hk : ubKeep r.graph (e y) s₀.1 = true) {g : Bool × RTree} (hg : g ∈ s₀.2) (zpx zpy zLx zLy : List ℕ)
    (more : WordProgram) :
    g.2.toCTree (r.program ++ more) (slNaming r (e y).val nm zpx zpy zLx zLy) = g.2.toCTree r.program nm := by
  set w := e.symm ⟨s₀.1, hrun.stretchesKeyed.2 s₀ hs₀⟩ with hw
  have hew : (e w).val = s₀.1 := by rw [hw, Equiv.apply_symm_apply]
  have hl : r.stretches.lookup (e w).val = some s₀.2 := by
    rw [hew]; exact lookup_of_mem_nodup hrun.stretchesKeyed.1 (by simpa using hs₀)
  obtain ⟨y', y₁, hy, hy'd, two, -, -, he₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, hC, -, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have hyy : y' = y := e.injective (Fin.ext hy'd)
  subst hyy
  have hJ : (r.sbParts (e y').val).J = (r.stretches.lookup (e (facePerm st.S y₁)).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₂ (e y'))).getD [] = _
    rw [hF, he₁]; rfl
  have hI' : (r.sbParts (e y').val).I = (r.stretches.lookup (e y₁).val).getD [] := by
    show (r.stretches.lookup (r.graph.sbE₁ (e y'))).getD [] = _
    rw [he₁]
  have hJI : stretchLegs r.program nm ((r.sbParts (e y').val).J ++ (r.sbParts (e y').val).I) =
      st.deco.fringeLegs (facePerm st.S y₁) ++ st.deco.fringeLegs y₁ := by
    rw [stretchLegs_append, hJ, hI', stretchLegs_lookup hd, stretchLegs_lookup hd]
  have hk' := (ubKeep_iff r.graph (e y') _).mp (hew ▸ hk)
  have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
  have hff : facePerm st.S (facePerm st.S y') = y' := by
    rw [hfy]
    show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
    rw [st.C.pairInvolutive]; exact hy.1.second_to_first
  have hz₁ : w ≠ y₁ ∧ w ≠ facePerm st.S y₁ := by
    have hFy : r.graph.F (e y') = (e (facePerm st.S y')).val := (hF y').symm
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨fun h => hk'.1 (by rw [h]), fun h => hk'.2.1 (by rw [h, hFy])⟩
    · exact ⟨fun h => hk'.2.1 (by rw [h, hFy]), fun h => hk'.1 (by rw [h, hff])⟩
  have hgt : g.2 ∈ r.trees := by
    unfold Record.trees
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mem_of_lookup' hl, List.mem_map_of_mem hg⟩)
  refine sl_toCTree_keep (hI := hrun) (d := (e y').val) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx)
    (zLy := zLy) more hgt fun n hn hnJI => ?_
  have hzl : n ∈ st.deco.fringeLegs w := by
    rw [← stretchLegs_lookup hd w, hl, Option.getD_some]
    exact List.mem_flatMap.mpr ⟨g, hg, hn⟩
  have hzb : w ∈ st.blacks.flatten := by
    refine (mem_blacks_iff_m2d hu w).mpr ?_
    rw [hC]
    exact hrun.stretchesShaded _ (mem_of_lookup' hl)
  rw [hJI] at hnJI
  have side : ∀ z : D, z ≠ w → n ∈ st.deco.fringeLegs z → False := by
    intro z hzw hz
    by_cases hb : z ∈ st.blacks.flatten
    · exact fringeLegs_disjoint hu hzb hb (Ne.symm hzw) hzl hz
    · have hw' : st.C.faceColour z = false := by
        cases hcol : st.C.faceColour z
        · rfl
        · exact absurd ((mem_blacks_iff_m2d hu _).mpr hcol) hb
      rw [deco_fringeLegs_m2d, show st.fringes z = [] from fringes_nil_of_white hd hrun hw'] at hz
      simp at hz
  rcases List.mem_append.mp hnJI with h₁ | h₁
  · exact side _ (Ne.symm hz₁.2) h₁
  · exact side _ (Ne.symm hz₁.1) h₁

/-- **A tree of a record of the run whose tree of the diagram matches a tree of the state** has its readout leaves on
nodes of the program, reading the strings of their nodes. -/
theorem old_readoutOk (hd : DenotesE Kt K r nm e st) (hrun : RunInv K r) {sd : Bool} {T : CTree} {t : RTree}
    (hm : CTree.Matches Kt sd T (t.toCTree r.program nm)) (hwf : T.WF (Kt.strand sd) letters)
    (hw : T.word (Kt.strand sd) = T.legs.map st.ltr) (ht : t ∈ r.trees) (ht' : t ∈ r.rtrees) :
    ∀ o ∈ t.readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand sd) r.program o := by
  have ok := readoutOk_of_matches hm hwf hw (hrun.fit t ht) (fun o ho => hd.2.2.2.1 t ht' o ho)
  exact fun o ho => ⟨(RTree.readoutLeaves_spec_m2d t (hrun.treesBelow t ht) o ho).2, ok o ho⟩

theorem vertex_mem_trees (r : Record) {w : ℕ × RTree} (hw : w ∈ r.vertexTrees) : w.2 ∈ r.trees ∧ w.2 ∈ r.rtrees :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hw), List.mem_append_left _ (List.mem_map_of_mem hw)⟩

theorem getD_mem_vertexTrees {r : Record} {i : ℕ} (hi : i < r.vertexTrees.length) :
    r.vertexTrees.getD i (0, .equality .nil) ∈ r.vertexTrees := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- **The readout leaves of the trees of the ends of the bigon before their normal forms**, on the side of each end:
on nodes of the program of the record, reading the strings of their nodes. -/
theorem sl_end_readoutOk (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    {y e₁ : D} (ha : Applies r .shadedLeaf (e y).val) (he₁ : (e e₁).val = r.graph.sbE₁ (e y).val)
    (hsh : st.C.shore e₁ = false) :
    (∀ o ∈ (r.slTx (e y).val).readoutLeaves, o.2.2.1 < r.program.length ∧
      ReadoutOk (Kt.strand false) r.program o) ∧
    ∀ o ∈ (r.slTy (e y).val).readoutLeaves, o.2.2.1 < r.program.length ∧
      ReadoutOk (Kt.strand true) r.program o := by
  have hd' := hd
  obtain ⟨-, ⟨hL, hR, -, -, -, -, hFr, -⟩, -⟩ := hd'
  have hF : ∀ v, (e (facePerm st.S v)).val = r.graph.F (e v) := sb_enum_face hL hR
  have he₂ : (e (facePerm st.S e₁)).val = r.graph.sbE₂ (e y).val := by rw [hF, he₁]; rfl
  have hsh₂ : st.C.shore (facePerm st.S e₁) = true := by
    obtain ⟨-, hne⟩ := sl_e₁_facts hd hu ha he₁
    obtain ⟨y', y₁, hy, hyd, two, -, hs₁, hy₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
    have h : y₁ = e₁ := e.injective (Fin.ext (by rw [hy₁, he₁]))
    subst h
    have hyy : y' = y := e.injective (Fin.ext hyd)
    subst hyy
    have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
    have hff : facePerm st.S (facePerm st.S y') = y' := by
      rw [hfy]
      show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
      rw [st.C.pairInvolutive]; exact hy.1.second_to_first
    have hshf : st.C.shore (facePerm st.S y') = !st.C.shore y' := by
      rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex]
    rcases hcase with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
    · rw [hshf, h₁]; rfl
    · rw [hff, h₁]
  have vert : ∀ (z : D) (sd : Bool), st.C.shore z = sd →
      ∀ o ∈ (r.vertexTrees.getD (r.vertexTrees.findIdx fun v => decide (r.graph.SameCycle r.graph.L v.1 (e z)))
        (0, .equality .nil)).2.readoutLeaves, o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand sd) r.program o := by
    intro z sd hz
    obtain ⟨hlt, v, hv, hzv, -, hM⟩ := sb_findIdx_spec hd hu z
    have hsv : st.C.shore v.root = sd := by
      rw [← hz]
      have hcyc : IsCycleList st.S.left⁻¹ (v.root :: v.ds) :=
        hu.records.vertCycle (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
      exact shore_of_sameCycle_left (Equiv.Perm.sameCycle_inv.mp (hcyc.sameCycle_of_mem List.mem_cons_self hzv))
    rw [hsv] at hM
    have ht := vertex_mem_trees r (getD_mem_vertexTrees hlt)
    have hok := hu.tree_ok v hv
    rw [hsv] at hok
    exact old_readoutOk hd hrun hM hok.1 hok.2.1 ht.1 ht.2
  have hang : ∀ g ∈ (r.sbParts (e y).val).J ++ (r.sbParts (e y).val).I, ∀ o ∈ g.2.readoutLeaves,
      o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand g.1) r.program o := by
    have hJ : (r.sbParts (e y).val).J = (r.stretches.lookup (e (facePerm st.S e₁)).val).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₂ (e y).val)).getD [] = _
      rw [he₂]
    have hI : (r.sbParts (e y).val).I = (r.stretches.lookup (e e₁).val).getD [] := by
      show (r.stretches.lookup (r.graph.sbE₁ (e y).val)).getD [] = _
      rw [he₁]
    have one : ∀ z : D, ∀ g ∈ (r.stretches.lookup (e z).val).getD [], ∀ o ∈ g.2.readoutLeaves,
        o.2.2.1 < r.program.length ∧ ReadoutOk (Kt.strand g.1) r.program o := by
      intro z g hg
      obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d (hFr z) g hg
      have hok := hu.fringe_ok z f hf
      rw [hfg.1] at hok
      have hm := hfg.2
      rw [hfg.1] at hm
      have ht := stretch_mem_trees r hg
      exact old_readoutOk hd hrun hm hok.2.1 hok.2.2.1 ht.1 ht.2
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rw [hJ] at hg; exact one _ g hg
    · rw [hI] at hg; exact one _ g hg
  constructor
  · intro o ho
    rcases Record.slTx_readouts r (e y).val o ho with ho | ⟨g, hg, hg₁, ho⟩
    · have := vert e₁ false hsh o
      rw [he₁] at this
      exact this ho
    · have := hang g hg o ho
      rw [hg₁] at this
      exact this
  · intro o ho
    rcases Record.slTy_readouts r (e y).val o ho with ho | ⟨g, hg, hg₁, ho⟩
    · have := vert (facePerm st.S e₁) true hsh₂ o
      rw [he₂] at this
      exact this ho
    · have := hang g hg o ho
      rw [hg₁] at this
      exact this

/-- The dart `e₁` of the plan of a case lies on the shore `L`. -/
theorem SLCase.Valid.shoreX {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) :
    st.C.shore k.pl.e₁ = false := by
  cases h with
  | lx pl he fresh move₁ dat => exact dat.shoreX
  | lxo pl he fresh move₁ dat w L hWo => exact dat.shoreX
  | ly pl he fresh move₁ dat => exact dat.shoreX
  | lyo pl he fresh move₁ dat w L hWo => exact dat.shoreX
  | lyd pl he fresh move₁ dat => exact dat.shoreX

theorem shore_leftInv (st : OState D) (z : D) : st.C.shore (st.S.left⁻¹ z) = st.C.shore z := by
  have := st.C.shoreAtVertex (st.S.left⁻¹ z)
  rw [show st.S.left (st.S.left⁻¹ z) = z by simp] at this
  exact this.symm

/-- **The shore of the root of the hub**: `L` when the leaf lies on `R` (the hub is `x`), `R` otherwise. -/
theorem SLCase.Valid.hub_shore {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (ha : Applies r .shadedLeaf (e y).val) :
    st.C.shore (SLCase.hubRec Kt k).root = !k.s := by
  have hsx := SLCase.Valid.shoreX h
  obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
  obtain ⟨-, hne⟩ := sl_e₁_facts hd hu ha he1
  have hS₀ := (SLCase.Valid.base h).1
  have hsh₂ : st.C.shore (facePerm st.S k.pl.e₁) = true := by
    obtain ⟨y', y₁, hy, hyd, -, -, hs₁, hy₁, -, hcase⟩ := sl_bigon_of_applies hd hu ha
    have h' : y₁ = k.pl.e₁ := e.injective (Fin.ext (by rw [hy₁, he1]))
    subst h'
    have hyy : y' = y := e.injective (Fin.ext hyd)
    subst hyy
    have hfy : facePerm st.S y' = st.S.right (st.S.left y') := hy.2.2.1
    have hff : facePerm st.S (facePerm st.S y') = y' := by
      rw [hfy]
      show st.S.left (st.S.right (st.S.right (st.S.left y'))) = y'
      rw [st.C.pairInvolutive]; exact hy.1.second_to_first
    have hshf : st.C.shore (facePerm st.S y') = !st.C.shore y' := by
      rw [hfy, st.C.shoreAcrossEdge, st.C.shoreAtVertex]
    rcases hcase with ⟨h₁, he⟩ | ⟨h₁, he⟩
    · rw [he, hshf, h₁]; rfl
    · rw [he, hff, h₁]
  unfold SLCase.hubRec
  cases hk : k.s
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    show st.C.shore (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.S.right k.pl.e₁))) = true
    rw [hS₀, shore_leftInv, shore_leftInv, st.C.shoreAcrossEdge, hsx]; rfl
  · simp only [↓reduceIte, Bool.not_true]
    show st.C.shore (k.S₀.S.left⁻¹ (k.S₀.S.left⁻¹ (k.S₀.S.right (facePerm k.S₀.S k.pl.e₁)))) = false
    rw [hS₀, shore_leftInv, shore_leftInv, st.C.shoreAcrossEdge, hsh₂]; rfl

/-- The new tree of the hub lies on the program of the normal forms and its readout leaves fit there. -/
theorem Record.slHubTree_fine {r : Record} (hI : RunInv K r) (d : ℕ) :
    (r.slHubTree d).NodesBelow (r.slProgram d).length ∧ (r.slHubTree d).ReadoutsFit (r.slProgram d) := by
  have hy := Record.sl_norm_y hI d shadedKit₀ false
  have hpx := Record.sl_pre_x hI d
  have hpy := Record.sl_pre_y hI d
  have sx := RTree.norm_spec shadedKit₀ false (r.slTx d)
    ((r.sbParts d).sLL.2, 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) (Record.sb_sLL_spec hI d).2.1
      hpx.1 hpx.2.1 hpx.2.2
  have sy := RTree.norm_spec shadedKit₀ false (r.slTy d) (r.slParts d).nx.2.1
    (Record.sl_norm_x hI d shadedKit₀ false).backward hpy.1 hpy.2.1 hpy.2.2
  rw [← Record.slParts_nx] at sx
  rw [← Record.slParts_ny] at sy
  unfold Record.slHubTree Record.slProgram
  split
  · obtain ⟨m, hm⟩ := hy.grow
    rw [hm]
    exact ⟨RTree.nodesBelow_le (by simp) _ sx.2.1,
      RTree.readoutsFit_of_append _ m sx.1.backward _ sx.2.1 sx.2.2.2.1⟩
  · exact ⟨sy.2.1, sy.2.2.2.1⟩

/-- **Every readout leaf of a tree of the record after the shaded doubled leaf reads the string of its node on its
legs**, away from the final digon. -/
theorem SLCase.Valid.readoutWords (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r) (hcl : st.Clean)
    {ds : List D} (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y)
    (ha : Applies r .shadedLeaf (e y).val) (hf : r.graph.slFinal (e y).val = false) {r' : Record}
    (hg : r'.graph = ubCode r.graph (e y))
    (hvt : r'.vertexTrees = ((r.vertexTrees.set (if r.graph.slSide (e y).val then (r.sbParts (e y).val).ix else
        (r.sbParts (e y).val).iy) ((if r.graph.slSide (e y).val then (r.sbParts (e y).val).vx else
          (r.sbParts (e y).val).vy).1.1, r.slHubTree (e y).val)).eraseIdx
            (if r.graph.slSide (e y).val then (r.sbParts (e y).val).iy else (r.sbParts (e y).val).ix)).map
              fun v => (rankBelow (ubKeep r.graph (e y)) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph (e y) s.1).map
      fun s => (rankBelow (ubKeep r.graph (e y)) s.1, s.2))
    (hprog : ∃ m, r'.program = r.slProgram (e y).val ++ m) :
    ∀ t ∈ r'.rtrees, ∀ o ∈ t.readoutLeaves,
      (names (slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) o.1 readSide 0
        (r'.program.word o.2.2.1).length).map (k.final Kt).ltr = r'.program.word o.2.2.1 := by
  obtain ⟨hU, e', he', -, ⟨vs, hvs, hF⟩, hFr, hk₁, hk₂⟩ :=
    SLCase.Valid.denotes_parts laws hcp h hd hu hrun hcl hp spot hb move hcd ha hf hg hvt hst hprog
  set nm' := slNaming r (e y).val nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hnm'
  have hltr : (k.final Kt).ltr = st.ltr := by
    show ((k.next Kt).strip.clean₃ Kt).ltr = st.ltr
    rw [(clean₃_kept Kt (k.next Kt).strip).2.2.2.2.2.1]; cases h <;> rfl
  obtain ⟨m₂, hm₂⟩ := hprog
  obtain ⟨m₁, hm₁⟩ := Record.slProgram_extends hrun (e y).val
  have hmm : r'.program = r.program ++ (m₁ ++ m₂) := by rw [hm₂, hm₁, List.append_assoc]
  have hd' := hd
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs₀, hvs₀, hF₀⟩, -⟩, -, hrd₀, -⟩ := hd'
  have kept : ∀ {sd : Bool} {T : CTree} {t : RTree}, CTree.Matches Kt sd T (t.toCTree r'.program nm') →
      T.WF (Kt.strand sd) letters → T.word (Kt.strand sd) = T.legs.map (k.final Kt).ltr →
      t.toCTree r'.program nm' = t.toCTree r.program nm → t ∈ r.trees → t ∈ r.rtrees →
      ∀ o ∈ t.readoutLeaves, (names nm' o.1 readSide 0 (r'.program.word o.2.2.1).length).map (k.final Kt).ltr =
        r'.program.word o.2.2.1 := by
    intro sd T t hm hwf hw hkeep ht ht'
    refine names_of_kept hm hwf hw hkeep ⟨_, hmm⟩ hrun.backward (hrun.treesBelow t ht) (hrun.fit t ht) ?_
    intro o ho
    rw [hltr]
    exact hrd₀ t ht' o ho
  intro t ht
  have ht' : t ∈ r'.vertexTrees.map Prod.snd ∨ t ∈ r'.stretches.flatMap fun s => s.2.map Prod.snd := by
    simpa [Record.rtrees] using ht
  rcases ht' with ht' | ht'
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨u, hu', hum⟩ := forall₂_mem_right_m2d hF w hw
    have huf : u ∈ (k.final Kt).verts := hvs.mem_iff.mp hu'
    have hok := hU.tree_ok u huf
    have hwm := hw
    rw [hvt] at hwm
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hwm
    rcases List.mem_or_eq_of_mem_set ((List.eraseIdx_sublist _ _).subset hw₀) with hw₀' | hw₀'
    · obtain ⟨v, hv, hvm⟩ := forall₂_mem_right_m2d hF₀ w₀ hw₀'
      have hkeep := sl_vert_keep hd hu hrun ha (hvs₀.mem_iff.mp hv) hw₀' hvm.2 k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy
        (m₁ ++ m₂)
      rw [← hmm] at hkeep
      have htt := vertex_mem_trees r hw₀'
      exact kept hum.2 hok.1 hok.2.1 hkeep htt.1 htt.2
    · subst hw₀'
      have inv := SLCase.Valid.stateInv hu hp spot hb move hcd h
      obtain ⟨a, -, -, hra, -⟩ := SLCase.Valid.next_verts h inv (sl_deg_of_final hd hf)
      obtain ⟨hroot, hside⟩ := SLCase.Valid.hub_root h hd hu ha
      have hka := SLCase.Valid.keep h hd a.root
      rw [hra] at hka
      have hku := SLCase.Valid.keep h hd u.root
      have heq : (e ((k.move₁.cut k.S₀.C).flag u.root)).val = (e (SLCase.hubRec Kt k).root).val := by
        refine rankBelow_injective _ hku hka ?_
        rw [← he', hum.1, hroot]
      have hfl : (k.move₁.cut k.S₀.C).flag u.root = (SLCase.hubRec Kt k).root := e.injective (Fin.ext heq)
      have hsu : (k.final Kt).C.shore u.root = !k.s := by
        rw [(SLCase.final_kept (Kt := Kt) k).2.1]
        show (k.move₁.cut k.S₀.C).colouring.shore u.root = _
        rw [(k.move₁.cut k.S₀.C).shore u.root, (SLCase.Valid.base h).2.1, hfl, SLCase.Valid.hub_shore h hd hu ha]
      obtain ⟨he1, -⟩ := SLCase.Valid.e₁_enum h hd hu ha
      obtain ⟨okx, oky⟩ := sl_end_readoutOk hd hu hrun ha he1 (SLCase.Valid.shoreX h)
      have hfine := Record.slHubTree_fine hrun (e y).val
      have ok : ∀ o ∈ (r.slHubTree (e y).val).readoutLeaves,
          ReadoutOk (Kt.strand ((k.final Kt).C.shore u.root)) (r.slProgram (e y).val) o := by
        rw [hsu]
        unfold Record.slHubTree
        rw [hside]
        cases k.s
        · exact Record.sl_readoutOk_y hrun (e y).val _ oky
        · exact Record.sl_readoutOk_x hrun (e y).val _ okx
      have hB := (Record.sl_norm_y hrun (e y).val shadedKit₀ false).backward
      refine names_of_matches hum.2 hok.1 hok.2.1 ?_ ?_
      · rw [hm₂]; exact RTree.readoutsFit_of_append _ m₂ hB _ hfine.1 hfine.2
      · intro o ho
        rw [hm₂]
        exact (ok o ho).append m₂ hB (RTree.readoutLeaves_spec_m2d _ hfine.1 o ho).2
  · obtain ⟨s, hs, hgs⟩ := List.mem_flatMap.mp ht'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgs
    have hs' := hs
    rw [hst] at hs'
    obtain ⟨s₀, hs₀f, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨hs₀, hk⟩ := List.mem_filter.mp hs₀f
    set z := e'.symm ⟨_, hk₂ _ hs⟩ with hz
    have hez : (e' z).val = rankBelow (ubKeep r.graph (e y)) s₀.1 := by rw [hz, Equiv.apply_symm_apply]
    have hl : r'.stretches.lookup (e' z).val = some s₀.2 := by
      rw [hez]; exact lookup_of_mem_nodup hk₁ hs
    have hF' := hFr z
    rw [hl, Option.getD_some] at hF'
    obtain ⟨f, hf, hfg⟩ := forall₂_mem_right_m2d hF' g hg
    have hok := hU.fringe_ok z f hf
    have hkeep := sl_stretch_keep hd hu hrun ha hs₀ hk hg k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (m₁ ++ m₂)
    rw [← hmm] at hkeep
    have hgt : g.2 ∈ r.trees ∧ g.2 ∈ r.rtrees := by
      have hm : g.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd :=
        List.mem_flatMap.mpr ⟨s₀, hs₀, List.mem_map_of_mem hg⟩
      exact ⟨List.mem_append_right _ hm, List.mem_append_right _ hm⟩
    exact kept hfg.2 hok.2.1 hok.2.2.1 hkeep hgt.1 hgt.2

end SymPlGH.Paper.Section14Record
