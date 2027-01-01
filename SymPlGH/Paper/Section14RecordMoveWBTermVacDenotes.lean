module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacRest
public import SymPlGH.Paper.Section14RecordMoveWBTermVacShape
public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvShapes
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCtxState
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitCoreEntries
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanon

/-!
# The unshaded bigon on records: the denotation after the vacuum step (proof of Theorem 14.10, `The content`)

A record that keeps the shape of `Record.vacTrees` (`Record.ShapeKept`) has the trees of the diagram of
`Record.vacTrees` (`toCTree_shapeKept`). So the state after the vacuum step, read by names, is the diagram of the
record after the vacuum step, once its faces match (`vac_denotesE`): the darts and the shaded corners are unchanged,
the vertex records are those of `vacVerts` (`vac_verts`), the hanging trees, readouts, legs and corners are as in
`vac_fringes`, `vac_readoutWords`, `vac_legs` and `vac_corners`, and the letters are read from the matching trees.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

mutual
/-- The tree with the joined crossing refers to nodes below a larger bound holding the node of the crossing. -/
theorem RTree.vacAt_nodesBelow {b b' : ℕ} (k κQ pQ : ℕ) (hb : b ≤ b') (hp : pQ < b') :
    ∀ t : RTree, t.NodesBelow b → (t.vacAt k κQ pQ).NodesBelow b'
  | .equality cs, h => RForest.vacAt_nodesBelow k κQ pQ hb hp cs h
  | .crossing key p inv c, h => by
      simp only [RTree.vacAt]
      split
      · exact ⟨hp, RTree.nodesBelow_mono hb c h.2⟩
      · exact ⟨by have := h.1; omega, RTree.vacAt_nodesBelow k κQ pQ hb hp c h.2⟩
  | .readout _ _ p _, h => by
      simp only [RTree.vacAt]
      exact lt_of_lt_of_le h hb
  | .corner c, _ => by
      simp only [RTree.vacAt]
      split
      · exact ⟨hp, trivial⟩
      · trivial

/-- The forest with the joined crossing refers to nodes below a larger bound holding the node of the crossing. -/
theorem RForest.vacAt_nodesBelow {b b' : ℕ} (k κQ pQ : ℕ) (hb : b ≤ b') (hp : pQ < b') :
    ∀ cs : RForest, cs.NodesBelow b → (cs.vacAt k κQ pQ).NodesBelow b'
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.vacAt_nodesBelow k κQ pQ hb hp t h.1, RForest.vacAt_nodesBelow k κQ pQ hb hp rest h.2⟩
end

/-- **The trees of `Record.vacTrees` refer to nodes of its program.** -/
theorem vacTrees_below {r : Record} (hbelow : ∀ t ∈ r.rtrees, t.NodesBelow r.program.length) (i : ℕ) (M : Letter) :
    ∀ t ∈ (r.vacTrees i M).rtrees, t.NodesBelow (r.vacTrees i M).program.length := by
  have hle : r.program.length ≤ (r.vacTrees i M).program.length := by
    rw [vacTrees_program, List.length_append]; omega
  have hp : vacNode r.program.length (r.vacCross i) < (r.vacTrees i M).program.length := by
    rw [vacTrees_program, List.length_append]; exact vacNode_lt _ M _
  intro t ht
  unfold Record.rtrees Record.vacTrees at ht
  simp only [List.map_map] at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
    have hw' : w.2 ∈ r.rtrees := List.mem_append_left _ (List.mem_map_of_mem hw)
    simp only [Function.comp_apply]
    split
    · exact RTree.vacAt_nodesBelow _ _ _ hle hp _ (hbelow _ hw')
    · exact RTree.nodesBelow_mono hle _ (hbelow _ hw')
  · exact RTree.nodesBelow_mono hle _ (hbelow t (List.mem_append_right _ ht))

theorem rtrees_shapeKept {s s' : Record} (h : s.ShapeKept s') : s'.rtrees = s.rtrees := by
  unfold Record.rtrees; rw [h.vertexTrees, h.stretches]

/-- **A record keeping the shape of another has its trees of the diagram.** -/
theorem toCTree_shapeKept {s s' : Record} (h : s.ShapeKept s') (hB : Backward s.program)
    (hbelow : ∀ t ∈ s.rtrees, t.NodesBelow s.program.length) (nm : Naming) :
    ∀ t ∈ s.rtrees, t.toCTree s'.program nm = t.toCTree s.program nm := by
  obtain ⟨more, e⟩ := h.program
  intro t ht
  rw [e]
  exact RTree.toCTree_append s.program more hB nm nm t (hbelow t ht) (fun _ _ _ _ => rfl)

theorem ctrees_shapeKept {s s' : Record} (h : s.ShapeKept s') (hB : Backward s.program)
    (hbelow : ∀ t ∈ s.rtrees, t.NodesBelow s.program.length) (nm : Naming) : s'.ctrees nm = s.ctrees nm := by
  have e : ∀ q : Record, q.ctrees nm = q.rtrees.map fun t => t.toCTree q.program nm := fun q => by
    simp [Record.ctrees, Record.rtrees, List.map_flatMap, Function.comp_def]
  rw [e, e, rtrees_shapeKept h]
  exact List.map_congr_left fun t ht => toCTree_shapeKept h hB hbelow nm t ht

/-- **The vertex records after the vacuum step** are those of `vacVerts`. -/
theorem vacExit₁_verts_eq {Dt : Type} [Fintype Dt] [DecidableEq Dt] {t : OState Dt} {pre post : List (VRec Dt)}
    {v₀ : Dt} {ds : List Dt} {T₀ : CTree} {kb : Dt} {M : Letter} {a₁ a₂ k : ℕ}
    (hverts : t.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hroots : (t.verts.map VRec.root).Nodup)
    (hkn : t.cname kb = k) :
    (t.vacExit₁ pre post v₀ ds T₀ kb M a₁ a₂).verts = vacVerts v₀ k ([M], [a₁], [a₂]) t.verts := by
  rw [hverts] at hroots ⊢
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hroots
  have hpre : ∀ v ∈ pre, v.root ≠ v₀ := fun v hv h => hroots.2.2 _ (List.mem_map_of_mem hv) _ List.mem_cons_self h
  have hpost : ∀ v ∈ post, v.root ≠ v₀ := fun v hv h => hroots.2.1.1 (h ▸ List.mem_map_of_mem hv)
  show pre ++ ⟨v₀, ds, t.vacTree T₀ kb M a₁ a₂⟩ :: post = _
  unfold vacVerts
  rw [List.map_append, List.map_cons]
  have e₁ : pre.map (fun v => if v.root = v₀ then (⟨v.root, v.ds, v.tree.substAt k (stripOn ([M], [a₁], [a₂]) k)⟩ :
      VRec Dt) else v) = pre := by
    conv_rhs => rw [← List.map_id pre]
    exact List.map_congr_left fun v hv => by simp [hpre v hv]
  have e₂ : post.map (fun v => if v.root = v₀ then (⟨v.root, v.ds, v.tree.substAt k (stripOn ([M], [a₁], [a₂]) k)⟩ :
      VRec Dt) else v) = post := by
    conv_rhs => rw [← List.map_id post]
    exact List.map_congr_left fun v hv => by simp [hpost v hv]
  rw [e₁, e₂]
  simp only [↓reduceIte]
  subst hkn
  rfl

/-! ## Facts of the canonical cleaned state at the vacuum step -/

section State

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D]

/-- The canonical cleaned state has the regions of the state. -/
theorem vacD_canon_whites_ds (s : OState D) : (s.canon Kt).whites.map (·.ds) = s.whites.map (·.ds) := by
  simp only [OState.canon, OState.canonU, OState.strip, List.map_map, Function.comp_def]

/-- **The records of the canonical cleaned state**, split at a record of the state. -/
theorem vacD_canon_verts_split (s : OState D) {x : VRec D} (hx : x ∈ s.verts) :
    (s.canon Kt).verts = (listSplit s.verts x).1.map VRec.canonTree ++ ⟨x.root, x.ds, x.tree.stripMarks.gclean⟩ ::
      (listSplit s.verts x).2.map VRec.canonTree := by
  show (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map
    (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = _
  conv_lhs => rw [listSplit_spec hx]
  simp only [List.map_map, List.map_append, List.map_cons, Function.comp_def]
  rfl

/-- The cleaned record of a record of the state is a record of the canonical cleaned state. -/
theorem vacD_canon_mem (s : OState D) {x : VRec D} (hx : x ∈ s.verts) :
    (⟨x.root, x.ds, x.tree.stripMarks.gclean⟩ : VRec D) ∈ (s.canon Kt).verts := by
  rw [vacD_canon_verts_split s hx]
  exact List.mem_append_right _ List.mem_cons_self

/-- The roots of the records are distinct. -/
theorem vacD_roots_nodup {t : OState D} (hu : UInv Kt letters decs PM t) : (t.verts.map VRec.root).Nodup := by
  have aux : ∀ l : List (D × List D), (l.flatMap fun v => v.1 :: v.2).Nodup → (l.map Prod.fst).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rw [List.flatMap_cons, List.nodup_append] at h
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih h.2.1⟩
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
      exact h.2.2 a.1 List.mem_cons_self a.1 (List.mem_flatMap.mpr ⟨b, hb, by rw [hba]; exact List.mem_cons_self⟩) rfl
  have := aux _ hu.records.vertNodup
  simpa [List.map_map, Function.comp_def] using this

/-- The region holding a dart is unique among the regions. -/
theorem vacD_region_eq {t : OState D} (hu : UInv Kt letters decs PM t) {L L' : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) (hL' : L' ∈ t.whites.map (·.ds) ++ facePieces t.pieces)
    {x : D} (hx : x ∈ L) (hx' : x ∈ L') : L = L' := by
  have hnd := hu.records.faceNodup
  rw [List.append_assoc, List.flatten_append, List.nodup_append] at hnd
  have h2 : ((t.whites.map (·.ds) ++ facePieces t.pieces).flatMap id).Nodup := by
    rw [List.flatMap_id]; exact hnd.2.1
  exact eq_of_mem_flatMap_disjoint id h2 hL hL' hx hx'

/-- A dart of a white region lies in no face piece. -/
theorem vacD_white_not_piece {t : OState D} (hu : UInv Kt letters decs PM t) {L L' : List D}
    (hL : L ∈ t.whites.map (·.ds)) (hL' : L' ∈ facePieces t.pieces) {x : D} (hx : x ∈ L) : x ∉ L' := by
  intro hx'
  have hnd := hu.records.faceNodup
  rw [List.append_assoc, List.flatten_append, List.nodup_append, List.flatten_append, List.nodup_append] at hnd
  exact hnd.2.1.2.2 x (List.mem_flatten.mpr ⟨L, hL, hx⟩) x (List.mem_flatten.mpr ⟨L', hL', hx'⟩) rfl

/-- A shaded corner of a record is a leaf of its tree. -/
theorem vacD_corner_leaf {t : OState D} (hu : UInv Kt letters decs PM t) {v : VRec D} (hv : v ∈ t.verts) {y : D}
    (hy : y ∈ v.ds) (hb : t.black y = true) : t.cname y ∈ v.tree.leaves := by
  rw [CTree.leaves_eq_items, hu.items v hv]
  exact List.mem_filterMap.mpr ⟨Sum.inr (t.cname y), List.mem_flatten.mpr
    ⟨_, List.mem_map_of_mem hy, by simp [OState.cornerItems, hb]⟩, rfl⟩

end State

section Denotes

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The state after the vacuum step, read by names, is the diagram of the record after the vacuum step**, when the
faces match: the record keeps the shape of `Record.vacTrees`, the vertex of `φ i` is `v₀`, holding the leaf of the
shaded corner `kb` named `vacCorner i`. -/
theorem vac_denotesE {r r' : Record} {nm : Naming} {i : ℕ} {M : Letter} {a₁ a₂ : ℕ}
    {e : Dt ≃ Fin r.graph.count} {e' : Dt ≃ Fin r'.graph.count} (he' : ∀ x, (e' x).val = (e x).val)
    {t : OState Dt} {pre post : List (VRec Dt)} {v₀ : Dt} {ds : List Dt} {T₀ : CTree} {kb : Dt}
    {Φ : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}
    (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r) (hK : (r.vacTrees i M).ShapeKept r')
    (hcr : ∀ x ∈ r.vacCross i, x.2.1 < r.program.length)
    (hverts : t.verts = pre ++ ⟨v₀, ds, T₀⟩ :: post) (hroots : (t.verts.map VRec.root).Nodup)
    (hφ : (e v₀).val = r.graph.vacPhi i) (hkn : t.cname kb = r.vacCorner i)
    (hcn : (r.wbTreeAt (r.graph.vacPhi i)).cornerNames.Nodup)
    (hk : r.vacCorner i ∈ (r.wbTreeAt (r.graph.vacPhi i)).cornerNames)
    (hT : ∀ v ∈ t.verts, v.root = v₀ → r.vacCorner i ∈ v.tree.leaves ∧ v.tree.leaves.Nodup)
    (hNV : ∀ v ∈ (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).verts,
      v.tree.NodesRead (Kt.strand (t.C.shore v.root)) t.ltr)
    (hNF : ∀ d, ∀ f ∈ t.fringes d, f.2.NodesRead (Kt.strand f.1) t.ltr)
    (hfaces : ∃ outer inner, r'.faces = outer :: inner ∧
      (∃ ds₀', (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).pieces = [.face ds₀'] ∧
        FaceMatch K r' (vacNm r nm i a₁ a₂) e' (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
          (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).ltr outer ds₀'
          (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).outerMap
          (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r' (vacNm r nm i a₁ a₂) e' (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).frame.dc.entry
            (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).ltr f w.ds w.R
            ((t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac).frame.dc.reading w.ds)) inner ws) :
    DenotesE Kt K r' (vacNm r nm i a₁ a₂) e' (t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac) := by
  set X := t.vacExitN pre post v₀ ds T₀ kb M a₁ a₂ Φ vac with hX
  set nm' := vacNm r nm i a₁ a₂ with hnm'
  set rv := r.vacTrees i M with hrv
  have hgr : r'.graph = r.graph := hK.graph
  have hB : Backward r.program := hs.backward
  have hbelow : ∀ w ∈ r.rtrees, w.NodesBelow r.program.length := hs.treesBelow
  have hBv : Backward rv.program := (vacTrees_vacProg ⟨hs.backward, hs.exprsBelow⟩ M hcr).1
  have hbv := vacTrees_below hbelow i M
  have hct := toCTree_shapeKept hK hBv hbv nm'
  have hrt : r'.rtrees = rv.rtrees := rtrees_shapeKept hK
  have hctr : r'.ctrees nm' = rv.ctrees nm' := ctrees_shapeKept hK hBv hbv nm'
  have hXv : X.verts = vacVerts v₀ (r.vacCorner i) ([M], [a₁], [a₂]) t.verts :=
    vacExit₁_verts_eq hverts hroots hkn
  -- the vertex of `φ i`
  have hv₀ : (⟨v₀, ds, T₀⟩ : VRec Dt) ∈ t.verts := by rw [hverts]; simp
  obtain ⟨w, hw, hw1, -⟩ := vac_vertex_tree hD hv₀
  have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
    obtain ⟨vs, hperm, hall⟩ := hD.2.1.2.2.2.2.2.1
    have hvsnd : (vs.map VRec.root).Nodup := (hperm.map VRec.root).nodup_iff.mpr hroots
    rw [wb_forall₂_map_fst (fun v : VRec Dt => (e v.root).val) (fun a b h => h.1) hall]
    have := hvsnd.map (f := fun d : Dt => (e d).val) (fun a b h => e.injective (Fin.ext h))
    rw [List.map_map] at this
    exact this
  -- the vertex records
  have hV : ∃ vs : List (VRec Dt), vs.Perm X.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (e' v.root).val = w.1 ∧ CTree.Matches Kt (X.C.shore v.root) v.tree (w.2.toCTree r'.program nm'))
        vs r'.vertexTrees := by
    obtain ⟨vs, hperm, hall⟩ := vac_verts (M := M) (a₁ := a₁) (a₂ := a₂) hD.2.1.2.2.2.2.2.1 hroots hφ hB
      (fun w hw => hbelow w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))) hcn hk hT
    refine ⟨vs, by rw [hXv]; exact hperm, ?_⟩
    rw [hK.vertexTrees]
    refine forall₂_imp_mem_both hall fun v _ w hw ⟨h₁, h₂⟩ => ⟨by rw [he']; exact h₁, ?_⟩
    rw [hct w.2 (List.mem_append_left _ (List.mem_map_of_mem hw))]
    exact h₂
  -- the hanging trees
  have hF : ∀ d, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree r'.program nm')) (X.fringes d)
        ((r'.stretches.lookup (e' d).val).getD []) := by
    intro d
    have h0 := vac_fringes (i := i) (M := M) (a₁ := a₁) (a₂ := a₂) hB hbelow hD.2.1.2.2.2.2.2.2.1 d
    rw [he', hK.stretches]
    refine forall₂_imp_mem_both h0 fun f _ g hg ⟨h₁, h₂⟩ => ⟨h₁, ?_⟩
    have hgr' : g.2 ∈ rv.rtrees := by
      cases hl : rv.stretches.lookup (e d).val with
      | none => rw [hl] at hg; simp at hg
      | some l =>
        rw [hl, Option.getD_some] at hg
        obtain ⟨p, hp, hp'⟩ : ∃ p ∈ rv.stretches, p.2 = l := by
          obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
          exact ⟨_, by rw [e]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, by rw [hp']; exact List.mem_map_of_mem hg⟩)
    rw [hct g.2 hgr']
    exact h₂
  have hstr : (r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count := by
    rw [hK.stretches, hgr]; exact hs.stretchesKeyed
  refine ⟨hD.1, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_, hV, hF, hfaces⟩, ?_, ?_, ?_, ?_⟩
  · rw [he', he', hgr]; exact hD.2.1.1 d
  · rw [he', he', hgr]; exact hD.2.1.2.1 d
  · rw [he', hgr]; exact hD.2.1.2.2.1 d
  · rw [he', hgr]; exact hD.2.1.2.2.2.1 d
  · rw [he', hgr]; exact hD.2.1.2.2.2.2.1 d hd
  · -- the letters
    refine letters_of_conjuncts (fun d => ?_) hV hF (fun v hv => hNV v hv) hNF hstr
    rw [he', hgr]; exact hD.2.1.2.2.1 d
  · -- the readouts
    intro u hu o ho
    rw [hrt] at hu
    have h0 := vac_readoutWords (i := i) (M := M) (a₁ := a₁) (a₂ := a₂) t.ltr hbelow hD.2.2.2.1 u hu o ho
    obtain ⟨-, hlt⟩ := RTree.readout_keys_lt u (hbv u hu) o ho
    obtain ⟨more, hm⟩ := hK.program
    have hw' : r'.program.word o.2.2.1 = rv.program.word o.2.2.1 := by
      rw [hm]; exact WordProgram.word_append _ _ hlt
    rw [hw']
    exact h0
  · -- the legs
    rw [hctr]
    exact vac_legs (M := M) hB hbelow hrnd hw (by rw [hw1, hφ]) hcn hk hD.2.2.2.2.1
  · -- the corners
    rw [hctr]
    show t.corners.Perm _
    rw [hXv]
    exact vac_corners (M := M) hB hbelow hrnd hcn hk hD.2.2.2.2.2

/-- The legs of the hanging trees of a dart are those of the items of its stretch. -/
theorem vacD_fringeLegs {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {t : OState Dt}
    (hD : DenotesE Kt K r nm e t) (hs : StageInv K letters r) (x : Dt) :
    t.deco.fringeLegs x = readingLegs r.program nm (r.stretchItems (e x).val) :=
  (stretch_legs_old (t.fringes x) _ (hD.2.1.2.2.2.2.2.2.1 x) fun g hg => hs.fit g.2 (stretch_mem_rtrees hg)).symm

/-- **A description carried along a similarity**, the invariant without marks taken from the similar state. -/
theorem vacD_of_similar_uinv {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record}
    {nm : Naming} {e : Dt ≃ Fin r.graph.count} {X Y : OState Dt} (h : X.Similar Kt.dim Y)
    (hu : UInv Kt letters decs PM Y) (hD : UInv Kt letters decs PM X → DenotesE Kt K r nm e X) :
    DenotesE Kt K r nm e Y :=
  (hD (UInv.of_similar h.symm hu)).of_similar h

end Denotes

end SymPlGH.Paper.Section14Record
