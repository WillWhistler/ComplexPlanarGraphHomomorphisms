module

public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadFace
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeDeadState
public import SymPlGH.Paper.Section14RecordMoveWBTermMergeShapeState

/-!
# The unshaded bigon on records: the record with the dead root closed describes the cleaned state (Theorem 14.10)

When a record describes a state without ghosts whose only root that becomes a ghost strip is the strip `W A B` over an
empty COPY vertex, the record with the dead root crossing closed in the face that reads its two sides (its two items
removed, its content closed there, its tree the empty equality tensor) describes the state with that root wrapped and
removed (`denotesE_close_dead`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Decision.Even (PlaneMaps)
open SymPlGH.Paper.Section14OpenUnmarked

theorem merged_copy_nil_dead {c T : CTree} (h : CTree.Merged c T) (hT : T = .copy .nil) : c = .copy .nil := by
  cases h with
  | leaf => cases hT
  | decoder => cases hT
  | strip ps c' C hne _ _ =>
      cases ps with
      | nil => exact absurd rfl hne
      | cons x ps => obtain ⟨W, a, b⟩ := x; simp [stackOn] at hT
  | copy cs CS hmf =>
      cases hT
      rw [mergedF_nil_right hmf]

theorem merged_dead_strip {t T : CTree} {W : Word} {A B : List ℕ}
    (h : CTree.Merged t T) (hT : T = CTree.strip W A B (.copy .nil)) : t = .strip W A B (.copy .nil) := by
  cases h with
  | leaf => cases hT
  | decoder => cases hT
  | copy => cases hT
  | strip ps c C hne _ hm =>
      cases ps with
      | nil => exact absurd rfl hne
      | cons x ps =>
          obtain ⟨W₁, a₁, b₁⟩ := x
          simp only [stackOn, CTree.strip.injEq] at hT
          obtain ⟨rfl, rfl, rfl, hC⟩ := hT
          cases ps with
          | nil =>
              simp only [stackOn] at hC
              rw [merged_copy_nil_dead hm hC]
              simp [stackWord, stackA, stackB]
          | cons y ps =>
              obtain ⟨W₂, a₂, b₂⟩ := y
              simp [stackOn] at hC

theorem flatMap_filter_congr {α : Type} (p : ℕ → Bool) (f g : α → List ℕ) :
    ∀ (l : List α), (∀ a ∈ l, g a = (f a).filter p) → l.flatMap g = (l.flatMap f).filter p
  | [], _ => rfl
  | a :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, h a List.mem_cons_self,
        flatMap_filter_congr p f g l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem faceMatch_finCongr {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} {m m' : ℕ} (h : m = m')
    {e : Dt ≃ Fin m} {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item} {ltr : ℕ → Letter}
    {f : List ℕ × List (List RItem) × ℕ} {ds : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item} (hf : FaceMatch K r nm e entry ltr f ds R rd) :
    FaceMatch K r nm (e.trans (finCongr h)) entry ltr f ds R rd := by
  subst h
  exact hf

theorem rotate_legShift {rd : List SymPlGH.Decision.Even.Open.Item} (hall : ∀ x ∈ rd, ∃ n, x = Sum.inl n) (k : ℕ) :
    rd.rotate k = rd.rotate (legShift rd k) ∧ legShift rd k ≤ rd.length := by
  have hl : legShift rd k = (rd.take (k % rd.length)).length := by
    unfold legShift
    exact itemLegs_length_of_legs fun x hx => hall x (List.mem_of_mem_take hx)
  rcases Nat.eq_zero_or_pos rd.length with h0 | hpos
  · rw [List.eq_nil_of_length_eq_zero h0]; simp [legShift, itemLegs]
  · rw [hl, List.length_take, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ hpos))]
    exact ⟨(List.rotate_mod rd k).symm, Nat.le_of_lt (Nat.mod_lt _ hpos)⟩

theorem matches_copy_nil (Kt : OpenKit) (s : Bool) : CTree.Matches Kt s (.copy .nil) (.copy .nil) :=
  ⟨⟨rfl, rfl, fun _ _ _ _ => rfl⟩, by
    show CTree.Merged (.copy .nil) (CForest.nil.clean.collapse)
    exact CTree.Merged.copy _ _ CForest.MergedF.nil⟩

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The record with the dead root closed describes the cleaned state.** -/
theorem denotesE_close_dead {K : RecordKit} {nm : Naming} {T : OState D}
    (hu : UInv Kt letters decs PM T) {ds₀ : List D} (hp : T.pieces = [.face ds₀]) (hng : NoGhost T)
    {pre post : List (VRec D)} {v : VRec D} (hv : T.verts = pre ++ v :: post) {W : Word} {A B : List ℕ}
    (hvt : v.tree = .strip W A B (.copy .nil)) (hother : ∀ u ∈ pre ++ post, u.tree.wrapGhost = u.tree)
    (hWAB : ¬ (W = [] ∧ A = [] ∧ B = [])) {r₁ r₂ : Record} {e : D ≃ Fin r₁.graph.count} (hD : DenotesE Kt K r₁ nm e T)
    (hg : r₂.graph = r₁.graph) (hst : r₂.stretches = r₁.stretches)
    (hvt₂ : r₂.vertexTrees = r₁.vertexTrees.map fun w =>
      if w.1 = (e v.root).val then (w.1, .equality .nil) else w)
    (htc : ∀ t ∈ r₁.rtrees, t.toCTree r₂.program nm = t.toCTree r₁.program nm)
    (hwords : ∀ t ∈ r₁.rtrees, ∀ o ∈ t.readoutLeaves, r₂.program.word o.2.2.1 = r₁.program.word o.2.2.1)
    {κ jB N : ℕ} (hjB : jB < r₁.faces.length)
    (hfaces : r₂.faces = (r₁.faces.modify jB fun f => (f.1, f.2.1, N)).map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2))
    (hcorner : ∀ f ∈ r₁.faces, ∀ its ∈ f.2.1, readingLegs r₂.program nm (its.filter fun it => decide (it.key ≠ κ)) =
      (readingLegs r₁.program nm its).filter fun n => !decide (n ∈ A ++ B))
    {U V : List RItem} {near far : RItem} (hread : Record.faceReading (r₁.faces[jB]'hjB) = U ++ near :: far :: V)
    (hnear : readingLegs r₁.program nm [near] = A) (hfar : readingLegs r₁.program nm [far] = B)
    (hfree : ∀ k (hk : k < r₁.faces.length), k ≠ jB →
      ∀ n ∈ readingLegs r₁.program nm (Record.faceReading (r₁.faces[k]'hk)), n ∉ A ++ B)
    (hold : ∀ f ∈ r₁.faces, ∀ l, contentMap K r₂ f.2.2 l = contentMap K r₁ f.2.2 l)
    (hval : nodeValue K r₂ N = NVal.closeOut K.A.dim (readingLegs r₁.program nm U).length W.length
      (nodeValue K r₁ (r₁.faces[jB]'hjB).2.2))
    (hseg : ((((nodeValue K r₁ (r₁.faces[jB]'hjB).2.2).tgt.drop (readingLegs r₁.program nm U).length).take
      W.length).map fun a => K.A.dim a.1) = (WordNode.dualWord W).map fun a => K.A.dim a.1) :
    ∃ e₂ : D ≃ Fin r₂.graph.count, (∀ x, (e₂ x).val = (e x).val) ∧
      DenotesE Kt K r₂ nm e₂ (T.wrapRoot.dropGhost₁ Kt) := by
  have hD₀ := hD
  have hkeys : (r₁.vertexTrees.map Prod.fst).Nodup := mg_roots_nodup hD hu
  obtain ⟨-, hXv, hgl, hgY⟩ := clean₃_one_dead_root Kt hng hv hvt hother
  have hwv := wrapRoot_verts_one_dead hv hvt hother
  set X := T.wrapRoot.dropGhost₁ Kt with hX
  set G := A ++ B with hG
  set g : CTree := .strip W A B (.copy .nil) with hgdef
  let e₂ : D ≃ Fin r₂.graph.count := e.trans (finCongr (by rw [hg]))
  have he₂ : ∀ x, (e₂ x).val = (e x).val := fun x => rfl
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces₁, ⟨ds₀', hp₀, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlg, hcor⟩ := hD
  -- the records of the vertices
  have hroots : (T.verts.map VRec.root).Nodup := roots_nodup_mg _ hu.records.vertNodup
  have hvm : v ∈ T.verts := by rw [hv]; simp
  have hpost : ∀ u ∈ pre ++ post, u.root ≠ v.root := by
    intro u hu' h
    rw [hv] at hroots
    simp only [List.map_append, List.map_cons] at hroots
    rcases List.mem_append.mp hu' with hu' | hu'
    · exact (List.nodup_append.mp hroots).2.2 _ (List.mem_map_of_mem hu') _ List.mem_cons_self h
    · exact (List.nodup_cons.mp (List.nodup_append.mp hroots).2.1).1 (h ▸ List.mem_map_of_mem hu')
  set ψ : VRec D → VRec D := fun u => if u.root = v.root then ⟨v.root, v.ds, .copy .nil⟩ else u with hψ
  have hXψ : X.verts = T.verts.map ψ := by
    rw [hXv, hv, List.map_append, List.map_cons]
    have e₁ : ∀ l : List (VRec D), (∀ u ∈ l, u.root ≠ v.root) → l.map ψ = l := fun l hl => by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun u hu' => by simp [hψ, hl u hu']
    rw [e₁ pre fun u hu' => hpost u (List.mem_append_left _ hu'),
      e₁ post fun u hu' => hpost u (List.mem_append_right _ hu')]
    simp [hψ]
  set key := (e v.root).val with hkey
  -- the tree of the vertex of the dead root in the record
  have hxw : ∀ w ∈ r₁.vertexTrees, w.1 = key → w.2.toCTree r₁.program nm = g := by
    intro w hw hw1
    obtain ⟨u, hu₀, hue, hM⟩ := forall₂_left_of_mem_mg' hvf hw
    have hu' : u ∈ T.verts := hvp.subset hu₀
    have hur : u = v := List.inj_on_of_nodup_map hroots hu' hvm (e.injective (Fin.ext (hue.trans hw1)))
    subst hur
    rw [hvt] at hM
    have hcl : (CTree.strip W A B (CTree.copy .nil)).clean = .strip W A B (.copy .nil) := by
      rw [CTree.clean_strip _ hWAB]; rfl
    exact merged_dead_strip hM.2 hcl
  set φ : ℕ × RTree → ℕ × RTree := fun w => if w.1 = key then (w.1, .equality .nil) else w with hφ
  have hrt : ∀ w ∈ r₁.vertexTrees, w.2 ∈ r₁.rtrees := fun w hw =>
    List.mem_append_left _ (List.mem_map_of_mem hw)
  refine ⟨e₂, he₂, hdim, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_, ?_, fun d => ?_, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [he₂, he₂, hg]; exact hL d
  · rw [he₂, he₂, hg]; exact hR d
  · rw [he₂, hg]; exact hSh d
  · rw [he₂, hg]; exact hC d
  · rw [he₂, hg]; exact hN d hd
  · refine ⟨vs.map ψ, by rw [hXψ]; exact hvp.map ψ, ?_⟩
    rw [hvt₂, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_mem_dead hvf fun u hu₀ w hw h => ?_
    by_cases hur : u.root = v.root
    · have hw1 : w.1 = key := by rw [← h.1, hur]
      simp only [hψ, hφ, hur, hw1, if_true]
      refine ⟨rfl, ?_⟩
      exact matches_copy_nil Kt _
    · have hw1 : w.1 ≠ key := fun h' => hur (by
        have := e.injective (Fin.ext (h.1.trans h')); exact this)
      simp only [hψ, hφ, hur, hw1, if_false]
      exact ⟨by rw [he₂]; exact h.1, by rw [htc w.2 (hrt w hw)]; exact h.2⟩
  · -- the fringes
    rw [hst, he₂]
    refine forall₂_imp_mem_dead (hfr d) fun f _ q hq h => ⟨h.1, ?_⟩
    rw [htc q.2 ?_]
    · exact h.2
    · cases hl : r₁.stretches.lookup (e d).val with
      | none => rw [hl] at hq; exact absurd hq List.not_mem_nil
      | some L =>
        rw [hl] at hq
        obtain ⟨s, hs, rfl⟩ := mem_of_lookup_mg hl
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hq⟩)
  · -- the faces
    have hu' : UInv Kt letters decs PM T.wrapRoot := uinv_wrapRoot hu
    set wv : VRec D := ⟨v.root, v.ds, .copy (.cons g .nil)⟩ with hwvdef
    have hgw : wv.tree.hasGhost = true := by simp [hwvdef, hgdef, CTree.hasGhost, CForest.hasGhost, CTree.isGhost]
    have htg : wv.tree.theGhost = g := by simp [hwvdef, hgdef, CTree.theGhost, CForest.theGhost, CTree.isGhost]
    have hglegs : g.legs = G := by simp [hgdef, hG, CTree.legs, CForest.legs]
    have hwvm : wv ∈ T.wrapRoot.verts := by rw [hwv]; simp [hwvdef]
    -- the letters of the dead root
    obtain ⟨hwfg, hword, -⟩ := hu'.tree_ok wv hwvm
    have hread' := (CTree.nodesRead_iff T.wrapRoot.ltr wv.tree hwfg).mp hword.symm
    have hgg : wv.tree.theGhost.isGhost = true := CTree.theGhost_isGhost hgw
    obtain ⟨hl₁, hl₂⟩ := CTree.ghost_letters T.wrapRoot.ltr hgg (CTree.nodesRead_theGhost hread')
    rw [htg] at hl₁ hl₂
    simp only [hgdef, CTree.ghostFirst, CTree.ghostSecond, CTree.ghostWord, List.append_nil, List.nil_append] at hl₁ hl₂
    -- the faces of the state
    have hfrL : ∀ L ∈ T.whites.map (·.ds) ++ facePieces T.pieces, ∀ w ∈ L,
        ∀ n ∈ T.deco.fringeLegs (T.deco.right w), n ∉ G := by
      intro L hL w hw n hn hnG
      have hb := uinv_right_black hu hL hw
      have := ghost_not_fringe hu' hwv hgw (T.S.right w) hb n hn
      rw [htg, hglegs] at this
      exact this hnG
    have hXdeco : X.deco = T.deco.dropSeg G := by
      show (T.wrapRoot.dropGhost₁ Kt).deco = _; rw [OState.dropGhost₁_deco, hgl]; rfl
    have hXrd : ∀ L ∈ T.whites.map (·.ds) ++ facePieces T.pieces,
        X.deco.reading L = (T.deco.reading L).filter (ghostKeep G) := fun L hL => by
      rw [hXdeco]; exact T.deco.dropSeg_reading (hfrL L hL)
    -- one face of the record and of the state
    have hone : ∀ (k : ℕ) (hk : k < r₁.faces.length) {L : List D} (_ : L ∈ T.whites.map (·.ds) ++ facePieces T.pieces)
        {R R' : List ℕ → ℂ}, FaceMatch K r₁ nm e T.deco.entry T.ltr (r₁.faces[k]'hk) L R (T.deco.reading L) →
        (∀ ℓ : ℕ → ℕ, R' ((itemLegs ((T.deco.reading L).filter (ghostKeep G))).map ℓ) =
          ghostCapV (fun n => Kt.dim (T.ltr n).1) [g] (itemLegs (T.deco.reading L))
            (fun ℓ' => R ((itemLegs (T.deco.reading L)).map ℓ')) ℓ) →
        FaceMatch K r₂ nm e X.deco.entry X.ltr
          (((r₁.faces.modify jB fun f => (f.1, f.2.1, N)).map
            fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2))[k]'(by simpa using hk))
          L R' (X.deco.reading L) := by
      intro k hk L hL R R' hfM hR'
      have hfmem : r₁.faces[k]'hk ∈ r₁.faces := List.getElem_mem _
      have hrdL := hXrd L hL
      have hent : ∀ y ∈ dartsOf e (r₁.faces[k]'hk).1, ∀ p, X.deco.entry y p =
          (T.deco.entry y p).filter (ghostKeep G) := by
        intro y hy p
        obtain ⟨-, j, -, hds, -, -⟩ := hfM
        have hyL : y ∈ L := by rw [hds]; exact List.mem_rotate.mpr hy
        rw [hXdeco]
        show (T.deco.fringeLegs (T.deco.right y)).map Sum.inl ++ (T.deco.seg (T.deco.right p)).filter (ghostKeep G) =
          ((T.deco.fringeLegs (T.deco.right y)).map Sum.inl ++ T.deco.seg (T.deco.right p)).filter (ghostKeep G)
        rw [List.filter_append, ghostKeep_map_inl (hfrL L hL y hyL)]
      have hndR : (readingLegs r₁.program nm (Record.faceReading (r₁.faces[k]'hk))).Nodup := by
        obtain ⟨-, -, t, -, hrdt, -⟩ := hfM
        have := uinv_reading_legs_nodup hu hL
        rw [hrdt, itemLegs_map_inl_rotate] at this
        exact List.nodup_rotate.mp this
      obtain ⟨tL, htL⟩ : ∃ t, itemLegs (T.deco.reading L) =
          (readingLegs r₁.program nm (Record.faceReading (r₁.faces[k]'hk))).rotate t := by
        obtain ⟨-, -, t, -, hrdt, -⟩ := hfM
        exact ⟨t, by rw [hrdt, itemLegs_map_inl_rotate]⟩
      rw [List.getElem_map, List.getElem_modify]
      by_cases hkj : k = jB
      · subst hkj
        simp only [if_true]
        have hRL : readingLegs r₁.program nm (Record.faceReading (r₁.faces[k]'hk)) =
            readingLegs r₁.program nm U ++ A ++ B ++ readingLegs r₁.program nm V := by
          rw [hread, readingLegs_append_dead, show near :: far :: V = [near] ++ [far] ++ V from rfl,
            readingLegs_append_dead, readingLegs_append_dead, hnear, hfar]
          simp only [List.append_assoc]
        have hR'' : ∀ ℓ : ℕ → ℕ, R' ((itemLegs (X.deco.reading L)).map ℓ) =
            sumVars (fun n => K.A.dim (X.ltr n).1) (A ++ B)
              (fun ℓ' => (if B.map ℓ' = (A.map ℓ').reverse then 1 else 0) * R ((itemLegs (T.deco.reading L)).map ℓ'))
              ℓ := by
          intro ℓ
          rw [hrdL, hR' ℓ, hdim]
          by_cases hrd : g.legs.any (fun n => decide (n ∈ itemLegs (T.deco.reading L))) = true
          · rw [ghostCapV_one_reads _ hrd, hglegs]
            refine sumVars_congr_on _ _ _ _ ℓ fun ℓ' _ => ?_
            simp [CTree.cupInd, hgdef, CTree.ghostFirst, CTree.ghostSecond]
          · have hG0 : G = [] := by
              by_cases h : G = []
              · exact h
              · exfalso; apply hrd
                obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ h
                rw [List.any_eq_true]
                refine ⟨n, by rw [hglegs]; exact hn, ?_⟩
                rw [htL, decide_eq_true_eq, List.mem_rotate, hRL]
                simp only [hG, List.mem_append] at hn ⊢; tauto
            rw [ghostCapV_one_free _ (by simpa using hrd)]
            have hA0 : A = [] := by simp [hG] at hG0; exact hG0.1
            have hB0 : B = [] := by simp [hG] at hG0; exact hG0.2
            subst hA0 hB0
            simp [sumVars]
        exact faceMatch_close hfM (hcorner _ hfmem) hent hrdL hread hnear hfar hndR (Y := WordNode.dualWord W)
          hl₁ hl₂ hR'' (by rw [hval, length_dualWord']) (by rw [length_dualWord']; exact hseg)
      · simp only [show ¬ (jB = k) from fun h => hkj h.symm, if_false]
        have hR'' : ∀ ℓ : ℕ → ℕ, R' ((itemLegs (X.deco.reading L)).map ℓ) = R ((itemLegs (T.deco.reading L)).map ℓ) := by
          intro ℓ
          rw [hrdL, hR' ℓ]
          refine ghostCapV_one_free _ ?_ _ _
          rw [List.any_eq_false]
          intro n hn hnL
          rw [hglegs] at hn
          rw [decide_eq_true_eq, htL, List.mem_rotate] at hnL
          exact hfree k hk hkj n hnL hn
        exact faceMatch_keep hfM (hcorner _ hfmem) hent hrdL (hfree k hk hkj) hndR hR'' (hold _ hfmem)
    -- the faces after
    set FL := (r₁.faces.modify jB fun f => (f.1, f.2.1, N)).map
      fun f => (f.1, f.2.1.map (List.filter fun it => decide (it.key ≠ κ)), f.2.2) with hFL
    have hlenFL : FL.length = r₁.faces.length := by simp [hFL]
    have h0 : 0 < r₁.faces.length := by rw [hfaces₁]; simp
    have hds₀ : ds₀' = ds₀ := by rw [hp] at hp₀; simpa using hp₀.symm
    subst hds₀
    have hdsL : ds₀' ∈ T.whites.map (·.ds) ++ facePieces T.pieces := List.mem_append_right _ (by rw [hp]; simp [facePieces])
    have hcg : ∀ {L : List D} (_ : L ∈ T.whites.map (·.ds) ++ facePieces T.pieces) (R : List ℕ → ℂ) (ℓ : ℕ → ℕ),
        ghostCap Kt.dim T.wrapRoot.ghostY T.wrapRoot.ghostLegs (itemLegs (T.deco.reading L)) R
          ((itemLegs ((T.deco.reading L).filter (ghostKeep G))).map ℓ) =
        ghostCapV (fun n => Kt.dim (T.ltr n).1) [g] (itemLegs (T.deco.reading L))
          (fun ℓ' => R ((itemLegs (T.deco.reading L)).map ℓ')) ℓ := by
      intro L hL R ℓ
      have := face_fact_vert hu' hwv hgw hL R ℓ
      rw [htg, hglegs] at this
      have hY' : T.wrapRoot.ghostY = g.ghostWord := by rw [hgY]; simp [hgdef, CTree.ghostWord]
      rw [hY', hgl]
      exact this
    have hFL0 : FL = FL[0]'(by rw [hlenFL]; exact h0) :: FL.drop 1 :=
      (List.drop_zero (l := FL)).symm.trans (List.getElem_cons_drop (by rw [hlenFL]; exact h0)).symm
    refine ⟨FL[0]'(by rw [hlenFL]; exact h0), FL.drop 1, by rw [hfaces]; exact hFL0,
      ⟨ds₀', hp, ?_⟩, ws.map fun w => ⟨w.ds, ghostCap Kt.dim T.wrapRoot.ghostY T.wrapRoot.ghostLegs
        (itemLegs (T.deco.reading w.ds)) w.R⟩, ?_, ?_⟩
    · -- the outer face
      set Trd := T.deco.reading ds₀' with hTrd
      have hTo : T.frame.outerReading = Trd.rotate (Trd.idxOf (Sum.inr markOne) + 1) := by
        show Frame.outerReading _ = _
        unfold Frame.outerReading
        simp only [OState.frame, hp]
        rfl
      have hallT : ∀ x ∈ Trd, ∃ n, x = Sum.inl n := by
        obtain ⟨-, -, t, -, hrdt, -⟩ := hfo
        intro x hx
        have hx' : x ∈ T.frame.outerReading := by rw [hTo]; exact List.mem_rotate.mpr hx
        rw [hrdt] at hx'
        obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_rotate.mp hx')
        exact ⟨n, rfl⟩
      obtain ⟨hrT, hleT⟩ := rotate_legShift hallT (Trd.idxOf (Sum.inr markOne) + 1)
      have hout₁ : r₁.faces[0]'h0 = outer := by simp [hfaces₁]
      have F₀ := faceMatch_unrotate_read (k := legShift Trd (Trd.idxOf (Sum.inr markOne) + 1))
        (f := r₁.faces[0]'h0) (rd := Trd) (R := T.outerMap) (by rw [hout₁, ← hrT, ← hTo]; exact hfo) hleT
      have F₁ := hone 0 h0 hdsL F₀ (fun ℓ => hcg hdsL _ ℓ)
      set Xrd := X.deco.reading ds₀' with hXrdd
      have hXrd₀ : Xrd = Trd.filter (ghostKeep G) := hXrd ds₀' hdsL
      have hallX : ∀ x ∈ Xrd, ∃ n, x = Sum.inl n := fun x hx => by
        rw [hXrd₀] at hx; exact hallT x (List.mem_of_mem_filter hx)
      obtain ⟨hrX, hleX⟩ := rotate_legShift hallX (Xrd.idxOf (Sum.inr markOne) + 1)
      have F₂ := faceMatch_rotate_read F₁ hleX
      have hXo : X.frame.outerReading = Xrd.rotate (Xrd.idxOf (Sum.inr markOne) + 1) := by
        show Frame.outerReading _ = _
        unfold Frame.outerReading
        simp only [OState.frame, X, OState.dropGhost₁, OState.wrapRoot, hp]
        rfl
      have hXm : X.outerMap = rotMap (ghostCap Kt.dim T.wrapRoot.ghostY T.wrapRoot.ghostLegs (itemLegs Trd)
          (rotMap T.outerMap 0 (legShift Trd (Trd.idxOf (Sum.inr markOne) + 1))))
          (legShift Xrd (Xrd.idxOf (Sum.inr markOne) + 1)) 0 := by
        show T.wrapRoot.ghostOuter Kt = _
        have hf' : (T.deco.reading ds₀').filter (ghostKeep T.wrapRoot.ghostLegs) = Xrd := by rw [hgl, hXrd₀]
        unfold OState.ghostOuter
        rw [show T.wrapRoot.pieces = [.face ds₀'] from hp]
        show rotMap (ghostCap Kt.dim T.wrapRoot.ghostY T.wrapRoot.ghostLegs (itemLegs Trd)
            (rotMap T.outerMap 0 (legShift Trd (Trd.idxOf (Sum.inr markOne) + 1))))
          (legShift ((T.deco.reading ds₀').filter (ghostKeep T.wrapRoot.ghostLegs))
            (((T.deco.reading ds₀').filter (ghostKeep T.wrapRoot.ghostLegs)).idxOf (Sum.inr markOne) + 1)) 0 = _
        rw [hf']
      rw [hXo, hrX, hXm]
      exact faceMatch_finCongr (by rw [hg]) F₂
    · exact hwp.map _
    · -- the inner faces
      have hw' := List.forall₂_iff_get.mp hwf
      refine List.forall₂_iff_get.mpr ⟨by simp [hlenFL, hfaces₁, hw'.1], fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_drop, List.getElem_map]
      have hi : 1 + i < r₁.faces.length := by
        have := h₁; rw [List.length_drop, hlenFL] at this; omega
      have hiw : i < ws.length := by simpa using h₂
      have hwi : ws[i] ∈ T.whites := hwp.subset (List.getElem_mem _)
      have hL : ws[i].ds ∈ T.whites.map (·.ds) ++ facePieces T.pieces :=
        List.mem_append_left _ (List.mem_map_of_mem hwi)
      have hfM : FaceMatch K r₁ nm e T.deco.entry T.ltr (r₁.faces[1 + i]'hi) ws[i].ds ws[i].R (T.deco.reading ws[i].ds) := by
        have h := hw'.2 i (by rw [hw'.1]; exact hiw) hiw
        simp only [List.get_eq_getElem] at h
        have e₁ : r₁.faces[1 + i]'hi = inner[i]'(by rw [hw'.1]; exact hiw) := by
          simp only [hfaces₁, Nat.add_comm 1 i, List.getElem_cons_succ]
        rw [e₁]; exact h
      exact faceMatch_finCongr (by rw [hg]) (hone (1 + i) hi hL hfM (fun ℓ => hcg hL _ ℓ))
  · -- the letters
    intro t ht a ha
    simp only [Record.strandTrees, hvt₂, hst, List.map_map, List.mem_append, List.mem_map, List.mem_flatMap,
      Function.comp_def] at ht
    rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, q, hq, rfl⟩
    · by_cases hw1 : w.1 = key
      · simp only [hφ, hw1, if_true, RTree.toCTree, RForest.toCForest, CTree.legs, CForest.legs, List.zip_nil_left,
          List.not_mem_nil] at ha
      · simp only [hφ, hw1, if_false] at ha
        rw [htc w.2 (hrt w hw), hg] at ha
        exact hlet _ (List.mem_append_left _ (List.mem_map_of_mem hw)) a ha
    · rw [htc q.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hq⟩))] at ha
      exact hlet _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hq⟩)) a ha
  · -- the readout leaves
    intro t ht o ho
    simp only [Record.rtrees, hvt₂, hst, List.map_map, List.mem_append, List.mem_map, List.mem_flatMap,
      Function.comp_def] at ht
    rcases ht with ⟨w, hw, rfl⟩ | ⟨s, hs, q, hq, rfl⟩
    · by_cases hw1 : w.1 = key
      · simp [hφ, hw1, RTree.readoutLeaves, RForest.readoutLeaves] at ho
      · simp only [hφ, hw1, if_false] at ho
        rw [hwords w.2 (hrt w hw) o ho]
        exact hro w.2 (hrt w hw) o ho
    · have hq' : q.2 ∈ r₁.rtrees := List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hq⟩)
      rw [hwords q.2 hq' o ho]
      exact hro q.2 hq' o ho
  · -- the legs
    have hC₁nd : ((r₁.ctrees nm).flatMap CTree.legs).Nodup := hlg.nodup_iff.mp hu.legs_nodup
    have hvnd : r₁.vertexTrees.Nodup := List.Nodup.of_map _ hkeys
    obtain ⟨wx, hwx, hwx1⟩ : ∃ wx ∈ r₁.vertexTrees, wx.1 = key := by
      obtain ⟨w, hw, h⟩ := List.mem_map.mp (mg_root_mem hD₀ hvm); exact ⟨w, hw, h⟩
    have hGx : ∀ n ∈ G, n ∈ (wx.2.toCTree r₁.program nm).legs := by
      rw [hxw wx hwx hwx1]; intro n hn; simp [hgdef, CTree.legs, CForest.legs]; simpa [hG] using hn
    unfold Record.ctrees at hC₁nd
    rw [List.flatMap_append, List.nodup_append, List.flatMap_map] at hC₁nd
    obtain ⟨hVnd, hSnd, hVS⟩ := hC₁nd
    have hpw := (List.nodup_flatMap.mp hVnd).2
    have hfreeV : ∀ w ∈ r₁.vertexTrees, w.1 ≠ key → ∀ n ∈ (w.2.toCTree r₁.program nm).legs, n ∉ G := by
      intro w hw hw1 n hn hnG
      have hne : w ≠ wx := fun h => hw1 (h ▸ hwx1)
      haveI : Std.Symm (fun a b : ℕ × RTree => List.Disjoint ((fun w : ℕ × RTree =>
          (w.2.toCTree r₁.program nm).legs) a) ((fun w : ℕ × RTree => (w.2.toCTree r₁.program nm).legs) b)) :=
        ⟨fun _ _ h => h.symm⟩
      exact hpw.forall hw hwx hne hn (hGx n hnG)
    have hfreeS : ∀ s ∈ r₁.stretches, ∀ q ∈ s.2, ∀ n ∈ (q.2.toCTree r₁.program nm).legs, n ∉ G := by
      intro s hs q hq n hn hnG
      exact hVS n (List.mem_flatMap.mpr ⟨wx, hwx, hGx n hnG⟩) n
        (List.mem_flatMap.mpr ⟨_, List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hq⟩, hn⟩) rfl
    have hfilt : ∀ L : List ℕ, (∀ n ∈ L, n ∉ G) → L.filter (fun n => !decide (n ∈ G)) = L := fun L hL =>
      List.filter_eq_self.mpr fun n hn => by simp [hL n hn]
    show (T.legs.filter fun n => !decide (n ∈ T.wrapRoot.ghostLegs)).Perm _
    rw [hgl]
    refine (hlg.filter _).trans (List.Perm.of_eq ?_)
    unfold Record.ctrees
    rw [hvt₂, hst, List.flatMap_append, List.flatMap_append, List.filter_append, List.map_map,
      List.flatMap_map, List.flatMap_map, List.flatMap_assoc, List.flatMap_assoc]
    congr 1
    · symm
      refine flatMap_filter_congr _ _ _ _ fun w hw => ?_
      by_cases hw1 : w.1 = key
      · simp only [Function.comp_apply, hφ, hw1, if_true, RTree.toCTree, RForest.toCForest, CTree.legs,
          CForest.legs]
        rw [hxw w hw hw1]
        symm
        refine List.filter_eq_nil_iff.mpr fun n hn => ?_
        simp only [hgdef, CTree.legs, CForest.legs, List.nil_append] at hn
        simp [hG, hn]
      · simp only [Function.comp_apply, hφ, hw1, if_false]
        rw [htc w.2 (hrt w hw), hfilt _ (hfreeV w hw hw1)]
    · symm
      refine flatMap_filter_congr _ _ _ _ fun sq hs => ?_
      rw [List.flatMap_map, List.flatMap_map]
      refine flatMap_filter_congr _ _ _ _ fun q hq => ?_
      have hq' : q.2 ∈ r₁.rtrees := List.mem_append_right _ (List.mem_flatMap.mpr ⟨sq, hs, List.mem_map_of_mem hq⟩)
      rw [htc q.2 hq', hfilt _ (hfreeS sq hs q hq)]
  · -- the corners
    have hv' : (X.verts.map fun u => X.cname u.root) = T.verts.map fun u => T.cname u.root := by
      rw [hXψ, List.map_map]
      refine List.map_congr_left fun u _ => ?_
      by_cases hur : u.root = v.root
      · simp [hψ, hur]; rfl
      · simp [hψ, hur]; rfl
    have hl' : (r₂.ctrees nm).flatMap CTree.leaves = (r₁.ctrees nm).flatMap CTree.leaves := by
      unfold Record.ctrees
      rw [hvt₂, hst, List.flatMap_append, List.flatMap_append, List.map_map, List.flatMap_map, List.flatMap_map,
        List.flatMap_assoc, List.flatMap_assoc]
      congr 1
      · refine List.flatMap_congr fun w hw => ?_
        by_cases hw1 : w.1 = key
        · simp only [Function.comp_apply, hφ, hw1, if_true]
          rw [hxw w hw hw1]; rfl
        · simp only [Function.comp_apply, hφ, hw1, if_false]
          rw [htc w.2 (hrt w hw)]
      · refine List.flatMap_congr fun sq hs => ?_
        rw [List.flatMap_map, List.flatMap_map]
        refine List.flatMap_congr fun q hq => ?_
        rw [htc q.2 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨sq, hs, List.mem_map_of_mem hq⟩))]
    rw [hv', hl']
    exact hcor

theorem agrees_empty_strip (Kt : OpenKit) (s : Bool) :
    CTree.Agrees Kt s (.copy .nil) (.strip [] [] [] (.copy .nil)) := by
  have hc : (CTree.strip [] [] [] (CTree.copy .nil)).clean = .copy .nil := by
    rw [CTree.clean_strip_nil]; rfl
  refine ⟨?_, ?_, fun p hp κ ℓ => ?_⟩
  · have := CTree.items_clean (CTree.strip [] [] [] (CTree.copy .nil)); rw [hc] at this; exact this
  · have := CTree.word_clean (Kt.strand s) (CTree.strip [] [] [] (CTree.copy .nil)); rw [hc] at this; exact this
  · have := CTree.val_clean (Kt.strand s) (CTree.strip [] [] [] (CTree.copy .nil)) p
      (by simpa [OpenKit.strand_q] using hp) κ ℓ
    rw [hc] at this; exact this

/-- **A record describing a state with one empty dead root describes it with that root removed**: the root strip
reads no word, so removing it changes no face. -/
theorem denotesE_drop_empty_root {K : RecordKit} {nm : Naming} {T : OState D}
    (hu : UInv Kt letters decs PM T) {ds₀ : List D} (hp : T.pieces = [.face ds₀]) (hng : NoGhost T)
    {pre post : List (VRec D)} {v : VRec D} (hv : T.verts = pre ++ v :: post)
    (hvt : v.tree = .strip [] [] [] (.copy .nil)) (hother : ∀ u ∈ pre ++ post, u.tree.wrapGhost = u.tree)
    {r : Record} {e : D ≃ Fin r.graph.count} (hD : DenotesE Kt K r nm e T) :
    DenotesE Kt K r nm e (T.wrapRoot.dropGhost₁ Kt) := by
  obtain ⟨-, hXv, hgl, -⟩ := clean₃_one_dead_root Kt hng hv hvt hother
  set X := T.wrapRoot.dropGhost₁ Kt with hX
  have hgl' : T.wrapRoot.ghostLegs = [] := by rw [hgl]; rfl
  have hkeep : ∀ l : List SymPlGH.Decision.Even.Open.Item, l.filter (ghostKeep []) = l := fun l =>
    List.filter_eq_self.mpr fun x _ => by cases x <;> simp [ghostKeep]
  have hdeco : X.deco = T.deco := by
    show (T.wrapRoot.dropGhost₁ Kt).deco = _
    rw [OState.dropGhost₁_deco, hgl']
    show (⟨T.deco.right, T.deco.shore, T.deco.cname, fun d => (T.deco.seg d).filter (ghostKeep []),
      T.deco.fringes⟩ : Deco D) = T.deco
    simp only [hkeep]
  have hwh : X.whites = T.whites := by
    show T.whites.map _ = _
    conv_rhs => rw [← List.map_id T.whites]
    refine List.map_congr_left fun w _ => ?_
    rw [hgl']
    simp [ghostCap]
  have hlegs : X.legs = T.legs := by
    show T.legs.filter _ = _
    rw [hgl']; simp
  have hroots : (T.verts.map VRec.root).Nodup := roots_nodup_mg _ hu.records.vertNodup
  have hvm : v ∈ T.verts := by rw [hv]; simp
  have hpost : ∀ u ∈ pre ++ post, u.root ≠ v.root := by
    intro u hu' h
    rw [hv] at hroots
    simp only [List.map_append, List.map_cons] at hroots
    rcases List.mem_append.mp hu' with hu' | hu'
    · exact (List.nodup_append.mp hroots).2.2 _ (List.mem_map_of_mem hu') _ List.mem_cons_self h
    · exact (List.nodup_cons.mp (List.nodup_append.mp hroots).2.1).1 (h ▸ List.mem_map_of_mem hu')
  set ψ : VRec D → VRec D := fun u => if u.root = v.root then ⟨v.root, v.ds, .copy .nil⟩ else u with hψ
  have hXψ : X.verts = T.verts.map ψ := by
    rw [hXv, hv, List.map_append, List.map_cons]
    have e₁ : ∀ l : List (VRec D), (∀ u ∈ l, u.root ≠ v.root) → l.map ψ = l := fun l hl => by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun u hu' => by simp [hψ, hl u hu']
    rw [e₁ pre fun u hu' => hpost u (List.mem_append_left _ hu'),
      e₁ post fun u hu' => hpost u (List.mem_append_right _ hu')]
    simp [hψ]
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfr, ⟨outer, inner, hfaces₁, ⟨ds₀', hp₀, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlg, hcor⟩ := hD
  have hds₀ : ds₀' = ds₀ := by rw [hp] at hp₀; simpa using hp₀.symm
  subst hds₀
  refine ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs.map ψ, by rw [hXψ]; exact hvp.map ψ, ?_⟩, hfr,
    ⟨outer, inner, hfaces₁, ⟨ds₀', hp, ?_⟩, ws, by rw [hwh]; exact hwp, ?_⟩⟩, hlet, hro, by rw [hlegs]; exact hlg, ?_⟩
  · rw [List.forall₂_map_left_iff]
    refine forall₂_imp_mem_dead hvf fun u hu₀ w _ h => ?_
    by_cases hur : u.root = v.root
    · have hu' : u = v := List.inj_on_of_nodup_map hroots (hvp.subset hu₀) hvm hur
      subst hu'
      simp only [hψ, if_true]
      refine ⟨h.1, ?_⟩
      have hM := h.2
      rw [hvt] at hM
      refine ⟨(agrees_empty_strip Kt _).trans hM.1, ?_⟩
      have hc : (CTree.strip [] [] [] (CTree.copy .nil)).clean = (CTree.copy .nil).clean := by
        rw [CTree.clean_strip_nil]
      have := hM.2; rw [hc] at this; exact this
    · simp only [hψ, hur, if_false]; exact h
  · -- the outer face
    set Trd := T.deco.reading ds₀' with hTrd
    have hTo : T.frame.outerReading = Trd.rotate (Trd.idxOf (Sum.inr markOne) + 1) := by
      show Frame.outerReading _ = _
      unfold Frame.outerReading
      simp only [OState.frame, hp]
      rfl
    have hallT : ∀ x ∈ Trd, ∃ n, x = Sum.inl n := by
      obtain ⟨-, -, t, -, hrdt, -⟩ := hfo
      intro x hx
      have hx' : x ∈ T.frame.outerReading := by rw [hTo]; exact List.mem_rotate.mpr hx
      rw [hrdt] at hx'
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_rotate.mp hx')
      exact ⟨n, rfl⟩
    obtain ⟨hrT, hleT⟩ := rotate_legShift hallT (Trd.idxOf (Sum.inr markOne) + 1)
    have F₀ := faceMatch_unrotate_read (k := legShift Trd (Trd.idxOf (Sum.inr markOne) + 1))
      (rd := Trd) (R := T.outerMap) (by rw [← hrT, ← hTo]; exact hfo) hleT
    have F₁ := faceMatch_rotate_read F₀ hleT
    have hXo : X.frame.outerReading = T.frame.outerReading := by
      show Frame.outerReading ⟨X.deco, _, _, _, _, _, _, _, _⟩ = Frame.outerReading ⟨T.deco, _, _, _, _, _, _, _, _⟩
      rw [hdeco]; rfl
    have hXm : X.outerMap = rotMap (rotMap T.outerMap 0 (legShift Trd (Trd.idxOf (Sum.inr markOne) + 1)))
        (legShift Trd (Trd.idxOf (Sum.inr markOne) + 1)) 0 := by
      show T.wrapRoot.ghostOuter Kt = _
      unfold OState.ghostOuter
      rw [show T.wrapRoot.pieces = [.face ds₀'] from hp]
      show rotMap (ghostCap Kt.dim T.wrapRoot.ghostY T.wrapRoot.ghostLegs (itemLegs Trd)
          (rotMap T.outerMap 0 (legShift Trd (Trd.idxOf (Sum.inr markOne) + 1))))
        (legShift ((T.deco.reading ds₀').filter (ghostKeep T.wrapRoot.ghostLegs))
          (((T.deco.reading ds₀').filter (ghostKeep T.wrapRoot.ghostLegs)).idxOf (Sum.inr markOne) + 1)) 0 = _
      rw [hgl', hkeep]
      simp only [ghostCap, List.any_nil, Bool.false_eq_true, if_false]
      rfl
    have hfX : X.frame.dc = T.frame.dc := hdeco
    rw [hXo, hTo, hrT, hXm, hfX]
    exact F₁
  · rw [hwh] at *
    have hfX : X.frame.dc = T.frame.dc := hdeco
    rw [hfX]
    exact hwf
  · -- the corners
    have hv' : (X.verts.map fun u => X.cname u.root) = T.verts.map fun u => T.cname u.root := by
      rw [hXψ, List.map_map]
      refine List.map_congr_left fun u _ => ?_
      by_cases hur : u.root = v.root
      · simp [hψ, hur]; rfl
      · simp [hψ, hur]; rfl
    rw [hv']; exact hcor

end SymPlGH.Paper.Section14Record
