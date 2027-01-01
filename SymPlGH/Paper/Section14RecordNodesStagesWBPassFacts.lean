module

public import SymPlGH.Paper.Section14RecordNodesStagesWBClear
public import SymPlGH.Paper.Section14RecordNodesStagesWBPass
public import SymPlGH.Paper.Section14RecordNodesWBPass

/-!
# The two passes of the clearing of the unshaded bigon read their stretch in a round (Lemma 14.39 (b))

At a pass made on the face of the disk listed from `a` the place of the pass gives the facts of `WBPassFacts`
(`wbPassFacts_of_spot`); at a pass made on the face listed from `b`, the face listed from `a` (`Record.relistPlain`) and
the record after the pass in it (`Record.wrapMid`) are reached by rows of steps, the place of the pass in the relisted
record gives the facts of `WBPassFacts` there, and the moved stretch followed by the other items of `a` is read at the
end of the relisted face (`wbWrapFacts_of`). So, under the hypotheses of `WBClearOcc`, the two passes of the clearing
have them (`wbClear_passFacts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Spot

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}

/-- **The pieces of the moved stretch are its items**, each read as its node with its orientation. -/
theorem intervalPieces_passFz {c : Record} {k : ℕ} (hS : StageInv K letters c) :
    intervalPieces (c.passFz k) = (c.passMoved k).map c.wlpItemPair := by
  have hmem : ∀ g ∈ c.stretchOf (c.graph.L k), g.2 ∈ c.rtrees := by
    intro t ht
    cases hl : c.stretches.lookup (c.graph.L k) with
    | none => simp [Record.stretchOf, hl] at ht
    | some l =>
      simp only [Record.stretchOf, hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c.graph.L k, l), by rw [e]; simp, ?_⟩)
      exact List.mem_map_of_mem ht
  exact (Record.intervalPieces_wlpItemPair hS.keysNodup hmem).symm

/-- **A pass at its place reads its stretch in a round.** -/
theorem wbPassFacts_of_spot {c : Record} {k : ℕ} (hS : StageInv K letters c) (hs : PassSpot c k) :
    WBPassFacts c k := by
  obtain ⟨h₁, h₂, h₃⟩ := Record.passReadFacts_of_spot hS hs
  exact ⟨fun _ => h₁, fun _ => h₂, fun _ => h₃⟩

/-- **A wrapped pass reads its stretch in a round of the relisted record**, both records on its way reached by rows of
steps. -/
theorem wbWrapFacts_of (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    {r : Record} {k : ℕ} (hS : StageInv K letters r) (hFs : r.FormsSound K Kt) {fi : ℕ} (hfi : fi < r.faces.length)
    {mid : List ℕ} (hwrap : (r.faceGet fi).1 = r.passB k :: mid ++ [r.passA k])
    (hs₁ : PassSpot (r.relistPlain fi (r.wrapJ fi)) k)
    (hc : ((r.relistPlain fi (r.wrapJ fi)).passCupFace k).2.2 ≠ r.exprs.length)
    (hcn : ((r.vertexTrees.map Prod.snd).flatMap RTree.cornerNames).count (r.passCn k) = 1)
    (hkW : ∀ f ∈ (r.relistPlain fi (r.wrapJ fi)).faces, r.passA k ∈ f.1 → k ∉ f.1)
    (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    WBWrapFacts Cat (K := K) r k fi := by
  obtain ⟨hf1, hfront, hj⟩ := wrap_front hS hfi hwrap r.exprs.length
  set r₁ := r.relistPlain fi (r.wrapJ fi) with hr₁
  have hS₁ := relistPlain_stageInv hS hK hfi hj
  have hF₁ := relistPlain_formsSoundOff (j := r.wrapJ fi) hS hK hfi hFs
  have hP₁ := plusInvCover_relistPlain htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP
  have hO₁ := relistPlain_occsKept htr hCat hNew hK (hWL _) (hOW _) hS hfi hj hP
  have hform₁ : ∃ fm ∈ r₁.forms, fm.node = (r₁.passCupFace k).2.2 := hF₁.2 _ (passCupFace_mem hs₁.face_k).1 hc
  obtain ⟨hP₂, -⟩ := plusInvCover_passRec_spot hF htr hCat hNew hK hdim PL M hWL hOW hS₁ hs₁ hcn hF₁ hc hform₁
    hkW hP₁
  obtain ⟨hS₂, -⟩ := passRec_stageInv_off hS₁ hF₁ hs₁ hc hK hdim PL M
  have hO₂ := passRec_spot_occsKept hF htr hCat hNew hK hdim PL M hWL hOW hS₁ hs₁ hcn hF₁ hc hform₁ hkW hP₁
  refine ⟨⟨hP₁.1.runs, runRow_of_occRow hF hS.backward hS₁.backward hP.1.runs hP₁.1.runs hS.keysNodup
      hS.treesBelow hS₁.keysNodup hS₁.treesBelow hO₁.occRow⟩,
    ⟨hP₂.1.runs, runRow_of_occRow hF hS.backward hS₂.backward hP.1.runs hP₂.1.runs hS.keysNodup
      hS.treesBelow hS₂.keysNodup hS₂.treesBelow (hO₁.trans hO₂).occRow⟩, wbPassFacts_of_spot hS₁ hs₁, ?_⟩
  have hmem₁ : r.relistFace fi (r.wrapJ fi) r.exprs.length ∈ r₁.faces := by
    rw [hr₁, relistPlain_faces]
    exact List.mem_iff_getElem.mpr ⟨fi, by simpa using hfi, by simp⟩
  have haf₁ : r₁.passA k ∈ (r.relistFace fi (r.wrapJ fi) r.exprs.length).1 := by
    rw [hf1]; exact List.mem_cons_self
  have hpre := stretch_prefix hS₁ hmem₁ haf₁
  rw [passR_a hs₁, stretchItems_lk] at hpre
  change r.passMoved k <+: faceItems (r.relistFace fi (r.wrapJ fi) r.exprs.length) (r.passA k) at hpre
  rw [← hfront] at hpre
  have hsplit : r.relistFront fi (r.wrapJ fi) =
      r.passMoved k ++ (r.relistFront fi (r.wrapJ fi)).drop (r.passMoved k).length := by
    obtain ⟨t, ht⟩ := hpre
    rw [← ht]; simp
  refine ⟨_, hmem₁, ?_⟩
  rw [intervalPieces_passFz hS, ← List.map_append, ← hsplit, relist_reading' hj, List.map_append]
  exact (List.suffix_append _ _).isInfix

end Spot

section Auto

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
  {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ} {pre post : List (VRec Dt)} {ds₀ : List Dt}

/-- **A pass of the clearing reads its stretch in a round**: on the face listed from `a`, at the record; on the face
listed from `b`, in the relisted record. -/
theorem passAuto_facts (hrot : ops.rotInv = true) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hF : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (hS : StageInv K letters r) (hFs : r.FormsSound K Kt)
    (hSP : r.StretchPieces) (hK : K.DetachedLocal)
    (inv : StateInv Kt letters decs PM s) (hsup : Supply s.ltr) (hp : s.pieces = [.face ds₀])
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (i : ℕ) (hfi : r.diskIdx i < r.faces.length)
    (hdisk : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] ∨
      (r.faceGet (r.diskIdx i)).1 = [r.passB (e k).val, r.passA (e k).val])
    (hk : (e k).val ∉ (r.faceGet (r.diskIdx i)).1) (hP : PlusInv Cat K r ∧ FaceCover Cat K r) :
    (r.passFz (e k).val ≠ [] → (r.faceGet (r.diskIdx i)).1.head? = some (r.passA (e k).val) →
      WBPassFacts r (e k).val) ∧
    (r.passFz (e k).val ≠ [] → (r.faceGet (r.diskIdx i)).1.head? ≠ some (r.passA (e k).val) →
      WBWrapFacts Cat (K := K) r (e k).val (r.diskIdx i)) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  have hkm := inv.cname_mark k dat.black
  have hv : (⟨r₀, ds, T.stripMarks.gclean⟩ : VRec Dt) ∈ (s.canon Kt).verts := by
    rw [canon_verts_pass (Kt := Kt) dat]; exact List.mem_append_right _ List.mem_cons_self
  have hl : (s.canon Kt).cname k ∈ (T.stripMarks.gclean).leaves := by
    have hl := dat.leaf_k (inv.passNorm k)
    change s.cname k ∈ T.leaves at hl
    show s.cname k ∈ _
    rw [CTree.leaves_gclean]
    exact CTree.mem_leaves_stripMarks_of_ne hkm.1 hkm.2 hl
  have hfrc : ∀ f ∈ (s.canon Kt).fringes ((s.canon Kt).S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = (s.canon Kt).legWord f.2.legs := fun f hf => by
    obtain ⟨-, h₁, h₂, -⟩ := hu.fringe_ok _ f hf
    exact ⟨h₁, h₂⟩
  have hb := dat.black
  have hne := dat.a_ne_b (inv.passNorm k)
  have hcn := spot_corner_once hD hu.leaves_nodup hb hv hl
  have hab : r.passA (e k).val ≠ r.passB (e k).val := by
    intro h
    have hnd := face_nodup hS (faceGet_mem hfi)
    rcases hdisk with h' | h' <;> rw [h', h] at hnd <;> simp at hnd
  refine ⟨fun hz hlin => ?_, fun hz hlin => ?_⟩
  · have hwc := intervalWord_ne_of_passFz hD hu hS hSP hz
    have hdl : (r.faceGet (r.diskIdx i)).1 = [r.passA (e k).val, r.passB (e k).val] := by
      rcases hdisk with h' | h'
      · exact h'
      · rw [h'] at hlin; simp at hlin; exact absurd hlin.symm hab
    have hspot := passSpot_of_state hD hu hS hb hne hfrc hwc hv hl
      ⟨_, faceGet_mem hfi, [], [], by rw [hdl]; rfl⟩
    exact wbPassFacts_of_spot hS hspot
  · have hdw : (r.faceGet (r.diskIdx i)).1 = r.passB (e k).val :: [] ++ [r.passA (e k).val] := by
      rcases hdisk with h' | h'
      · rw [h'] at hlin; simp at hlin
      · rw [h']; rfl
    obtain ⟨hf1, -, hj⟩ := wrap_front hS hfi hdw r.exprs.length
    have hD₁ := relistPlain_denotesE hS hK hfi hj hD
    have hS₁ := relistPlain_stageInv hS hK hfi hj
    have hwc := intervalWord_ne_of_passFz hD₁ hu hS₁ hSP hz
    have hspot := passSpot_of_state hD₁ hu hS₁ hb hne hfrc hwc hv hl (wrap_face_a hS hfi hdw)
    have hk₁ : (e k).val ∉ (r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length).1 := by
      intro h; exact hk ((List.mem_rotate).mp h)
    have hmem₁ : r.relistFace (r.diskIdx i) (r.wrapJ (r.diskIdx i)) r.exprs.length ∈
        (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces := by
      rw [relistPlain_faces]
      exact List.mem_iff_getElem.mpr ⟨r.diskIdx i, by simpa using hfi, by simp⟩
    obtain ⟨hcf', hkc⟩ := passCupFace_mem hspot.face_k
    have hc : ((r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).passCupFace (e k).val).2.2 ≠ r.exprs.length := by
      rcases mem_relistPlain_faces hcf' with h | ⟨j', hj', -, h⟩
      · rw [h] at hkc; exact absurd hkc hk₁
      · have := content_lt_of_stage hS (List.getElem_mem hj'); rw [h] at this; exact Nat.ne_of_lt this
    have hkW : ∀ f ∈ (r.relistPlain (r.diskIdx i) (r.wrapJ (r.diskIdx i))).faces,
        r.passA (e k).val ∈ f.1 → (e k).val ∉ f.1 := by
      intro f hf ha
      have e' := face_unique hS₁ hf hmem₁ ha (by rw [hf1]; simp)
      rw [e']; exact hk₁
    exact wbWrapFacts_of hF htr hCat hNew hK hdim PL M hWL hOW hS hFs hfi hdw hspot hc hcn hkW hP

end Auto

section Passes

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

variable (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The two passes after the clearings of the vertices read their stretches in rounds.** -/
theorem wbPasses_passFacts (hrot : ops.rotInv = true) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f)
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) (hK : K.DetachedLocal)
    (laws : KitLaws Kt letters decs) {X : OState Dt} {d : Dt} (hX : OpenInv Kt letters decs PM X) (h : WBAt X d)
    {ds₀ : List Dt} (hp : X.pieces = [.face ds₀])
    (G₅ : ∀ x ∈ (X.wbStage₅ d).blacks.flatten, ((X.wbStage₅ d).fringes x).any fringeHasGhost = false)
    (G₆ : ∀ x ∈ (X.wbStage₆ Kt d).blacks.flatten, ((X.wbStage₆ Kt d).fringes x).any fringeHasGhost = false)
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count}
    (hD : DenotesE Kt K r nm e ((X.wbStage₅ d).canon Kt)) (hS : StageInv K letters r) (hF : r.FormsSound K Kt)
    (hP : r.StretchPieces)
    (hFC : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hts : ExprsTgtShape r.exprs) (hrs : r.RotSides) (hPl : PlusInv Cat K r ∧ FaceCover Cat K r) :
    ((r.passFz (r.graph.Linv (r.graph.R (e d).val)) ≠ [] →
        (r.faceGet (r.diskIdx (e d).val)).1.head? = some (r.passA (r.graph.Linv (r.graph.R (e d).val))) →
        WBPassFacts r (r.graph.Linv (r.graph.R (e d).val))) ∧
      (r.passFz (r.graph.Linv (r.graph.R (e d).val)) ≠ [] →
        (r.faceGet (r.diskIdx (e d).val)).1.head? ≠ some (r.passA (r.graph.Linv (r.graph.R (e d).val))) →
        WBWrapFacts Cat (K := K) r (r.graph.Linv (r.graph.R (e d).val)) (r.diskIdx (e d).val))) ∧
    (((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).passFz
          (r.graph.Linv (r.graph.Linv (e d).val)) ≠ [] →
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faceGet
          ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val)).1.head? =
          some ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).passA
            (r.graph.Linv (r.graph.Linv (e d).val))) →
        WBPassFacts (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val)
          (r.graph.Linv (r.graph.Linv (e d).val))) ∧
      ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).passFz
          (r.graph.Linv (r.graph.Linv (e d).val)) ≠ [] →
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faceGet
          ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val)).1.head? ≠
          some ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).passA
            (r.graph.Linv (r.graph.Linv (e d).val))) →
        WBWrapFacts Cat (K := K) (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val)
          (r.graph.Linv (r.graph.Linv (e d).val))
          ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val))) ∧
    (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val <
      (r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faces.length ∧
    ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faceGet
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val)).2.1.length =
      ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).faceGet
        ((r.wbPassFirst ops (r.graph.Linv (r.graph.R (e d).val)) (e d).val).diskIdx (e d).val)).1.length := by
  obtain ⟨hst₅, -, dat₁, hst₆, -, dat₂⟩ := WBAt.wbClear_passData laws hX h
  have hdim : K.A.dim = Kt.dim := hD.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hφd : φd = X.S.left (X.S.right d) := rfl
  set k₁ := X.S.left⁻¹ (X.S.right d) with hk₁
  set k₂ := X.S.left⁻¹ (X.S.left⁻¹ d) with hk₂
  have ek₁ : r.graph.Linv (r.graph.R (e d).val) = (e k₁).val := by rw [← hR, vac_Linv_e hL]
  have ek₂ : r.graph.Linv (r.graph.Linv (e d).val) = (e k₂).val := by rw [vac_Linv_e hL, vac_Linv_e hL]
  have Lk₁ : X.S.left k₁ = X.S.right d := WBAt.left_left_inv X _
  have LLk₁ : X.S.left (X.S.left k₁) = φd := by rw [Lk₁, hφd]
  have Lk₂ : X.S.left k₂ = X.S.left⁻¹ d := WBAt.left_left_inv X _
  have LLk₂ : X.S.left (X.S.left k₂) = d := by rw [Lk₂, WBAt.left_left_inv]
  have hRR : ∀ x, X.S.right (X.S.right x) = x := fun x => X.C.pairInvolutive x
  have hne : φd ≠ d := h.phi_ne
  have hns : ¬ X.S.left.SameCycle d φd := h.not_sameVertex
  -- the darts of the two passes
  have hA₁ : r.passA (e k₁).val = (e d).val := by
    unfold Record.passA; rw [← hL, ← hR, Lk₁, hRR]
  have hB₁ : r.passB (e k₁).val = (e φd).val := by
    unfold Record.passB; rw [← hL, ← hL, LLk₁]
  have hk₁d : k₁ ≠ d := by
    intro hk; apply hns
    have := sameCycle_left_left X.S d
    rwa [← hk, LLk₁, hk] at this
  have hk₁φ : k₁ ≠ φd := by
    intro hk; apply h.left_left_phi_ne
    rw [← hφ, ← hk]; exact LLk₁.trans hk.symm
  have hk₂d : k₂ ≠ d := by
    intro hk; apply h.left_left_ne
    rw [← hk]; exact LLk₂.trans hk.symm
  have hk₂φ : k₂ ≠ φd := by
    intro hk; apply hns
    have := sameCycle_left_left X.S φd
    rw [← hk, LLk₂] at this
    rw [hk] at this
    exact this.symm
  have hev : ∀ {x y : Dt}, x ≠ y → (e x).val ≠ (e y).val := fun hxy h => hxy (e.injective (Fin.ext h))
  -- the disk of the record after the clearings
  obtain ⟨w₅, hw₅, hdw₅⟩ := WBAt.disk_mem hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩
  have hds₅ := WBAt.disk_ds hst₅.inv (st := X.wbStage₅ d) ⟨h.move, h.white, h.shoreL⟩ hw₅ hdw₅
  obtain ⟨w, hw, hwd⟩ : ∃ w ∈ ((X.wbStage₅ d).canon Kt).whites, w.ds = w₅.ds := by
    have := List.mem_map_of_mem (f := (·.ds)) hw₅
    rw [← canon_whites_ds_wb] at this
    obtain ⟨w, hw, hwd⟩ := List.mem_map.mp this
    exact ⟨w, hw, hwd⟩
  obtain ⟨hfi, hdisk⟩ := disk_face hD hS hw hne.symm (by rw [hwd]; exact hds₅)
  -- the first pass
  have hp₅ : (X.wbStage₅ d).pieces = [.face ds₀] := hp
  have hbk₁ : (X.wbStage₅ d).S.left ((X.wbStage₅ d).S.left k₁) ≠ k₁ := by
    show X.S.left (X.S.left k₁) ≠ k₁
    rw [LLk₁]; exact hk₁φ.symm
  have hdisk₁ : (r.faceGet (r.diskIdx (e d).val)).1 = [r.passA (e k₁).val, r.passB (e k₁).val] ∨
      (r.faceGet (r.diskIdx (e d).val)).1 = [r.passB (e k₁).val, r.passA (e k₁).val] := by
    rw [hA₁, hB₁]; exact hdisk
  have hkf₁ : (e k₁).val ∉ (r.faceGet (r.diskIdx (e d).val)).1 := by
    rcases hdisk with h' | h' <;> rw [h'] <;> simp [hev hk₁d, hev hk₁φ]
  obtain ⟨nm₃, e₃, he₃, hD₃, hS₃, hF₃, hP₃, hg₃, hd₃, hl₃, hz₃, hc₃⟩ := wbPassFirst_next ops hrot hdim PL M hbank hD hS
    hF hP hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ hbk₁ (e d).val hfi hdisk₁ hkf₁
  have hQ₃ := plusInvCover_wbPassFirst ops hrot hdim PL M hbank hFC htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hF hP
    hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ (e d).val hfi hdisk₁ hkf₁ hts hrs hPl
  have hO₃ := wbPassFirst_occsKept ops hrot hdim PL M hbank hFC htr hCat hNew hWL hOW hrc hSp hnil happ hD hS hF hP
    hK laws hst₅.inv hst₅.supply hp₅ dat₁ G₅ (e d).val hfi hdisk₁ hkf₁ hts hrs hPl
  have hts₃ : ExprsTgtShape (r.wbPassFirst ops (e k₁).val (e d).val).exprs := by
    refine TgtGrow.shape ?_ hts
    unfold Record.wbPassFirst; split
    · exact TgtGrow.refl _
    · exact passAuto_tgtGrow ops r _ _
  have hrs₃ : (r.wbPassFirst ops (e k₁).val (e d).val).RotSides := (Record.wbPassFirst_rotGrow ops hrot r _ _).2 hrs
  rw [ek₁, ek₂]
  -- the second pass
  have hD₃' : DenotesE Kt K (r.wbPassFirst ops (e k₁).val (e d).val) nm₃ e₃ ((X.wbStage₆ Kt d).canon Kt) := hD₃
  have hp₆ : (X.wbStage₆ Kt d).pieces = [.face (ds₀.drop (turnTo (X.S.right (X.S.left k₁)) ds₀) ++
      ds₀.take (turnTo (X.S.right (X.S.left k₁)) ds₀))] := by
    show (X.wbStage₅ d).pieces.map (Piece.rotateBy (turnTo (X.S.right (X.S.left k₁)))) = _
    rw [hp₅]; rfl
  have hbk₂ : (X.wbStage₆ Kt d).S.left ((X.wbStage₆ Kt d).S.left k₂) ≠ k₂ := by
    rw [show (X.wbStage₆ Kt d).S = X.S from passNext_S_wb ..]
    rw [LLk₂]; exact hk₂d.symm
  have hidx : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val = r.diskIdx (e d).val := diskIdx_eq_of_dartsAt (hd₃ _)
  have hfi₃ : (r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val < (r.wbPassFirst ops (e k₁).val (e d).val).faces.length := by
    rw [hidx, length_eq_of_dartsAt (hd₃ (e d).val)]; exact hfi
  have hgL : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.L n = r.graph.L n := fun n => by rw [hg₃]
  have hgR : ∀ n, (r.wbPassFirst ops (e k₁).val (e d).val).graph.R n = r.graph.R n := fun n => by rw [hg₃]
  have hA₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val = (e φd).val := by
    unfold Record.passA; rw [hgL, hgR, he₃, ← hL, Lk₂, ← hR, ← h.right_phi, hRR]
  have hB₂ : (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val = (e d).val := by
    unfold Record.passB; rw [hgL, hgL, he₃, ← hL, ← hL, LLk₂]
  have hlist₃ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e d).val, (e φd).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet (r.diskIdx (e d).val)).1 = [(e φd).val, (e d).val] := by
    by_cases hz : r.passFz (e k₁).val = []
    · rw [hz₃ hz]; exact hdisk
    · left; rw [hl₃ hz, hA₁, hB₁]
  have hdisk₂ : ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val] ∨
      ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 = [(r.wbPassFirst ops (e k₁).val (e d).val).passB (e₃ k₂).val, (r.wbPassFirst ops (e k₁).val (e d).val).passA (e₃ k₂).val] := by
    rw [hA₂, hB₂, hidx]
    rcases hlist₃ with h' | h'
    · exact .inr h'
    · exact .inl h'
  have hkf₂ : (e₃ k₂).val ∉ ((r.wbPassFirst ops (e k₁).val (e d).val).faceGet ((r.wbPassFirst ops (e k₁).val (e d).val).diskIdx (e d).val)).1 := by
    rw [hidx, he₃]
    rcases hlist₃ with h' | h' <;> rw [h'] <;> simp [hev hk₂d, hev hk₂φ]
  rw [← he₃ k₂]
  have A₁ := passAuto_facts ops hrot hdim PL M hFC htr hCat hNew hWL hOW hD hS hF hP hK hst₅.inv hst₅.supply hp₅
    dat₁ G₅ (e d).val hfi hdisk₁ hkf₁ hPl
  have A₂ := passAuto_facts ops hrot (hD₃'.1) PL M hFC htr hCat hNew hWL hOW hD₃' hS₃ hF₃ hP₃ hK hst₆.inv
    hst₆.supply hp₆ dat₂ G₆ (e d).val hfi₃ hdisk₂ hkf₂ hQ₃
  exact ⟨A₁, A₂, hfi₃, hS₃.facesNodup.2.2 _ (faceGet_mem hfi₃)⟩

end Passes

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The two passes of the clearing read their stretches in rounds** (Lemma 14.39 (b)), under the hypotheses of
`WBClearOcc`: on the face listed from `a`, the facts of `WBPassFacts`; on the face listed from `b`, those of
`WBWrapFacts`; and the disk of the record after the first pass is a face with an entry for each dart. -/
theorem wbClear_passFacts
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hFC : Cat.FlatCat) (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws) (hrc : Cat.RotCovered K ops)
    (hSp : Cat.LettersSpelled letters) (hnil : ∀ M, Cat.trW [] M = M)
    (happ : ∀ (X Z : Word) (M : ℕ), Cat.trW (X ++ Z) M = Cat.trW X (Cat.trW Z M))
    (hK : K.DetachedLocal) (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters) :
    ∀ (st : OState Dt) (r : Record) (nm : Naming)
    (e : Dt ≃ Fin r.graph.count) (ds : List Dt) (c d : Dt),
    KitLaws Kt letters decs → (∀ c ∈ letters, 0 < Kt.dim c) →
    ops.rotInv = true → PassLaws Kt letters → MapClosure K.A.dim letters (fun v => K.gen v.src v.tgt v.f) →
    (∀ fm ∈ r.forms, OptBank (fun s b => K.bank s (K.wire b)) true fm.right ∧
      OptBank (fun s b => K.bank s (K.wire b)) false fm.left) →
    DenotesE Kt K r nm e st → UInv Kt letters decs PM st → st.Clean → StageInv K letters r → r.TreesNormal →
    r.FormsSound K Kt →
    st.pieces = [.face ds] → LiftSpot st ds c → OpenInv Kt letters decs PM (st.liftAt c) →
    WBAt (st.liftAt c) d →
    ExprsTgtShape r.exprs → r.RotSides → PlusInv Cat K r ∧ FaceCover Cat K r →
    ((r.wbClearC₂ (e d).val).passFz (r.graph.Linv (r.graph.R (e d).val)) ≠ [] →
        ((r.wbClearC₂ (e d).val).faceGet ((r.wbClearC₂ (e d).val).diskIdx (e d).val)).1.head? =
          some ((r.wbClearC₂ (e d).val).passA (r.graph.Linv (r.graph.R (e d).val))) →
        WBPassFacts (r.wbClearC₂ (e d).val) (r.graph.Linv (r.graph.R (e d).val))) ∧
      ((r.wbClearC₂ (e d).val).passFz (r.graph.Linv (r.graph.R (e d).val)) ≠ [] →
        ((r.wbClearC₂ (e d).val).faceGet ((r.wbClearC₂ (e d).val).diskIdx (e d).val)).1.head? ≠
          some ((r.wbClearC₂ (e d).val).passA (r.graph.Linv (r.graph.R (e d).val))) →
        WBWrapFacts Cat (K := K) (r.wbClearC₂ (e d).val) (r.graph.Linv (r.graph.R (e d).val))
          ((r.wbClearC₂ (e d).val).diskIdx (e d).val)) ∧
      ((r.wbClearC₃ ops (e d).val).passFz (r.graph.Linv (r.graph.Linv (e d).val)) ≠ [] →
        ((r.wbClearC₃ ops (e d).val).faceGet ((r.wbClearC₃ ops (e d).val).diskIdx (e d).val)).1.head? =
          some ((r.wbClearC₃ ops (e d).val).passA (r.graph.Linv (r.graph.Linv (e d).val))) →
        WBPassFacts (r.wbClearC₃ ops (e d).val) (r.graph.Linv (r.graph.Linv (e d).val))) ∧
      ((r.wbClearC₃ ops (e d).val).passFz (r.graph.Linv (r.graph.Linv (e d).val)) ≠ [] →
        ((r.wbClearC₃ ops (e d).val).faceGet ((r.wbClearC₃ ops (e d).val).diskIdx (e d).val)).1.head? ≠
          some ((r.wbClearC₃ ops (e d).val).passA (r.graph.Linv (r.graph.Linv (e d).val))) →
        WBWrapFacts Cat (K := K) (r.wbClearC₃ ops (e d).val) (r.graph.Linv (r.graph.Linv (e d).val))
          ((r.wbClearC₃ ops (e d).val).diskIdx (e d).val)) ∧
      (r.wbClearC₃ ops (e d).val).diskIdx (e d).val < (r.wbClearC₃ ops (e d).val).faces.length ∧
      ((r.wbClearC₃ ops (e d).val).faceGet ((r.wbClearC₃ ops (e d).val).diskIdx (e d).val)).2.1.length =
        ((r.wbClearC₃ ops (e d).val).faceGet ((r.wbClearC₃ ops (e d).val).diskIdx (e d).val)).1.length := by
  intro st r nm e ds c d laws _ hrot PL M _ hD hu hcl hS hN hF hp spot hoi h hts hRS hP
  set X := st.liftAt c with hX
  have hpX : X.pieces = [.face ds] := hp
  have hD₀ := denotesE_canon_liftAt hu hcl hp spot hD
  have hdim : K.A.dim = Kt.dim := hD₀.1
  have hL : ∀ x, (e (X.S.left x)).val = r.graph.L (e x).val := fun x => hD₀.2.1.1 x
  have hR : ∀ x, (e (X.S.right x)).val = r.graph.R (e x).val := fun x => hD₀.2.1.2.1 x
  set φd := SymPlGH.Decision.Even.Open.facePerm X.S d with hφ
  have hFd : r.graph.F (e d).val = (e φd).val := by
    show r.graph.L (r.graph.R (e d).val) = _
    rw [← hR, ← hL, hφ]; rfl
  -- the first clearing
  have hu₀ := uinv_canon_of_stateInv hoi.inv hoi.supply hpX
  obtain ⟨v, hv, hdv⟩ := uinv_vert_of_dart hu₀ d
  have hs₁ : ClearSpot r (e d).val := clearSpot_of_denotesE hu₀ hD₀ hS hv hdv h.black_d
    (fun hi => hN.1 _ (List.getElem_mem hi))
  obtain ⟨hS₁, hF₁⟩ := Record.clearVertex_stageInv hK hdim PL M hS hF hs₁
  have hP₁ : PlusInv Cat K (r.clearVertex (e d).val) ∧ FaceCover Cat K (r.clearVertex (e d).val) :=
    ⟨plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hFC hK hs₁ hS hF hS₁ hP.1 hP.2,
      faceCover_clearVertex hFC hCat hNew hK hs₁ hS hS₁ hF (hWL _) (hOW _) (hWL _) (hOW _) hP.1 hP.2⟩
  -- the second clearing
  obtain ⟨nm₁, hD₁⟩ : ∃ nm₁, DenotesE Kt K (r.clearVertex (e d).val) nm₁ (clearEnum r (e d).val e)
      ((wbClearX X d).canon Kt) :=
    clearVertex_canon (wbClearAt_x laws hu hcl spot hoi h) hoi.inv hpX hoi.supply hD₀ hS hK hS.itemsOfTrees
  have hX₁ := WBAt.openInv_wbClearX laws hoi h
  have hu₁ := uinv_canon_of_stateInv hX₁.inv hX₁.supply (ds := ds) hpX
  obtain ⟨v₁, hv₁, hyv₁⟩ := uinv_vert_of_dart hu₁ φd
  have hs₂ : ClearSpot (r.clearVertex (e d).val) (e φd).val :=
    clearSpot_clearVertex hD₀ hN h.not_sameVertex (fun _ => rfl) hu₁ hD₁ hS₁ hv₁ hyv₁ h.black_phi
  obtain ⟨hS₂', -⟩ := Record.clearVertex_stageInv hK hdim PL M hS₁ hF₁ hs₂
  have hO₁ := clearVertex_occsKept Cat K htr hWL hOW hCat hNew hFC hK hs₁ hS hF hS₁ hP.1 hP.2
  have hO₂ : Record.OccsKept Cat K (r.clearVertex (e d).val)
      ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) := by
    rw [hFd]; exact clearVertex_occsKept Cat K htr hWL hOW hCat hNew hFC hK hs₂ hS₁ hF₁ hS₂' hP₁.1 hP₁.2
  have hP₂ : PlusInv Cat K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) ∧
      FaceCover Cat K ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)) := by
    rw [hFd]
    exact ⟨plusInv_clearVertex_of Cat K htr hWL hOW hCat hNew hFC hK hs₂ hS₁ hF₁ hS₂' hP₁.1 hP₁.2,
      faceCover_clearVertex hFC hCat hNew hK hs₂ hS₁ hS₂' hF₁ (hWL _) (hOW _) (hWL _) (hOW _) hP₁.1 hP₁.2⟩
  have hts₂ : ExprsTgtShape ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).exprs :=
    ((clearVertex_tgtGrow r _).trans (clearVertex_tgtGrow _ _)).shape hts
  have hrs₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).RotSides :=
    (Record.clearVertex_rotGrow hS₁ (r.graph.F (e d).val)).2 ((Record.clearVertex_rotGrow hS (e d).val).2 hRS)
  -- the two clearings on the state, and the passes
  obtain ⟨nm₂, e₂, he₂, hD₂, hS₂, hF₂, hSP₂⟩ := wbClears_canon hK PL M laws hu hcl hp spot hoi h hD₀ hS hF hN
  obtain ⟨G₅, G₆⟩ := wbStages_ghostFree hu hp spot hoi h hcl
  obtain ⟨nm₄, e₄, he₄, hD₄, hS₄, -⟩ := wbPasses_next ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂
  have hP₄ := plusInvCover_wbPasses ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  have hO₄ := wbPasses_occsKept ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  have hgr₂ : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph = r.graph := by
    rw [Record.clearVertex_graph, Record.clearVertex_graph]
  have hi₂ : (e₂ d).val = (e d).val := he₂ d
  have hk1 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.R (e₂ d).val) =
        r.graph.Linv (r.graph.R (e d).val) := by rw [hi₂, hgr₂]
  have hk2 : ((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv
      (((r.clearVertex (e d).val).clearVertex (r.graph.F (e d).val)).graph.Linv (e₂ d).val) =
        r.graph.Linv (r.graph.Linv (e d).val) := by rw [hi₂, hgr₂]
  rw [hk1, hk2, hi₂] at hP₄ hS₄ hO₄
  have hT := wbPasses_passFacts ops hrot PL M hbank hK laws hoi h hpX G₅ G₆ hD₂ hS₂ hF₂ hSP₂ hFC htr hCat hNew
    hWL hOW hrc hSp hnil happ hts₂ hrs₂ hP₂
  rw [hk1, hk2, hi₂] at hT
  obtain ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅, a₆⟩ := hT
  exact ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩

end SymPlGH.Paper.Section14Record
