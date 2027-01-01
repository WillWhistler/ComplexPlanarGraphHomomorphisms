module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2NormPlus
public import SymPlGH.Paper.Section14RecordPlusRunsFaceCoverNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseMove
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotCover

/-!
# The contraction keeps the cover of the faces (Lemma 14.8, Lemma 14.23)

The cover of the faces (`FaceCover`) is carried through the stages of the contraction as the invariant of the
expansion is (`m2Op_moveSpecPlus_of`): the rotation, read on the view (`M2RotCover`); the subdivision
(`M2SubdivCover`); the one step of the normal form, which keeps the items of the subdivision, merges `K₀` with a
crossing (`m2_merge_faceCover`) or absorbs it into a readout leaf (`m2_absorb_faceCover`), by the forward maps of
the blocks (`faceCover_merge`, `faceCover_absorb`); and the closing against `K₀` (`m2CloseStage_plus`). So the
contraction keeps the cover of the faces (`m2Op_moveSpecCover_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Norm

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)
variable {V rs r₁ : Record} {d : ℕ}

/-- **The merging of `K₀` with the crossing at the root of the re-rooted tree of `x` keeps the cover of the faces.** -/
theorem m2_merge_faceCover (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {k₂ p₂ : ℕ} {inv₂ : Bool} {c₂ : RTree}
    (htx : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂) (hvx : (V.m2Tx d).VertexNormal) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, MergeSegs (2 * V.keyBound) k₂ (V.m2Wy d).2 p₂ its)
    (hP : FaceCover Cat K rs) : FaceCover Cat K r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  rw [htx] at hvx
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.crossing k₂ p₂ inv₂ c₂) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_merge_parts K₀ Y hvx hvx' (ws, 2 * V.keyBound + 1)
  set x := TStep.merge (2 * V.keyBound + 1) K₀ k₂ Y false p₂ inv₂ ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: (k₂, p₂, inv₂) :: (c₂.crossT ++ (V.m2Tx' d).crossT ++
      X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hnd := hI.crossNd
  rw [hcross] at hnd
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hne, hK₀rest⟩, hk₂rest, -⟩ := hnd
  have hp' : x.Pre σ := ⟨rfl, rfl, hne, by rw [hcross]; exact List.mem_cons_self,
    by rw [hcross]; exact List.mem_cons_of_mem _ List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (mergeNodes ws Y false p₂ inv₂).2.2 ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := mergeItems_of_step hF hI hp' hpre hseg
  have hV₀ : FaceCover Cat K (rs.withState σ rs.faces) := faceCover_sameItems (sameItems_withState rs σ rfl rfl) hP
  have hV₁ := faceCover_merge M hV₀
  refine faceCover_sameItems (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_) hV₁
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show (_ :: σ.cross.filter _) = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    simp only [List.filter_cons]
    have key : ∀ c ∈ c₂.crossT ++ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ ∧ c.1 ≠ k₂ :=
      fun c hc => ⟨fun e => hK₀rest (e ▸ List.mem_map_of_mem hc), fun e => hk₂rest (e ▸ List.mem_map_of_mem hc)⟩
    simp [hne]
    rw [List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2]),
      List.filter_eq_self.mpr (fun c hc => by have := key c (by simp [hc]); simp [this.1, this.2])]
  · show σ.reads = _
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, hX₁, List.flatMap_cons, List.flatMap_cons, pr₀, pr₁]

/-- **The absorption of `K₀` into the readout leaf at the root of the re-rooted tree of `x` keeps the cover of the
faces.** -/
theorem m2_absorb_faceCover (hF : Cat.FlatCat) (hs : m2Subdiv V d = some rs) (h₁ : m2Core V d = some r₁)
    (hps : intervalPieces (V.m2Fz d) ≠ []) {kr k z dd : ℕ}
    (htx : V.m2Tx d = .readout kr k z dd) (hvx' : (V.m2Tx' d).VertexNormal)
    (hI : Record.StepInv Cat K rs (Record.m2NormState V rs d) rs.faces)
    (hseg : ∀ f ∈ rs.faces, ∀ its ∈ f.2.1, AbsorbSegs (2 * V.keyBound) kr (V.m2Wy d).2 z its)
    (hP : FaceCover Cat K rs) : FaceCover Cat K r₁ := by
  obtain ⟨hfs, hf₁, hp, he, hfm, -, hst, -, a, rest, hrs, hr₁⟩ := m2Subdiv_fields hs h₁
  set K₀ := 2 * V.keyBound with hK₀
  set Y := (V.m2Wy d).2 with hY
  set ws := (V.m2Wy d).1 with hws
  have hvx : (RTree.readout kr k z dd).VertexNormal := Or.inl trivial
  have hmg : m2Merge (intervalPieces (V.m2Fz d)) K₀ Y (V.m2Tx d) (V.m2Tx' d) =
      m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d) := by
    unfold m2Merge; rw [if_neg hps, htx]
  have hnf : V.m2Nf d = (m2Raw K₀ Y (.readout kr k z dd) (V.m2Tx' d)).norm (ws, 2 * V.keyBound + 1) := by
    unfold Record.m2Nf; rw [hmg]
  obtain ⟨pc₁, pr₁, pw, pc₀, pr₀⟩ := m2Raw_absorb_parts K₀ Y (k := k) (kr := kr) (z := z) (dd := dd) hvx'
    (ws, 2 * V.keyBound + 1)
  set x := TStep.absorb (2 * V.keyBound + 1) K₀ kr Y false z dd ws with hx
  have hsteps : V.m2St d = [x.step] := by
    unfold Record.m2St m2Steps
    rw [if_neg hps, hnf, (m2Raw_norm_items K₀ Y hvx hvx' _).2]
    rfl
  rw [hmg] at hrs
  rw [hnf] at hr₁
  obtain ⟨X, hX, hX₁⟩ := trees_of_head hrs hr₁ hst
  set σ := Record.m2NormState V rs d with hσ
  have hcross : σ.cross = (K₀, Y, false) :: ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT) := by
    show rs.trees.flatMap RTree.crossT = _
    rw [hX, List.flatMap_cons, pc₀]; simp
  have hreads : σ.reads = (kr, z, dd) :: ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND) := by
    show rs.trees.flatMap RTree.readoutsKND = _
    rw [hX, List.flatMap_cons, pr₀]; simp
  have hK₀c : K₀ ∉ ((V.m2Tx' d).crossT ++ X.flatMap RTree.crossT).map Prod.fst := by
    have h := hI.crossNd
    rw [hcross, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hkr : kr ∉ ((V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND).map Prod.fst := by
    have h := hI.readNd
    rw [hreads, List.map_cons, List.nodup_cons] at h
    exact h.1
  have hp' : x.Pre σ := ⟨rfl, rfl, by rw [hcross]; exact List.mem_cons_self,
    by rw [hreads]; exact List.mem_cons_self, ⟨[], rfl, by simp⟩⟩
  have hpre : ∃ more, rs.program = (ws ++ absorbNodes ws Y z false) ++ more :=
    ⟨[], by rw [m2Subdiv_program hs, hnf, pw, List.append_nil]⟩
  have M := absorbItems_of_step hF hI hp' hpre hseg
  have hV₀ : FaceCover Cat K (rs.withState σ rs.faces) := faceCover_sameItems (sameItems_withState rs σ rfl rfl) hP
  have hV₁ := faceCover_absorb M hV₀
  refine faceCover_sameItems (sameItems_of_state rs r₁ _ _ hp he ?_ hfm ?_ ?_) hV₁
  · rw [hf₁, hfs]
    unfold stepFaces
    rw [List.map_map]
    refine List.map_congr_left fun f _ => ?_
    unfold Record.m2Face Record.m2SubFace
    simp only [Function.comp, List.map_map]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, m2FaceE_eq_of_pieces hps, hsteps, fuseSteps, List.foldl_cons, List.foldl_nil]
    rfl
  · show σ.cross.filter _ = _
    rw [hX₁, List.flatMap_cons, pc₁, hcross]
    have key : ∀ c ∈ (V.m2Tx' d).crossT ++ X.flatMap RTree.crossT, c.1 ≠ K₀ :=
      fun c hc e => hK₀c (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.mpr (fun c hc => by simp [key c hc])
  · show (_ :: σ.reads.filter _) = _
    rw [hX₁, List.flatMap_cons, pr₁, hreads]
    have key : ∀ c ∈ (V.m2Tx' d).readoutsKND ++ X.flatMap RTree.readoutsKND, c.1 ≠ kr :=
      fun c hc e => hkr (e ▸ List.mem_map_of_mem hc)
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    rw [List.filter_eq_self.mpr (fun c hc => by simp [key c hc])]

end Norm

section Stages

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (Kt : OpenKit) (K : RecordKit) (letters : List ℕ)
  (decs : Bool → List ℕ) (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} (ops : KitFormOps K Kt letters bank Gen)

/-- **The steps of the normal form keep the cover of the faces**: when the tree of `x` is not a leg that ends nowhere,
the contraction with its cups covers its faces when the subdivision does. -/
theorem m2NormCover {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (facts : M2Facts Kt K letters decs PM r nm d st) (hF : Cat.FlatCat) (hCat : Cat.FlatRename)
    (hNew : Cat.FlatNew) (hK : K.DetachedLocal) (rs r₁ : Record) (hs : m2Subdiv (r.m2RotView ops d) d = some rs)
    (h₁ : m2Core (r.m2RotView ops d) d = some r₁) (hC₁ : RunInvCore K r₁) (hP : PlusInv Cat K rs)
    (hc : FaceCover Cat K rs) (hdead : (m2RotStage ops r d).m2Dead d = false) : FaceCover Cat K r₁ := by
  have facts' := facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨-, -, -, -, -, -, -, hkb, hwy, hdd, hct, hca⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htxv, htx'v, -⟩ := m2RotView_parts ops facts
  obtain ⟨hold, hmoved, -, hk₂⟩ := m2RotView_fresh ops facts
  have hna := m2RotView_na ops facts
  set V := r.m2RotView ops d with hV
  have hvx : (V.m2Tx d).VertexNormal := by rw [htxv]; exact R.m2Tx_vnormal hu hI.toCore
  have hvx' : (V.m2Tx' d).VertexNormal := by rw [htx'v]; exact R.m2Tx'_vnormal hu hI.toCore
  rw [← hdd] at hdead
  by_cases hps : intervalPieces (V.m2Fz d) = []
  · exact faceCover_sameItems (m2_nil_sameItems hs h₁ hps hvx hvx' hold hmoved hna) hc
  · have hps' : intervalPieces (r.m2Fz d) ≠ [] := by rw [← hfz]; exact hps
    match htx : r.m2Tx d with
    | .equality .nil =>
      have htx₁ : V.m2Tx d = .equality .nil := htxv.trans htx
      exfalso
      revert hdead
      unfold Record.m2Dead
      rw [htx₁]
      simp only [RTree.isEmptyEquality, Bool.true_and, decide_eq_false_iff_not, not_not]
      exact pieceNodes_ne_nil _ hps
    | .crossing k₂ p₂ inv₂ c₂ =>
      have htx₁ : V.m2Tx d = .crossing k₂ p₂ inv₂ c₂ := htxv.trans htx
      exact m2_merge_faceCover Cat K hF hs h₁ hps htx₁ hvx hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_mergeSegs ops facts hs hps htx) hc
    | .readout kr k z dd =>
      have htx₁ : V.m2Tx d = .readout kr k z dd := htxv.trans htx
      exact m2_absorb_faceCover Cat K hF hs h₁ hps htx₁ hvx'
        (m2Norm_stepInv ops facts hF hCat hNew hK hs h₁ hP hC₁) (m2_absorbSegs ops facts hs hps htx) hc
    | .equality (.cons t rest) =>
      have htx₁ : V.m2Tx d = .equality (.cons t rest) := htxv.trans htx
      exact faceCover_sameItems (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl)) hc
    | .corner c =>
      have htx₁ : V.m2Tx d = .corner c := htxv.trans htx
      exact faceCover_sameItems (m2_keep_sameItems hs h₁ hps hvx hvx' (by rw [htx₁]; rfl)) hc

/-- **When the tree of `x` is a leg that ends nowhere, the subdivision is the record before the removal of `K₀`**,
its two sides adjacent in the face of the content after the cups. -/
theorem m2_dead_stub {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ)
    (facts : M2Facts Kt K letters decs PM r nm d st) (rs r₁ : Record) (hs : m2Subdiv (r.m2RotView ops d) d = some rs)
    (h₁ : m2Core (r.m2RotView ops d) d = some r₁) (hdead : (m2RotStage ops r d).m2Dead d = true) :
    Record.StubAt rs r₁ (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2 ∧
      Record.StubSides rs (2 * (m2RotStage ops r d).keyBound) ((m2RotStage ops r d).m2Wy d).2
        ((m2RotStage ops r d).m2CupTop d) ((m2RotStage ops r d).m2CloseAt d) := by
  have facts' := facts
  obtain ⟨-, hu, -, hI, -, -, ⟨R⟩⟩ := facts'
  obtain ⟨-, -, -, -, -, -, -, hkb, hwy, hdd, hct, hca⟩ := m2RotView_data ops facts
  obtain ⟨-, -, hfz, htxv, htx'v, -⟩ := m2RotView_parts ops facts
  obtain ⟨hold, hmoved, -, hk₂⟩ := m2RotView_fresh ops facts
  set V := r.m2RotView ops d with hV
  have hvx' : (V.m2Tx' d).VertexNormal := by rw [htx'v]; exact R.m2Tx'_vnormal hu hI.toCore
  rw [← hkb, ← hwy, ← hct, ← hca]
  rw [← hdd] at hdead
  have hd := hdead
  unfold Record.m2Dead at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have htx₁ : V.m2Tx d = .equality .nil := by
    have h := hd.1
    revert h
    cases V.m2Tx d with
    | equality cs => cases cs <;> simp [RTree.isEmptyEquality]
    | _ => simp [RTree.isEmptyEquality]
  have hps : intervalPieces (V.m2Fz d) ≠ [] := by
    intro e; apply hd.2; simp [Record.m2Pn, e, pieceNodes]
  exact ⟨m2_dead_stubAt hs h₁ hps htx₁ hvx' hk₂ hold hmoved, m2Subdiv_stubSides Kt K letters decs PM ops facts hdead hs⟩

/-- **The subdivision keeps the cover of the faces**: at a record of the run where the contraction applies, the
subdivision of the view covers its faces when the view does. -/
def M2SubdivCover : Prop :=
  ∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] (st : OState Dt) (r : Record) (nm : Naming) (d : ℕ),
    M2Facts Kt K letters decs PM r nm d st → Cat.FlatCat → Cat.FlatRename → Cat.FlatNew → K.DetachedLocal →
    (∀ ws, Cat.WordsListed ws) → (∀ ws, Cat.OldWords ws) →
    ∀ r₁, m2Core (r.m2RotView ops d) d = some r₁ → RunInvCore K r₁ →
    RunInvCore K (m2RotStage ops r d) → (r.m2RotView ops d).ContentItems K →
    (∀ f ∈ (r.m2RotView ops d).faces, (nodeValue K (r.m2RotView ops d) f.2.2).tgt =
      (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord) →
    PlusInv Cat K (r.m2RotView ops d) → FaceCover Cat K (r.m2RotView ops d) →
    ∀ rs, m2Subdiv (r.m2RotView ops d) d = some rs → PlusInv Cat K rs → FaceCover Cat K rs

end Stages

section Move

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (D : FramedProductData P Rp)
  {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The contraction keeps the cover of the faces** (Lemma 14.8 with Lemma 14.23): from the agreement of the
contraction on the rotated record and on its view, the invariant and the cover of the faces kept by the rotation and
the subdivision, the steps of the normal form, and the closing. -/
theorem m2Op_moveSpecCover_of
    (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (hrot : ops.rotInv = true) (laws : KitLaws Kt letters decs) (hdim : K.A.dim = Kt.dim)
    (PL : PassLaws Kt letters) (MC : MapClosure K.A.dim letters (fun A => K.gen A.src A.tgt A.f))
    (hbank : ∀ s b, K.bank s (K.wire b) → (K.wire b).1 ∈ letters)
    (hrc : Cat.RotCovered K ops)
    (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    (hWL : ∀ ws, Cat.WordsListed ws) (hOW : ∀ ws, Cat.OldWords ws)
    (hView : M2ViewAgree Kt K letters decs PM ops) (hRot : M2RotPlus Cat Kt K letters decs PM ops)
    (hRotC : M2RotCover Cat Kt K letters decs PM ops)
    (hSub : M2SubdivPlus Cat Kt K letters decs PM ops) (hSubC : M2SubdivCover Cat Kt K letters decs PM ops) :
    MoveSpecCover Cat K D Kt letters decs PM .contraction (m2Op ops) := by
  intro x r d hH hA hP hcv hT hrs r' hop _
  obtain ⟨hrun, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, hcl, hon, hfs, -⟩ := hH
  have R := m2_record_run (letters := letters) (decs := decs) (PM := PM) hden hu hA
  have facts : M2Facts Kt K letters decs PM r nm d st := ⟨hden, hu, hcl, hrun, hfs, hon, R⟩
  have hP₁ := hRot hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP hT hrs
  have hcv₁ := hRotC hrot laws hdim PL MC hbank hrc st r nm d facts hF hCat hNew hK hWL hOW hcv hP
  have hC₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).1
  have hFS₀ := (m2RotStage_runInvCore ops hrot hrun hfs hK hdim PL MC hbank
    (m2RotStage_progOn (d := d) ops hrun hon)).2
  have hCF : ∀ f ∈ (r.m2RotView ops d).faces, ∃ fm ∈ (r.m2RotView ops d).forms, fm.node = f.2.2 := by
    unfold Record.m2RotView
    split_ifs with hw
    · intro f hf
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hf
      have hn' : n < (m2RotStage ops r d).faces.length := by simpa [Record.rotDarts] using hn
      have e : ((((m2RotStage ops r d).rotDarts (r.m2WhiteIdx d)
          ((r.m2White d).1.idxOf (r.graph.R (r.graph.L (r.m2z d))))).faces)[n]).2.2 =
          ((m2RotStage ops r d).faces[n]).2.2 := by
        simp only [Record.rotDarts, List.getElem_modify]
        split <;> rfl
      rw [e]
      exact hFS₀.2 _ (List.getElem_mem hn')
    · exact hfs.2
  obtain ⟨r₁, hcore⟩ := m2Core_isSome (r.m2RotView ops d) d
  obtain ⟨rs, hs⟩ := m2Subdiv_isSome (r.m2RotView ops d) d
  obtain ⟨R₀⟩ := R
  obtain ⟨hC₂, -, hcut, hrc', -⟩ := m2_stage_facts_of_faces ops hrot laws hK hdim PL MC hbank
      (fun hu hD hI hK R => R.m2FaceItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupItems hu hD hI hK)
      (fun hu hD hI hK R => R.m2CupCut hu hD hI hK)
      (fun hu hD hI hK R => R.m2DeadItems hu hD hI hK)
      hden hu hcl hrun hfs hon R₀ (by rw [hView st r nm d facts]; exact hcore)
  have hVc : (r.m2RotView ops d).ContentItems K ∧ ∀ f ∈ (r.m2RotView ops d).faces,
      (nodeValue K (r.m2RotView ops d) f.2.2).tgt = (Record.faceReading f).flatMap (r.m2RotView ops d).itemWord := by
    unfold Record.m2RotView
    split_ifs with hw
    · exact m2RotStage_rotDarts_content ops hrot hrun hfs hK hdim PL MC hbank
        (m2RotStage_progOn (d := d) ops hrun hon) hw
    · exact ⟨hrun.contentItems, hrun.contentWord⟩
  have hPs := hSub st r nm d facts hF hCat hNew hK hWL hOW hcv₁ r₁ hcore hC₂ hC₀ hVc.1 hCF hVc.2 hP₁ rs hs
  have hcs := hSubC st r nm d facts hF hCat hNew hK hWL hOW r₁ hcore hC₂ hC₀ hVc.1 hVc.2 hP₁ hcv₁ rs hs hPs
  have hop' : m2CloseStage ((m2RotStage ops r d).m2Dead d) ((m2RotStage ops r d).m2CupTop d)
      ((m2RotStage ops r d).m2CloseAt d) ((m2RotStage ops r d).m2Wy d).2 r₁ = r' := by
    unfold m2Op at hop
    dsimp only at hop
    rw [hView st r nm d facts, hcore] at hop
    simpa using hop
  rw [← hop']
  cases hdead : (m2RotStage ops r d).m2Dead d
  · simp only [m2CloseStage, Bool.false_eq_true, ↓reduceIte]
    exact m2NormCover Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK rs r₁ hs hcore hC₂ hPs hcs hdead
  · obtain ⟨hst, hsd⟩ := m2_dead_stub Kt K letters decs PM ops st r nm d facts rs r₁ hs hcore hdead
    rw [hdead] at hrc'
    exact (m2CloseStage_plus Cat Kt K letters decs PM ops st r nm d facts hF hCat hNew hK hdead r₁ rs hcore hst hsd
      hPs hC₂ (hcut hdead) hrc' hWL hOW).2 hcs

end Move

end SymPlGH.Paper.Section14Record
