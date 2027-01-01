module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesReadingLetters
public import SymPlGH.Paper.Section14RecordMoveShadedFacesPreValue
public import SymPlGH.Paper.Section14RecordMoveShadedFacesPost
public import SymPlGH.Paper.Section14RecordMoveShadedFacesSides
public import SymPlGH.Paper.Section14RecordMoveShadedFacesClean0
public import SymPlGH.Paper.Section14RecordMoveShadedFacesState
public import SymPlGH.Paper.Section14RecordMoveShadedFacesCleanForm
public import SymPlGH.Paper.Section14RecordMoveShadedCounts
public import SymPlGH.Paper.Section14RecordMoveShadedOuterFinal

/-!
# The value of the merged face after the shaded bigon (proof of Lemma 14.23)

Both faces across the black bigon inner, the merged white face of the state after the shaded bigon is the first white
face; its legs are the legs left by the closings of the removed crossings on the merged reading before the normal
forms, and at every labelling valid on them its map is the content of the closings of the record after the move
(`sb_inner_merged_value`): the cleaning sums over the ghost strips, which are the sides of the removed crossings with
their cups (`SBCase.ghost_stubs`), the merged map before it is the merged content before the closings
(`SBCase.inner_value`, `sb_pre_value`), and the closings sum over the same sides against the same cups
(`stubCloses_value`, `close_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-- **The legs left by the closings** are the legs of the reading without the names of the closed sides. -/
theorem stubCloses_legs (ws : WordProgram) (nm : Naming) (ltr : ℕ → Letter) :
    ∀ (l : List (ℕ × ℕ × Bool)) (its : List RItem) (a n : ℕ), CloseOK ws nm ltr l its →
      (readingLegs ws nm its).Nodup →
      readingLegs ws nm (stubCloses ws l its a n).2.1 =
        (readingLegs ws nm its).filter fun m => decide (m ∉ closeNames ws nm l)
  | [], its, _, _, _, _ => by simp [stubCloses, closeNames]
  | x :: rest, its, a, n, ⟨P, S, hL, _, hL', _, hrest⟩, hnd => by
    have hnd₀ : (P ++ stubNear ws nm x ++ stubFar ws nm x ++ S).Nodup := hL ▸ hnd
    have hnd₁ : (readingLegs ws nm (its.filter fun it => decide (it.key ≠ x.1))).Nodup := by
      rw [hL']
      have := hnd₀
      simp only [List.nodup_append, List.append_assoc, List.mem_append] at this ⊢
      exact ⟨this.1, this.2.1.2.1.2.1, fun a ha b hb => this.2.2 a ha b (.inr (.inr hb))⟩
    have ih := stubCloses_legs ws nm ltr rest _ n (n + 1) hrest hnd₁
    have hfin : (stubCloses ws (x :: rest) its a n).2.1 =
        (stubCloses ws rest (its.filter fun it => decide (it.key ≠ x.1)) n (n + 1)).2.1 := rfl
    rw [hfin, ih, hL', hL]
    have h' := List.nodup_append.mp (show (P ++ (stubNear ws nm x ++ stubFar ws nm x) ++ S).Nodup by
      simpa [List.append_assoc] using hnd₀)
    have h'' := List.nodup_append.mp h'.1
    have hP : ∀ m ∈ P, m ∉ stubNear ws nm x ++ stubFar ws nm x := fun m hm hm' => h''.2.2 m hm m hm' rfl
    have hS : ∀ m ∈ S, m ∉ stubNear ws nm x ++ stubFar ws nm x := fun m hm hm' =>
      h'.2.2 m (List.mem_append_right _ hm') m hm rfl
    have hN : (stubNear ws nm x).filter (fun m => decide (m ∉ closeNames ws nm rest ++
        (stubNear ws nm x ++ stubFar ws nm x))) = [] := List.filter_eq_nil_iff.mpr fun m hm => by simp [hm]
    have hF : (stubFar ws nm x).filter (fun m => decide (m ∉ closeNames ws nm rest ++
        (stubNear ws nm x ++ stubFar ws nm x))) = [] := List.filter_eq_nil_iff.mpr fun m hm => by simp [hm]
    have hP' : P.filter (fun m => decide (m ∉ closeNames ws nm rest ++ (stubNear ws nm x ++ stubFar ws nm x))) =
        P.filter (fun m => decide (m ∉ closeNames ws nm rest)) := List.filter_congr fun m hm => by
      have := hP m hm
      simp only [List.mem_append, not_or] at this ⊢
      simp [this]
    have hS' : S.filter (fun m => decide (m ∉ closeNames ws nm rest ++ (stubNear ws nm x ++ stubFar ws nm x))) =
        S.filter (fun m => decide (m ∉ closeNames ws nm rest)) := List.filter_congr fun m hm => by
      have := hS m hm
      simp only [List.mem_append, not_or] at this ⊢
      simp [this]
    show (P ++ S).filter _ = (P ++ stubNear ws nm x ++ stubFar ws nm x ++ S).filter
      (fun m => decide (m ∉ closeNames ws nm rest ++ (stubNear ws nm x ++ stubFar ws nm x)))
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, hN, hF, hP', hS']
    simp

theorem valid_map_sb {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ℓ : ℕ → ℕ} :
    ∀ {ns : List ℕ}, (∀ n ∈ ns, ℓ n < dim (ltr n).1) → Valid dim (ns.map ltr) (ns.map ℓ)
  | [], _ => List.Forall₂.nil
  | n :: _, h => List.Forall₂.cons (h n List.mem_cons_self) (valid_map_sb fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- **The case of the shaded bigon with both opposite faces inner.** -/
abbrev sbInnerCase {D : Type} [Fintype D] [DecidableEq D] (S₀ : OState D) (pl : BBPlan D)
    (move₁ : BigonAt S₀.S S₀.OuterP pl.e₁) : SBCase D :=
  ⟨S₀, pl, move₁, ⟨pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂, S₀.bbMap pl⟩ :: pl.restW, S₀.pieces, S₀.outerMap⟩

section Value

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c : D}

/-- **The legs of the opposite faces of the black bigon are legs of the merged reading**: of the first face those of
`zI a₁`, of the second those of `zJ b₂ a₂`. -/
theorem sb_old_faces_legs (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} {pl : BBPlan D} (dat : BBData ((st.liftAt c).bbNorm e₀) pl)
    (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d) :
    (∀ n ∈ readingLegs r.program nm (Record.faceReading (r.sbF₁ d)),
      n ∈ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl) ∧
    (∀ n ∈ readingLegs r.program nm (Record.faceReading (r.sbF₂ d)),
      n ∈ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++
        itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl)) ++
        ((st.liftAt c).bbNorm e₀).bbA₂ pl) := by
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  obtain ⟨⟨w₁, hw₁, j₁, hW₁, -⟩, ⟨w₂, hw₂, j₂, hW₂, -⟩⟩ := bbW_link hu hp spot e₀ dat
  obtain ⟨hr₁, hr₂, -⟩ := dat.readings inv₁ move₁ fresh
  have hx₁ : S₀.bbRe₁ pl = st.S.right e₀ := by show S₀.S.right pl.e₁ = _; rw [he]; rfl
  have hx₂ : S₀.bbRe₂ pl = st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀) := by
    show S₀.S.right (SymPlGH.Decision.Even.Open.facePerm S₀.S pl.e₁) = _; rw [he]; rfl
  have hRx : ∀ z, (e (st.S.right z)).val = r.graph.R (e z).val := fun z => hd.2.1.2.1 z
  have hFx : ∀ z, (e (SymPlGH.Decision.Even.Open.facePerm st.S z)).val = r.graph.F (e z).val := sb_enum_face hd.2.1.1 hd.2.1.2.1
  have hQ : (e (S₀.bbRe₁ pl)).val = r.graph.sbQ d := by rw [hx₁, hRx, he₀]; rfl
  have hP : (e (S₀.bbRe₂ pl)).val = r.graph.sbP d := by rw [hx₂, hRx, hFx, he₀]; rfl
  have hlift : ∀ {w : WRec D}, w ∈ st.whites → ∀ {L : List D}, (∃ j, L = w.ds.rotate j) →
      S₀.deco.reading L = st.deco.reading L := by
    intro w hw L hL
    show (st.liftAt c).deco.reading L = _
    rw [OState.liftAt_deco]
    obtain ⟨j, rfl⟩ := hL
    exact st.deco.reading_withSeg_of_not c _ fun w' hw' => spot.inner_not hu hp hw w' (List.mem_rotate.mp hw')
  have hxw₁ : S₀.bbRe₁ pl ∈ w₁.ds :=
    List.mem_rotate.mp (hW₁ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hxw₂ : S₀.bbRe₂ pl ∈ w₂.ds :=
    List.mem_rotate.mp (hW₂ ▸ List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨-, hlegs₁, -⟩ := white_endAt hd hI hw₁ ⟨j₁, hW₁⟩ (x := S₀.bbRe₁ pl)
    (by simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl))
  obtain ⟨-, hlegs₂, -⟩ := white_endAt hd hI hw₂ ⟨j₂, hW₂⟩ (x := S₀.bbRe₂ pl)
    (by simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl))
  rw [hQ] at hlegs₁
  rw [hP] at hlegs₂
  have hi₁ : r.graph.sbQ d ∈ (r.sbF₁ d).1 := by
    have := dart_mem_face hd hI hw₁ hxw₁; rw [hQ] at this; exact this
  have hi₂ : r.graph.sbP d ∈ (r.sbF₂ d).1 := by
    have := dart_mem_face hd hI hw₂ hxw₂; rw [hP] at this; exact this
  obtain ⟨hf₁, -⟩ := white_endAt hd hI hw₁ ⟨j₁, hW₁⟩ (x := S₀.bbRe₁ pl)
    (by simpa using List.getLast?_concat (l := pl.w₁ :: pl.L₁) (a := S₀.bbRe₁ pl))
  obtain ⟨hf₂, -⟩ := white_endAt hd hI hw₂ ⟨j₂, hW₂⟩ (x := S₀.bbRe₂ pl)
    (by simpa using List.getLast?_concat (l := pl.w₂ :: pl.L₂) (a := S₀.bbRe₂ pl))
  rw [hQ] at hf₁
  rw [hP] at hf₂
  obtain ⟨e₁, e₂, -⟩ := endAt_legs r.program nm (r.sbF₁ d) (r.graph.sbQ d) 0 (hI.facesNodup.2.2 _ hf₁) hi₁
  obtain ⟨e₃, e₄, -⟩ := endAt_legs r.program nm (r.sbF₂ d) (r.graph.sbP d) 0 (hI.facesNodup.2.2 _ hf₂) hi₂
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 : n ∈ readingLegs r.program nm (Record.faceReading ((r.sbG₁ d).1, (r.sbG₁ d).2.1, 0)) := by
      show n ∈ readingLegs r.program nm (Record.faceReading ((endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).1,
        (endAt r.program (r.sbF₁ d) (r.graph.sbQ d)).2.1, 0))
      rw [e₂]; rw [e₁] at hn
      simp only [List.mem_append] at hn ⊢; tauto
    have h2 := hlegs₁
    rw [← hlift hw₁ ⟨j₁, hW₁⟩, hr₁] at h2
    rw [← h2]; exact h1
  · have h1 : n ∈ readingLegs r.program nm (Record.faceReading ((r.sbG₂ d).1, (r.sbG₂ d).2.1, 0)) := by
      show n ∈ readingLegs r.program nm (Record.faceReading ((endAt r.program (r.sbF₂ d) (r.graph.sbP d)).1,
        (endAt r.program (r.sbF₂ d) (r.graph.sbP d)).2.1, 0))
      rw [e₄]; rw [e₃] at hn
      simp only [List.mem_append] at hn ⊢; tauto
    have h2 := hlegs₂
    rw [← hlift hw₂ ⟨j₂, hW₂⟩, hr₂] at h2
    rw [← h2]; exact h1

/-- **The value of the merged face after the shaded bigon, from a face form of the cleaning** (proof of Lemma 14.23):
when the merged face `L` of the stripped state reads the legs of the merged reading before the normal forms, and its
value `G` there is the merged content before the closings at every labelling valid on that reading, the legs after
the cleaning are those left by the closings, and the value `V'` after the cleaning is the content of the closings at
every labelling valid on them. -/
theorem sb_merged_value_core (hI : RunInv K r) {d : ℕ} (k : SBCase D) (hU : UInv Kt letters decs PM (k.next Kt).strip)
    {ds₀ : List k.Dart} (hP : (k.next Kt).strip.pieces = [.face ds₀])
    (hfr : ∀ e ∈ (k.next Kt).strip.blacks.flatten, ∀ f ∈ (k.next Kt).strip.fringes e,
      f.2.hasGhost = false ∧ notGhostF f = true)
    (hrest : ∀ v ∈ k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag), v.tree.stripMarks.LeglessGhosts)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (X₀ Y₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdisX : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hdisY : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (hTx : k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hTy : k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d))
    (hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d))
    (hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves)
    (hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b)
    {L : List k.Dart} (hL₀ : L ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces)
    (hL₁ : L ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces)
    {G V' : (ℕ → ℕ) → ℂ} (hFF : FaceFormV Kt (k.next Kt).strip (k.final Kt) L G V') (ltr : ℕ → Letter)
    (hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (ltr m).1)
    (hok : CloseOK (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) ltr
      (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d))
    (hnd₀ : (readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbReading₀ d)).Nodup)
    (hdims : (nodeValue K (r.sb d) (r.exprs.length + 7)).tgt.map (fun a => K.A.dim a.1) =
      legDims K.A.dim ltr (readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.sbReading₀ d)))
    (hmem : ∀ n, n ∈ readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
      (r.sbReading₀ d) ↔ n ∈ itemLegs ((k.next Kt).strip.deco.reading L))
    (hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
        (r.sbReading₀ d), ℓ' n < K.A.dim (ltr n).1) →
      contentMap K (r.sb d) (r.exprs.length + 7) ((readingLegs (r.sb d).program
        (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbReading₀ d)).map ℓ') = G ℓ') :
    itemLegs ((k.final Kt).deco.reading L) = (itemLegs ((k.next Kt).strip.deco.reading L)).filter (fun n =>
        decide (n ∉ closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (NormStep.stubs (r.sbParts d).steps))) ∧
      readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1 =
        (readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbReading₀ d)).filter
          (fun n => decide (n ∉ closeNames (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
            (NormStep.stubs (r.sbParts d).steps))) ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy)
          (r.sbCl d).2.1, ℓ n < K.A.dim (ltr n).1) →
        V' ℓ = (nodeValue K (r.sb d) (r.sbCl d).2.2).f ((readingLegs (r.sb d).program
          (sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (r.sbCl d).2.1).map ℓ) [] := by
  set sbN := sbNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy with hsbN
  obtain ⟨ps, hps, hpnd, hside, hrd, hval⟩ := hFF
  -- the closings
  have hcl : r.sbCl d = stubCloses (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
      (r.exprs.length + 7) (r.exprs.length + 8) := by
    rw [Record.sb_program]; rfl
  have hex : ∃ post, (r.sb d).exprs.drop (r.exprs.length + 8) =
      (stubCloses (r.sb d).program (NormStep.stubs (r.sbParts d).steps) (r.sbReading₀ d)
        (r.exprs.length + 7) (r.exprs.length + 8)).1 ++ post := by
    refine ⟨[], ?_⟩
    have hlen : (r.exprs ++ r.sbNodes d).length = r.exprs.length + 8 := by
      simp [Record.sbNodes, mergedNodes_length]
    rw [Record.sb_exprs, ← hlen, List.drop_left, List.append_nil, hlen, hcl]
  obtain ⟨hcvF, -, hcvM, -, -⟩ := stubCloses_value K (r.sb d) sbN ltr (NormStep.stubs (r.sbParts d).steps)
    (r.sbReading₀ d) (r.exprs.length + 7) (r.exprs.length + 8) (by omega) hex hnd₀ hdims hok
  rw [← hcl] at hcvF
  -- the ghost strips are the sides of the removed crossings
  obtain ⟨-, hperm⟩ := SBCase.ghost_stubs hI k hU hP hfr hrest H X₀ Y₀ hX hY hdisX hdisY hrootX hrootY hTx hTy
    hcP hcQ hmP hmQ hgX hgY hpx hpy hL₀ hL₁ hps hpnd hside hrd
  obtain ⟨hsides, hatoms⟩ := hperm fun n hn => (hmem n).mp (hcvM n hn)
  have hfin : itemLegs ((k.final Kt).deco.reading L) = (itemLegs ((k.next Kt).strip.deco.reading L)).filter
      (fun n => decide (n ∉ closeNames (r.sb d).program sbN (NormStep.stubs (r.sbParts d).steps))) := by
    rw [hrd, itemLegs_filter_ghostKeep]
    exact List.filter_congr fun n _ => by
      have := hsides.mem_iff (a := n)
      by_cases h : n ∈ pairSides ps
      · simp only [h, decide_true, Bool.not_true]; rw [eq_comm, decide_eq_false_iff_not, not_not]; exact this.mpr h
      · simp only [h, decide_false, Bool.not_false]; rw [eq_comm, decide_eq_true_eq]; exact fun h' => h (this.mp h')
  have hclL : readingLegs (r.sb d).program sbN (r.sbCl d).2.1 =
      (readingLegs (r.sb d).program sbN (r.sbReading₀ d)).filter
        (fun n => decide (n ∉ closeNames (r.sb d).program sbN (NormStep.stubs (r.sbParts d).steps))) := by
    rw [hcl]; exact stubCloses_legs _ _ _ _ _ _ _ hok hnd₀
  refine ⟨hfin, hclL, fun ℓ hℓ => ?_⟩
  rw [hval ℓ, hcvF ℓ, hrg]
  refine (close_transfer _ (r.sb d).program sbN _ hsides (hsides.nodup_iff.mpr hpnd) hatoms
    (fun p hp' => hasStrip_lengths hU (hps p hp')) _ _ ℓ fun ℓ' hvis => hF ℓ' fun n hn => ?_).symm
  by_cases hn' : n ∈ pairSides ps
  · exact hvis.1 n hn'
  · rw [hvis.2 n hn']
    refine hℓ n ?_
    rw [hclL, List.mem_filter]
    exact ⟨hn, by simpa [← hsides.mem_iff] using hn'⟩

/-- **The merged face after the shaded bigon** (both opposite faces inner): the first white face of the state after
the move lists the merged darts; its legs are the legs left by the closings of the removed crossings on the merged
reading before the normal forms; and at every labelling valid on them its map is the content of the closings of the
record after the move. -/
theorem sb_inner_merged_value (laws : KitLaws Kt letters decs) (hK : K.DetachedLocal)
    (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c) (hI : RunInv K r) (hs : StageInv K letters r) {d : ℕ}
    {e₀ : D} (move : BigonAt st.S st.OuterP e₀) (hb : st.C.faceColour e₀ = true)
    (hout₁ : ¬ st.OuterP (st.S.right e₀)) (hout₂ : ¬ st.OuterP (st.S.right (SymPlGH.Decision.Even.Open.facePerm st.S e₀))) {pl : BBPlan D}
    (dat : BBData ((st.liftAt c).bbNorm e₀) pl) (inv₁ : StateInv Kt letters decs PM ((st.liftAt c).bbNorm e₀))
    (move₁ : BigonAt ((st.liftAt c).bbNorm e₀).S ((st.liftAt c).bbNorm e₀).OuterP pl.e₁)
    (fresh : BBFresh Kt ((st.liftAt c).bbNorm e₀) pl) (he : pl.e₁ = e₀) (he₀ : (e e₀).val = r.graph.sbE₁ d)
    (hnd : (((st.liftAt c).bbNorm e₀).bbA₂ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbJ pl) ++ pl.zpy ++
      pl.zLy.reverse ++ ((st.liftAt c).bbNorm e₀).bbA₁ pl ++ intervalLegs (((st.liftAt c).bbNorm e₀).bbI pl) ++
      pl.zLx ++ pl.zpx.reverse ++ itemLegs (((st.liftAt c).bbNorm e₀).seg (((st.liftAt c).bbNorm e₀).bbH₂ pl))).Nodup)
    (hf₁ : r.sbF₁ d ∈ r.faces) (hf₂ : r.sbF₂ d ∈ r.faces) (hS : SBShape r d) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hblk : ∀ i (hi : i < (NormStep.stubs (r.sbParts d).steps).length),
      CloseBlock (NormStep.stubs (r.sbParts d).steps)[i]
        (((NormStep.stubs (r.sbParts d).steps).take i).map Prod.fst) (r.sbReading₀ d))
    (k : SBCase D) (hk : k = sbInnerCase ((st.liftAt c).bbNorm e₀) pl move₁)
    (H : SBGraftIn Kt r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy (k.S₀.bbJ k.pl) (k.S₀.bbI k.pl))
    (X₀ Y₀ : CTree)
    (hX : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm) X₀.clean)
    (hY : CTree.Merged ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm) Y₀.clean)
    (hdisX : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hdisY : ∀ x ∈ ((r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.toCTree r.program nm).legs,
      x ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I))
    (hrootX : (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) ∈
        (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.cornerNames)
    (hrootY : (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).1 ≠
        r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)) →
      r.graph.sbCname (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) ∈
        (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.cornerNames)
    (hTx : k.pl.Tx.stripMarks.clean = (sbAx r.graph X₀ (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d)))).clean)
    (hTy : k.pl.Ty.stripMarks.clean = (sbAx r.graph Y₀ (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d)))).clean)
    (hcP : k.S₀.cname (k.S₀.bbRe₂ k.pl) = r.graph.sbCname (r.graph.sbP d))
    (hcQ : k.S₀.cname (k.S₀.bbRe₁ k.pl) = r.graph.sbCname (r.graph.sbQ d))
    (hmP : r.graph.sbCname (r.graph.sbP d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbP d) ≠ markTwo)
    (hmQ : r.graph.sbCname (r.graph.sbQ d) ≠ markOne ∧ r.graph.sbCname (r.graph.sbQ d) ≠ markTwo)
    (hgX : markOne ∉ (k.S₀.bbXg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbXg k.pl Kt).leaves)
    (hgY : markOne ∉ (k.S₀.bbYg k.pl Kt).leaves ∧ markTwo ∉ (k.S₀.bbYg k.pl Kt).leaves)
    {a b : VRec k.Dart} (hpx : (k.S₀.bbX' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some a)
    (hpy : (k.S₀.bbY' k.pl Kt).pullTo (k.move₁.cut k.S₀.C).flag = some b) :
    ∃ w' rest', (k.final Kt).whites = w' :: rest' ∧
      w'.ds = pullList (k.move₁.cut k.S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) ∧
      itemLegs ((k.final Kt).deco.reading w'.ds) =
        readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1 ∧
      ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1,
          ℓ n < K.A.dim (st.ltr n).1) →
        w'.R ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1).map ℓ) =
          (nodeValue K (r.sb d) (r.sbCl d).2.2).f
            ((readingLegs (r.sb d).program (sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy) (r.sbCl d).2.1).map ℓ) [] := by
  subst hk
  set S₀ := (st.liftAt c).bbNorm e₀ with hS₀
  set k := sbInnerCase S₀ pl move₁ with hkdef
  set sbN := sbNaming r d nm pl.zpx pl.zpy pl.zLx pl.zLy with hsbN
  set Lm := pullList (move₁.cut S₀.C).flag (pl.w₁ :: pl.L₁ ++ pl.w₂ :: pl.L₂) with hLm
  -- the state after the black bigon, the marks stripped
  have hU : UInv Kt letters decs PM (k.next Kt).strip :=
    (bb_inner_unmarked hu hp spot laws move hb hout₁ hout₂ dat fresh move₁).1
  have hP : (k.next Kt).strip.pieces = [.face (pullList (move₁.cut S₀.C).flag ds)] := by
    show st.pieces.map (Piece.pullTo _) = _
    rw [hp]
    rfl
  have hwh : (k.next Kt).strip.whites = ⟨Lm, S₀.bbMap pl⟩ ::
      pl.restW.map fun w => ⟨pullList (move₁.cut S₀.C).flag w.ds, w.R⟩ := SBCase.inner_whites S₀ pl move₁
  have hW := white_clean₃_form laws hU hP
  rw [hwh] at hW
  obtain ⟨w', rest', ⟨hds, ps, hps, hpnd, hside, hrd, hval⟩, -, hfin⟩ := List.forall₂_cons_left_iff.mp hW
  have hfinal : k.final Kt = (k.next Kt).strip.clean₃ Kt := rfl
  -- the legs of the merged reading
  have hpre : readingLegs (r.sb d).program sbN (r.sbReading₀ d) = itemLegs ((k.next Kt).strip.deco.reading Lm) :=
    (sbReading₀_legs hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hf₁ hf₂ hnd).trans
      (SBCase.inner_reading inv₁ dat move₁ fresh).symm
  have hnd₀ : (readingLegs (r.sb d).program sbN (r.sbReading₀ d)).Nodup := by
    rw [sbReading₀_legs hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hf₁ hf₂ hnd]; exact hnd
  have hL := sbReading₀_letters hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hnd hf₁ hf₂
  have hok := sb_closeOK_of_letters hI hS sbN st.ltr hL hblk
  have hdims := sb_pre_legDims hK hI hFS hR₁ hR₂ sbN st.ltr hL
  have hcore : BBCore k.S₀ k.pl := dat.toBBCore
  have hfr := SBCase.fringes_ghostFree_clean (Kt := Kt) hc k rfl hcore
  have hrest := SBCase.rest_legless hu hc spot.white k rfl hcore
  have hL₀ : Lm ∈ (k.next Kt).strip.whites.map (·.ds) ++ facePieces (k.next Kt).strip.pieces := by
    rw [hwh]; simp
  have hL₁ : Lm ∈ (k.final Kt).whites.map (·.ds) ++ facePieces (k.final Kt).pieces := by
    rw [hfinal, hfin]; simp [hds]
  have hrg : (k.next Kt).strip.frame.ldim Kt = fun m => K.A.dim (st.ltr m).1 := by
    funext m
    show Kt.dim _ = _
    rw [hd.denotes.dim]
    rfl
  have hFV : FaceFormV Kt (k.next Kt).strip (k.final Kt) Lm
      (fun ℓ' => S₀.bbMap pl ((itemLegs ((k.next Kt).strip.deco.reading Lm)).map ℓ'))
      (fun ℓ => w'.R ((itemLegs ((k.final Kt).deco.reading Lm)).map ℓ)) :=
    ⟨ps, hps, hpnd, hside, hrd, hval⟩
  obtain ⟨hold₁, hold₂⟩ := sb_old_faces_legs hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀
  have h9 := sbReading₀_legs hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hf₁ hf₂ hnd
  have hF : ∀ ℓ' : ℕ → ℕ, (∀ n ∈ readingLegs (r.sb d).program sbN (r.sbReading₀ d), ℓ' n < K.A.dim (st.ltr n).1) →
      contentMap K (r.sb d) (r.exprs.length + 7) ((readingLegs (r.sb d).program sbN (r.sbReading₀ d)).map ℓ') =
        S₀.bbMap pl ((itemLegs ((k.next Kt).strip.deco.reading Lm)).map ℓ') := by
    intro ℓ' hv
    have hv₁ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₁ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with h | h <;> simp [h])
    have hv₂ := valid_map_sb (dim := K.A.dim) (ltr := st.ltr) (ℓ := ℓ') fun n hn => hv n (by
      have := hold₂ n hn
      rw [h9]; simp only [List.mem_append] at this ⊢; rcases this with (h | h) | h <;> simp [h])
    rw [sb_pre_value hK hd hu hp spot hI hs dat inv₁ move₁ fresh he he₀ H hf₁ hf₂ hnd ℓ' hv₁ hv₂]
    exact (SBCase.inner_value inv₁ dat move₁ fresh ℓ').symm
  obtain ⟨hfl, hclL, hV⟩ := sb_merged_value_core hI k hU hP hfr hrest H X₀ Y₀ hX hY hdisX hdisY hrootX hrootY hTx hTy
    hcP hcQ hmP hmQ hgX hgY hpx hpy hL₀ hL₁ hFV st.ltr hrg hok hnd₀ hdims (fun n => by rw [hpre]) hF
  have hlegs : itemLegs ((k.final Kt).deco.reading w'.ds) =
      readingLegs (r.sb d).program sbN (r.sbCl d).2.1 := by
    rw [hds]; show itemLegs ((k.final Kt).deco.reading Lm) = _
    rw [hfl, hclL, hpre]
  refine ⟨w', rest', by rw [hfinal]; exact hfin, by rw [hds], hlegs, fun ℓ hℓ => ?_⟩
  have := hV ℓ hℓ
  rw [← this, ← hlegs, hds]

end Value

end SymPlGH.Paper.Section14Record
