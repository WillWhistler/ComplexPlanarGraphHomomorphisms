module

public import SymPlGH.Paper.Section14RecordMoveM2FacesCupValue
public import SymPlGH.Paper.Section14RecordMoveM2FacesCupState
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped

/-!
# The contents of the faces after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

After the contraction every face of the record keeps its content, but the face of `ra`, whose content is the cup of
the string of the moved interval over the old content, placed at the letter `m2Pos` where the moved interval starts
(`Record.m2Face`, `m2Face_content_cup`, `m2Face_content_keep`). The reading of that face cuts there: the items of the
darts after `ra`, then the items of the stretch of `a` (`m2Face_reading_cut`).

On the state the map of each white face and of the outer face is the old one times the cup joining `yf` to `ys`,
exactly at the face of `ra` (`m2_white_region`, `m2_outer_region`). When the legs of the new reading of the record are
those of the old reading with `yf ++ ys.reverse` inserted at the cut, the map of the state at every valid index list,
rotated as the reading, is the new content (`content_step`); hence the match of the contents in `FaceMatch` for
every white face (`m2_white_content`) and for the outer face (`m2_outer_content`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-! ## The faces of the record after the contraction -/

namespace Record

variable (r : Record) (d : ℕ)

/-- **The entries of a face after the contraction.** -/
def m2FaceE (f : List ℕ × List (List RItem) × ℕ) (i : ℕ) : List RItem :=
  fuseSteps (r.m2St d) (m2Entry (fun j => (faceItems f j).map
      (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys)))
    (r.graph.L (r.graph.R (r.m2z d))) (r.graph.R (r.graph.L (r.m2z d))) (r.m2Ra d)
    (r.stretchItems (r.graph.R (r.m2Ra d))).length (r.stretchItems (r.graph.L (r.m2z d))).length
    (intervalItems (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 i)

/-- **A face after the contraction**: its surviving darts renumbered, their entries, and its content (the last cup of
the chain at the face of `ra`). -/
def m2Face (f : List ℕ × List (List RItem) × ℕ) : List ℕ × List (List RItem) × ℕ :=
  ((f.1.filter (r.graph.m2Keep (r.m2z d))).map (rankBelow (r.graph.m2Keep (r.m2z d))),
    (f.1.filter (r.graph.m2Keep (r.m2z d))).map (r.m2FaceE d f),
    if r.m2Ra d ∈ f.1 then cupChainTop (r.m2Pn d) f.2.2 r.exprs.length else f.2.2)

end Record

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-- **The faces after the contraction.** -/
theorem m2Core_faces_eq (h : m2Core r d = some r') : r'.faces = r.faces.map (r.m2Face d) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

/-- **The face of `ra`** is the one face of the record holding `ra`. -/
theorem m2CupFace_eq (hI : RunInvCore K r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    (hra : r.m2Ra d ∈ f.1) : r.m2CupFace d = f := by
  obtain ⟨hm, hra'⟩ := m2CupFace_mem ⟨f, hf, hra⟩
  have hnd := hI.facesNodup.1
  by_contra hne
  obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hf
  obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hm
  have hij : i ≠ j := fun e => hne (by rw [← hfj, ← hfi]; simp [e])
  rw [List.flatMap_def, List.nodup_flatten] at hnd
  have hp := List.pairwise_iff_getElem.mp hnd.2
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := hp i j (by simpa using hi) (by simpa using hj) hlt
    simp only [List.getElem_map, hfi, hfj] at this
    exact List.disjoint_left.mp this hra hra'
  · have := hp j i (by simpa using hj) (by simpa using hi) hlt
    simp only [List.getElem_map, hfi, hfj] at this
    exact List.disjoint_left.mp this hra' hra

/-- **The content of a face not holding `ra` is kept.** -/
theorem m2Face_content_keep (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∉ f.1) :
    contentMap K r' (r.m2Face d f).2.2 = contentMap K r f.2.2 := by
  obtain ⟨tgt, hl⟩ := hI.contentLegs _ hf
  have hfirst : (r.m2Face d f).2.2 = f.2.2 := by simp [Record.m2Face, hra]
  rw [hfirst, m2Core_contentMap_old hK hI h (lt_of_exprLegs_some hl)]

/-- **The content of the face of `ra`**: at an index list cut after the letter `m2Pos` into `u` and `v` of the
letters of the pieces, the cup of `u` against `v` times the old content at the rest. -/
theorem m2Face_content_cup (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (p u v s : List ℕ)
    (hp : p.length = r.m2Pos d) (hu : u.length = nodesLetters r'.program (r.m2Pn d)) (hv : v.length = u.length) :
    contentMap K r' (r.m2Face d f).2.2 (p ++ u ++ v ++ s) =
      cupLen u.length (u ++ v) * contentMap K r f.2.2 (p ++ s) := by
  have hcf := m2CupFace_eq hI hf hra
  have hfirst : (r.m2Face d f).2.2 = cupChainTop (r.m2Pn d) (r.m2CupFace d).2.2 r.exprs.length := by
    simp [Record.m2Face, hra, hcf]
  rw [hfirst, m2Core_cupContent hK hI h ⟨f, hf, hra⟩ p u v s hp hu hv, hcf]

/-! ## The cut of the reading of the face of `ra` -/

/-- The letters of a list of items are the number of their legs. -/
theorem length_readingLegs (ws : WordProgram) (nm : Naming) (l : List RItem) :
    (readingLegs ws nm l).length = itemLetters ws l := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [readingLegs, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    simp [itemLetters, RItem.legs, length_names]

theorem itemLetters_app (ws : WordProgram) (a b : List RItem) :
    itemLetters ws (a ++ b) = itemLetters ws a + itemLetters ws b := by
  simp [itemLetters]

/-- **The reading of a face cut at a dart**: the entries of the darts after it (the reading runs against the walk),
the entry of the dart, then the entries of the darts before it. -/
theorem faceReading_cut (darts : List ℕ) (E : ℕ → List RItem) {x : ℕ} (hx : x ∈ darts) :
    (darts.map E).reverse.flatten =
      (darts.drop (darts.idxOf x + 1)).reverse.flatMap E ++ E x ++ (darts.take (darts.idxOf x)).reverse.flatMap E := by
  have hlt : darts.idxOf x < darts.length := List.idxOf_lt_length_iff.mpr hx
  have e : darts = darts.take (darts.idxOf x) ++ x :: darts.drop (darts.idxOf x + 1) := by
    conv_lhs => rw [← List.take_append_drop (darts.idxOf x) darts]
    rw [List.drop_eq_getElem_cons hlt, List.getElem_idxOf hlt]
  conv_lhs => rw [e]
  simp [List.flatMap_def, List.map_reverse, List.flatten_append, List.append_assoc]

/-- **The cut of the reading of the face of `ra` after the contraction**: the items of the darts after `ra` and of
the stretch of `a`, of `m2Pos` letters, then the rest. -/
theorem m2Face_reading_cut (h : m2Core r d = some r') (hI : RunInvCore K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) (hra : r.m2Ra d ∈ f.1) (hkeep : r.graph.m2Keep (r.m2z d) (r.m2Ra d) = true) :
    ∃ X Z, Record.faceReading (r.m2Face d f) = X ++ Z ∧
      ∀ nm : Naming, (readingLegs r'.program nm X).length = r.m2Pos d := by
  have hcf := m2CupFace_eq hI hf hra
  set darts := f.1.filter (r.graph.m2Keep (r.m2z d))
  have hx : r.m2Ra d ∈ darts := List.mem_filter.mpr ⟨hra, hkeep⟩
  set E := r.m2FaceE d f
  set na := (r.stretchItems (r.graph.R (r.m2Ra d))).length
  refine ⟨(darts.drop (darts.idxOf (r.m2Ra d) + 1)).reverse.flatMap E ++ (E (r.m2Ra d)).take na,
    (E (r.m2Ra d)).drop na ++ (darts.take (darts.idxOf (r.m2Ra d))).reverse.flatMap E, ?_, ?_⟩
  · show (darts.map E).reverse.flatten = _
    rw [faceReading_cut darts E hx]
    conv_lhs => rw [← List.take_append_drop na (E (r.m2Ra d))]
    simp only [List.append_assoc]
  · intro nm
    rw [length_readingLegs, itemLetters_app]
    unfold Record.m2Pos m2CupPos
    have hE : r.m2CupE d = r.m2FaceE d f := by rw [← hcf]; rfl
    rw [← m2Core_program_eq h, hcf, hE]

/-- **The letters of the pieces** after the contraction are the letters of the string of the moved interval. -/
theorem m2_nodesLetters (hI : RunInvCore K r) (h : m2Core r d = some r') :
    nodesLetters r'.program (r.m2Pn d) = (piecesWord r.program (intervalPieces (r.m2Fz d))).length := by
  have hb := m2Pieces_below (d := d) hI
  have hw := pieceNodes_word hI.backward (intervalPieces (r.m2Fz d)) hb
  obtain ⟨more, hm⟩ := RTree.norm_grow
    (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d))
    ((r.m2Wy d).1, 2 * r.keyBound + 1)
  have hprog : r'.program = (r.m2Wy d).1 ++ more := by rw [m2Core_program_eq h]; exact hm
  have hlen := length_pieceNodes r.program (intervalPieces (r.m2Fz d))
  unfold nodesLetters piecesWord Record.m2Pn
  rw [List.length_flatMap]
  have key : ∀ (ns : List ℕ) (ps : List (ℕ × Bool)), ns.length = ps.length →
      (∀ y ∈ ns.zip ps, y.1 < (r.m2Wy d).1.length ∧ (r.m2Wy d).1.word y.1 = pieceWord r.program y.2) →
      (ns.map fun p => (r'.program.word p).length).sum = (ps.map fun x => (pieceWord r.program x).length).sum := by
    intro ns
    induction ns with
    | nil => intro ps hl _; cases ps with
      | nil => rfl
      | cons _ _ => simp at hl
    | cons n ns ih =>
      intro ps hl hy
      cases ps with
      | nil => simp at hl
      | cons x ps =>
        simp only [List.map_cons, List.sum_cons]
        have h₀ := hy (n, x) List.mem_cons_self
        rw [hprog, WordProgram.word_append _ _ h₀.1, h₀.2,
          ← hprog, ih ps (by simpa using hl) fun y hy' => hy y (List.mem_cons_of_mem _ hy')]
  by_cases hps : intervalPieces (r.m2Fz d) = []
  · rw [hps]; rfl
  · have hwy : r.m2Wy d = writePieces r.program (intervalPieces (r.m2Fz d)) := by
      unfold Record.m2Wy m2Write; rw [if_neg hps]
    exact key _ _ hlen (by rw [hwy]; exact hw)

/-! ## The match of the contents -/

/-- The labelling form of a content matched in `FaceMatch`. -/
theorem LabelMatch.of_rotate {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N : List ℕ} {rd : List Decision.Even.Open.Item}
    {R c : List ℕ → ℂ} {t : ℕ} (hrd : rd = (N.map (Sum.inl : ℕ → Decision.Even.Open.Item)).rotate t)
    (h : ∀ l : List ℕ, Valid dim (N.map ltr) l → R (l.rotate t) = c l) : LabelMatch dim ltr N rd R c := by
  intro ℓ hℓ
  rw [hrd, itemLegs_map_inl_rotate, List.map_rotate]
  exact h _ hℓ

/-- **One content through the contraction**: the old map matches the old content on the legs `N` read rotated by
`t`; the new map is the old one times the cup joining `yf` to `ys` when `q`; when `q` the new legs are `N` with
`yf ++ ys.reverse` inserted after `P` and the new content is the cup over the old one there, otherwise the legs and
the content are kept. Then the new map matches the new content on the new legs (without repetition) read rotated by
`t'`. -/
theorem content_step {dim : ℕ → ℕ} {ltr : ℕ → Letter} {N N' yf ys : List ℕ} {rd rd' : List Decision.Even.Open.Item}
    {R R' c c' : List ℕ → ℂ} {t t' : ℕ} {q : Prop} [Decidable q]
    (hrd : rd = (N.map Sum.inl).rotate t) (hR : ∀ l : List ℕ, Valid dim (N.map ltr) l → R (l.rotate t) = c l)
    (hrd' : rd' = (N'.map Sum.inl).rotate t') (hnd' : N'.Nodup) (hlen : ys.length = yf.length)
    (hreg : ∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map ℓ) * (if q then joinVal yf ys ℓ else 1))
    (hcup : q → ∃ P S, N = P ++ S ∧ N' = P ++ (yf ++ ys.reverse) ++ S ∧
      ∀ p u v s : List ℕ, p.length = P.length → u.length = yf.length → v.length = u.length →
        c' (p ++ u ++ v ++ s) = cupLen u.length (u ++ v) * c (p ++ s))
    (hkeep : ¬ q → N' = N ∧ ∀ l, c' l = c l) :
    ∀ l : List ℕ, Valid dim (N'.map ltr) l → R' (l.rotate t') = c' l := by
  have hL := LabelMatch.of_rotate hrd hR
  refine (labelMatch_iff hrd' hnd').mp ?_
  by_cases hq : q
  · obtain ⟨P, S, h₁, h₂, hc⟩ := hcup hq
    rw [h₁] at hL
    rw [h₂]
    exact hL.insertCup hlen (fun ℓ => by rw [hreg ℓ, ite_cond_eq_true _ _ (eq_true hq)]) hc
  · obtain ⟨h₁, hc⟩ := hkeep hq
    rw [h₁]
    exact hL.congr (fun ℓ => by rw [hreg ℓ, ite_cond_eq_false _ _ (eq_false hq), mul_one]) hc

section States

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
  (spot : LiftSpot st ds c)

include hu hp spot in
/-- **The content of a white face after the contraction** (the match of the contents in `FaceMatch`): the white face
`w` of the state matches the face `f` of the record with the legs `N` read rotated by `t`; the image of `w` reads the
legs of the face of the record after the contraction (without repetition) rotated by `t'`; the dart `ra` of the
state lies on `w` exactly when `r.m2Ra d` lies on `f`; at the face of `ra` the new legs are the old ones with
`yf ++ ys.reverse` inserted after `P` of `m2Pos` letters, elsewhere they are kept; the pieces have `|yf|` letters.
Then the map of the image of `w` matches the content of the face after the contraction. -/
theorem m2_white_content (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {z : D} (hd : st.black z = true)
    (move₁ : M2At ((st.liftAt c).m2Norm z).S ((st.liftAt c).m2Norm z).markedP z)
    (move : M2At st.S (fun _ => False) z) (hcd : ¬ st.S.left.SameCycle c z) {yf ys : List ℕ}
    (fresh : M2Fresh Kt ((st.liftAt c).m2Norm z) z yf ys) {w : WRec D} (hw : w ∈ st.whites)
    (hra : st.S.left⁻¹ (st.S.right z) ∈ w.ds ↔ r.m2Ra d ∈ f.1) {N N' : List ℕ} {t t' : ℕ}
    (hrd : st.frame.dc.reading w.ds = (N.map Sum.inl).rotate t)
    (hR : ∀ l : List ℕ, Valid K.A.dim (N.map st.ltr) l → w.R (l.rotate t) = contentMap K r f.2.2 l)
    (hrd' : (((st.liftAt c).m2Norm z).m2Next Kt z move₁ yf ys).strip.frame.dc.reading
      (m2WhiteImage st c z move₁ yf ys w).ds = (N'.map Sum.inl).rotate t')
    (hnd' : N'.Nodup)
    (hcup : r.m2Ra d ∈ f.1 → ∃ P S, N = P ++ S ∧ N' = P ++ (yf ++ ys.reverse) ++ S ∧ P.length = r.m2Pos d)
    (hkeep : r.m2Ra d ∉ f.1 → N' = N)
    (hY : nodesLetters r'.program (r.m2Pn d) = yf.length) :
    ∀ l : List ℕ, Valid K.A.dim (N'.map st.ltr) l →
      (m2WhiteImage st c z move₁ yf ys w).R (l.rotate t') = contentMap K r' (r.m2Face d f).2.2 l := by
  have hlen : ys.length = yf.length := by
    have h1 := congrArg List.length fresh.letters_f
    have h2 := congrArg List.length fresh.letters_s
    simp only [List.length_map] at h1 h2
    rw [h1, h2]
  refine content_step (q := r.m2Ra d ∈ f.1) hrd hR hrd' hnd' hlen (fun ℓ => ?_) (fun hq => ?_) (fun hq => ?_)
  · rw [m2_white_region hu hp spot hd move₁ move hcd fresh hw ℓ]
    simp only [hra]
  · obtain ⟨P, S, h₁, h₂, hP⟩ := hcup hq
    exact ⟨P, S, h₁, h₂, fun p u v s hp' hu' hv' =>
      m2Face_content_cup hK hI h hf hq p u v s (hp'.trans hP) (hu'.trans hY.symm) hv'⟩
  · exact ⟨hkeep hq, fun l => by rw [m2Face_content_keep hK hI h hf hq]⟩

include hu hp spot in
/-- **The content of the outer face after the contraction** (the match of the contents in `FaceMatch`), as for a
white face, with the outer map and the outer reading. -/
theorem m2_outer_content (hK : K.DetachedLocal) (hI : RunInvCore K r) (h : m2Core r d = some r')
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {z : D} (hd : st.black z = true)
    (move₁ : M2At ((st.liftAt c).m2Norm z).S ((st.liftAt c).m2Norm z).markedP z)
    (move : M2At st.S (fun _ => False) z) (hcd : ¬ st.S.left.SameCycle c z) {yf ys : List ℕ}
    (fresh : M2Fresh Kt ((st.liftAt c).m2Norm z) z yf ys)
    (hra : st.S.left⁻¹ (st.S.right z) ∈ ds ↔ r.m2Ra d ∈ f.1) {N N' : List ℕ} {t t' : ℕ}
    (hrd : st.frame.outerReading = (N.map Sum.inl).rotate t)
    (hR : ∀ l : List ℕ, Valid K.A.dim (N.map st.ltr) l → st.outerMap (l.rotate t) = contentMap K r f.2.2 l)
    (hrd' : (((st.liftAt c).m2Norm z).m2Next Kt z move₁ yf ys).strip.frame.outerReading = (N'.map Sum.inl).rotate t')
    (hnd' : N'.Nodup)
    (hcup : r.m2Ra d ∈ f.1 → ∃ P S, N = P ++ S ∧ N' = P ++ (yf ++ ys.reverse) ++ S ∧ P.length = r.m2Pos d)
    (hkeep : r.m2Ra d ∉ f.1 → N' = N)
    (hY : nodesLetters r'.program (r.m2Pn d) = yf.length) :
    ∀ l : List ℕ, Valid K.A.dim (N'.map st.ltr) l →
      (((st.liftAt c).m2Norm z).m2Next Kt z move₁ yf ys).strip.outerMap (l.rotate t') =
        contentMap K r' (r.m2Face d f).2.2 l := by
  have hlen : ys.length = yf.length := by
    have h1 := congrArg List.length fresh.letters_f
    have h2 := congrArg List.length fresh.letters_s
    simp only [List.length_map] at h1 h2
    rw [h1, h2]
  refine content_step (q := r.m2Ra d ∈ f.1) hrd hR hrd' hnd' hlen (fun ℓ => ?_) (fun hq => ?_) (fun hq => ?_)
  · rw [m2_outer_region hu hp spot hd move₁ move hcd fresh ℓ]
    simp only [hra]
  · obtain ⟨P, S, h₁, h₂, hP⟩ := hcup hq
    exact ⟨P, S, h₁, h₂, fun p u v s hp' hu' hv' =>
      m2Face_content_cup hK hI h hf hq p u v s (hp'.trans hP) (hu'.trans hY.symm) hv'⟩
  · exact ⟨hkeep hq, fun l => by rw [m2Face_content_keep hK hI h hf hq]⟩

end States

end SymPlGH.Paper.Section14Record
