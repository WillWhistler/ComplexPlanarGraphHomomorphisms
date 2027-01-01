module

public import SymPlGH.Paper.Section14RecordMoveWLPBeyondFace
public import SymPlGH.Decision.Even.Open.StateLeafOuter

/-!
# The face beyond the leg of `P_z` after the move, when it is the outer face (Lemma 14.11)

The map of the stripped state is read on its outer reading without the marks (`OState.stripMap`); at the legs of that
reading it is the outer map at the legs of the outer reading (`strip_outer_names`). When the face beyond the leg of
`P_z` is the outer face, the move reads the outer map through the term (`OState.lpOuterMap`), and the outer face of
the record after the move matches the stripped state after the move (`wlp_beyond_outer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked

section Strip

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The outer reading of the strip of a state with one face piece. -/
theorem strip_outerReading (st : OState D) {ds : List D} (hp : st.pieces = [.face ds]) :
    st.strip.frame.outerReading = afterMark ((st.deco.reading ds).filter notMark) markOne := by
  have hp' : st.strip.pieces = [.face ds] := hp
  unfold Frame.outerReading
  show (match st.strip.pieces with
    | [P] => afterMark (st.deco.stripSeg.pieceReading P) markOne
    | [P₁, P₂] => afterMark (st.deco.stripSeg.pieceReading P₁) markOne ++
        afterMark (st.deco.stripSeg.pieceReading P₂) markTwo
    | _ => []) = _
  rw [hp']
  exact congrArg (fun r => afterMark r markOne) (st.deco.stripSeg_reading ds)

/-- The outer reading of a state with one face piece. -/
theorem outerReading_face (st : OState D) {ds : List D} (hp : st.pieces = [.face ds]) :
    st.frame.outerReading = afterMark (st.deco.reading ds) markOne := by
  unfold Frame.outerReading
  show (match st.pieces with
    | [P] => afterMark (st.deco.pieceReading P) markOne
    | [P₁, P₂] => afterMark (st.deco.pieceReading P₁) markOne ++ afterMark (st.deco.pieceReading P₂) markTwo
    | _ => []) = _
  rw [hp]
  rfl

/-- **The map of the strip read by names**: at the legs of the outer reading of the strip it is the outer map at
the legs of the outer reading. -/
theorem strip_outer_names (st : OState D) {ds : List D} (hp : st.pieces = [.face ds]) (ℓ : ℕ → ℕ) :
    st.strip.outerMap ((itemLegs st.strip.frame.outerReading).map ℓ) =
      st.outerMap ((itemLegs st.frame.outerReading).map ℓ) := by
  have e₄ : st.strip.outerMap = rotMap st.outerMap
      (legShift ((st.deco.reading ds).filter notMark)
        (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1))
      (legShift (st.deco.reading ds) ((st.deco.reading ds).idxOf (Sum.inr markOne) + 1)) := by
    show st.stripMap = _
    unfold OState.stripMap
    rw [hp]
  rw [strip_outerReading st hp, outerReading_face st hp, e₄]
  unfold afterMark
  rw [itemLegs_rotate, itemLegs_rotate, itemLegs_filter_notMark]
  refine rotMap_apply _ _ ?_ ℓ
  have := legShift_le ((st.deco.reading ds).filter notMark)
    (((st.deco.reading ds).filter notMark).idxOf (Sum.inr markOne) + 1)
  rwa [itemLegs_filter_notMark] at this

end Strip

section Beyond

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

include inv dat in
/-- **The outer face beyond the leg of `P_z` after the move**: as `wlp_beyond_face`, for the outer face `ds₀` of the
state holding `P_i`. -/
theorem wlp_beyond_outer {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : Dt ≃ Fin m)
    (e' : (move.cut c.C).Dart ≃ Fin m') (hdim : K.A.dim = Kt.dim)
    {ds₀ : List Dt} (hp : c.pieces = [.face ds₀]) (hkw : c.lpKi pl ∈ ds₀)
    (F : List ℕ) (X : List (List RItem)) (node node' : ℕ)
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry c.ltr (F, X, node) ds₀ c.strip.outerMap
      c.strip.frame.outerReading)
    (hF : ∀ i ∈ F, i < m) (rank : ℕ → ℕ)
    (hDL : (dartsOf e' (F.map rank)).map (move.cut c.C).flag = dartsOf e F)
    (hki : (e (c.lpKi pl)).val ∈ F) (hXl : X.length = F.length)
    (f g : List RItem → List RItem)
    (hoff : ∀ (k : ℕ) (hk : k < X.length), k ≠ F.idxOf (e (c.lpKi pl)).val →
      readingLegs r'.program nm' (f X[k]) = readingLegs r.program nm X[k])
    (hon : ∀ (hk : F.idxOf (e (c.lpKi pl)).val < X.length), ∃ Rest,
      readingLegs r.program nm X[F.idxOf (e (c.lpKi pl)).val] =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm' (g (f X[F.idxOf (e (c.lpKi pl)).val])) =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ (pl.y' ++ pl.n) ++ Rest)
    (hnd : ∀ Pre Suf, readingLegs r.program nm (Record.faceReading (F, X, node)) = Pre ++ stackSecond pl.ps ++ Suf →
      (Pre ++ stackSecond pl.ps ++ Suf ++ pl.y' ++ pl.n).Nodup)
    (Wt : Word) (hWt : Wt.map Prod.fst = (((stackSecond pl.ps).map c.ltr).map Prod.fst).reverse)
    (E : List ℕ → ℂ)
    (hE : ∀ a b u, a.length = pl.y'.length → b.length = pl.n.length → u.length = (stackSecond pl.ps).length →
      Valid Kt.dim (pl.y'.map c.ltr) a → Valid Kt.dim (pl.n.map c.ltr) b → Valid Kt.dim Wt u →
      E (a ++ b ++ u) = pl.c * pl.L (u ++ a) b)
    (hcont : ∀ Pre Suf, Pre = ((X.drop (F.idxOf (e (c.lpKi pl)).val + 1)).map (readingLegs r.program nm)).reverse.flatten ++
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) →
      readingLegs r.program nm (Record.faceReading (F, X, node)) = Pre ++ stackSecond pl.ps ++ Suf →
      readingLegs r'.program nm'
        (Record.faceReading (F.map rank, (X.map f).modify (F.idxOf (e (c.lpKi pl)).val) g, node')) =
          Pre ++ (pl.y' ++ pl.n) ++ Suf →
      ∀ l, Valid Kt.dim ((Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr) l →
        contentMap K r' node' l = sumOver Kt.dim Wt (fun u =>
          E ((l.drop Pre.length).take pl.y'.length ++ (l.drop (Pre.length + pl.y'.length)).take pl.n.length ++ u) *
            contentMap K r node (l.take Pre.length ++ u.reverse ++
              l.drop (Pre.length + pl.y'.length + pl.n.length)))) :
    FaceMatch K r' nm' e' (c.lpNext Kt move).strip.frame.dc.entry (c.lpNext Kt move).strip.ltr
      (F.map rank, (X.map f).modify (F.idxOf (e (c.lpKi pl)).val) g, node')
      (pullList (move.cut c.C).flag ds₀) (c.lpNext Kt move).strip.outerMap
      (c.lpNext Kt move).strip.frame.outerReading := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := hf
  set DL := dartsOf e F
  set DL' := dartsOf e' (F.map rank)
  set fl := (move.cut c.C).flag
  set i := F.idxOf (e (c.lpKi pl)).val
  have hds₀ : ds₀ ∈ facePieces c.pieces := by rw [hp]; exact List.mem_singleton_self _
  have cyc := (inv.records.outerCycle ds₀ hds₀).1
  have hcyc : IsCycleList (facePerm c.S) DL := IsCycleList.of_rotate (hds ▸ cyc)
  have hkout : c.lpKi pl ∈ (facePieces c.pieces).flatten := List.mem_flatten.mpr ⟨ds₀, hds₀, hkw⟩
  -- the entries
  have hent' := wlp_beyond_entries inv dat move e e' F hF rank hDL hcyc hki X r.program r'.program nm nm' hent f g
    hoff hon
  have hlenX : i < X.length := by rw [hXl]; exact List.idxOf_lt_length_iff.mpr hki
  -- the darts
  have hds' : pullList fl ds₀ = DL'.rotate j := by
    rw [hds, ← hDL, ← List.map_rotate, pullList_map]
  -- the pieces after the move
  have hp' : (c.lpNext Kt move).pieces = [.face (pullList fl ds₀)] := by
    show c.pieces.map (Piece.pullTo fl) = _
    rw [hp]
    rfl
  -- the readings
  set X' := (X.map f).modify i g with hX'
  have hmapE := forall₂_map_eq hent'
  obtain ⟨t₁, ht₁⟩ := Deco.reading_rotate_entries (c.lpNext Kt move).strip.frame.dc DL' _ hmapE j
  have hrd₁ : (c.lpNext Kt move).strip.frame.dc.reading (pullList fl ds₀) =
      ((readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))).map Sum.inl).rotate t₁ := by
    rw [hds', ht₁, Record.faceReading, readingLegs_flatten]
    congr 1
    simp [List.map_flatten, List.map_reverse, Function.comp_def]
  have hor : (c.lpNext Kt move).strip.frame.outerReading =
      ((c.lpNext Kt move).strip.frame.dc.reading (pullList fl ds₀)).rotate
        (((c.lpNext Kt move).strip.frame.dc.reading (pullList fl ds₀)).idxOf (Sum.inr markOne) + 1) := by
    rw [strip_outerReading _ hp', show (c.lpNext Kt move).strip.frame.dc.reading (pullList fl ds₀) =
      ((c.lpNext Kt move).deco.reading (pullList fl ds₀)).filter notMark from Deco.stripSeg_reading (c.lpNext Kt move).deco _]
    rfl
  set k₁ := ((c.lpNext Kt move).strip.frame.dc.reading (pullList fl ds₀)).idxOf (Sum.inr markOne) + 1
  have hrd' : (c.lpNext Kt move).strip.frame.outerReading =
      ((readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))).map Sum.inl).rotate (t₁ + k₁) := by
    rw [hor, hrd₁, List.rotate_rotate]
  -- the split of the readings
  obtain ⟨Rest, hX₁, hX₂⟩ := hon hlenX
  obtain ⟨Pre, Suf, hPre, hOL, hNL⟩ := flatten_reverse_split (readingLegs r.program nm) (readingLegs r'.program nm') X X' i
    hlenX (by simp [hX']) (fun k h h' hk => by
      simp only [hX', List.getElem_modify, if_neg (Ne.symm hk), List.getElem_map]
      exact hoff k h hk)
    (c.deco.fringeLegs (c.S.right (c.lpKi pl))) (stackSecond pl.ps) Rest (pl.y' ++ pl.n) hX₁
    (by simp only [hX', List.getElem_modify, if_pos rfl, List.getElem_map]; exact hX₂)
  have hOL' : readingLegs r.program nm (Record.faceReading (F, X, node)) = Pre ++ stackSecond pl.ps ++ Suf := by
    rw [Record.faceReading, readingLegs_flatten]; exact hOL
  have hNL' : readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node')) =
      Pre ++ (pl.y' ++ pl.n) ++ Suf := by
    rw [Record.faceReading, readingLegs_flatten]; exact hNL
  refine ⟨hent', j, t₁ + k₁, hds', hrd', fun l hl => ?_⟩
  set t' := t₁ + k₁
  -- the legs of the outer readings
  have hnew : itemLegs (c.lpNext Kt move).strip.frame.outerReading = (Pre ++ pl.y' ++ pl.n ++ Suf).rotate t' := by
    rw [hrd', hNL', ← List.map_rotate, itemLegs_map_inl]
    simp only [List.append_assoc]
  have hold : itemLegs c.strip.frame.outerReading = (Pre ++ stackSecond pl.ps ++ Suf).rotate t := by
    rw [hrd, hOL', ← List.map_rotate, itemLegs_map_inl]
  have hnd' := hnd Pre Suf hOL'
  have hmap : (c.lpNext Kt move).outerMap = c.lpCompose pl Kt (itemLegs c.frame.outerReading)
      (itemLegs (c.lpOuterReading pl)) c.outerMap := by
    show c.lpOuterMap pl Kt = _
    unfold OState.lpOuterMap
    rw [if_pos hkout]
  obtain ⟨hob₁, hob₂⟩ := dat.outer_beyond inv hkout
  have hR' : ∀ ℓ : ℕ → ℕ, (c.lpNext Kt move).strip.outerMap (((Pre ++ pl.y' ++ pl.n ++ Suf).rotate t').map ℓ) =
      sumVars (fun m => Kt.dim (c.ltr m).1) (stackSecond pl.ps) (fun ℓ₁ => pl.c *
        pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        c.strip.outerMap (((Pre ++ stackSecond pl.ps ++ Suf).rotate t).map ℓ₁)) ℓ := by
    intro ℓ
    rw [← hnew, strip_outer_names _ hp', hmap, dat.lp_outerReading inv move,
      OState.lpCompose_apply c pl Kt _ _ c.outerMap ℓ hob₁ hob₂, ← hold]
    congr 1
    funext ℓ₁
    rw [strip_outer_names c hp ℓ₁]
  have hRo : ∀ l, Valid Kt.dim ((Pre ++ stackSecond pl.ps ++ Suf).map c.ltr) l →
      c.strip.outerMap (l.rotate t) = contentMap K r node l := fun l hl => by
    rw [← hdim] at hl
    exact hR l (by rw [hOL']; exact hl)
  have hl' : Valid Kt.dim ((Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr) l := by
    rw [← hdim]
    have : (readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))).map
        (c.lpNext Kt move).strip.ltr = (Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr := by
      rw [hNL']; simp only [List.append_assoc]; rfl
    rw [← this]; exact hl
  have hnd'' : (Pre ++ stackSecond pl.ps ++ Suf ++ pl.y' ++ pl.n).Nodup := hnd'
  rw [beyond_content Kt.dim c.ltr Pre (stackSecond pl.ps) Suf pl.y' pl.n hnd'' Wt hWt c.strip.outerMap
    (contentMap K r node) t hRo E pl.c pl.L hE _ t' hR' l hl', hcont Pre Suf hPre hOL' hNL' l hl']

include inv dat in
/-- **The outer face after the move, when it does not hold `P_i`**: its reading and its map do not change. -/
theorem wlp_untouched_outer {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : Dt ≃ Fin m)
    (e' : (move.cut c.C).Dart ≃ Fin m') (rank : ℕ → ℕ)
    (hrank : ∀ y, (e' y).val = rank (e ((move.cut c.C).flag y))) (keep : ℕ → Bool)
    (hkeep : ∀ x, (∃ y, (move.cut c.C).flag y = x) ↔ keep (e x) = true)
    {ds₀ : List Dt} (hp : c.pieces = [.face ds₀]) (hk : c.lpKi pl ∉ ds₀)
    {f : List ℕ × List (List RItem) × ℕ}
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry c.ltr f ds₀ c.strip.outerMap c.strip.frame.outerReading)
    (hdarts : ∀ i ∈ f.1, i < m ∧ keep i = true)
    (hlegs : ∀ its ∈ f.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its)
    (hcont : contentMap K r' f.2.2 = contentMap K r f.2.2) :
    FaceMatch K r' nm' e' (c.lpNext Kt move).strip.frame.dc.entry (c.lpNext Kt move).strip.ltr
      (f.1.map rank, f.2.1, f.2.2) (pullList (move.cut c.C).flag ds₀) (c.lpNext Kt move).strip.outerMap
      (c.lpNext Kt move).strip.frame.outerReading := by
  have hds₀ : ds₀ ∈ facePieces c.pieces := by rw [hp]; exact List.mem_singleton_self _
  have cyc := (inv.records.outerCycle ds₀ hds₀).1
  have hL : ds₀ ∈ c.whites.map (·.ds) ++ facePieces c.pieces := List.mem_append_right _ hds₀
  have hkout : c.lpKi pl ∉ (facePieces c.pieces).flatten := by
    rw [hp]; simpa [facePieces] using hk
  set fl := (move.cut c.C).flag
  have hsurv : ∀ x ∈ ds₀, ∃ y, fl y = x := fun x hx => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    have : x ∈ dartsOf e f.1 := by rw [hds, List.mem_rotate] at hx; exact hx
    rw [dartsOf_mem_iff] at this
    exact (hkeep x).2 (hdarts _ this).2
  have hp' : (c.lpNext Kt move).pieces = [.face (pullList fl ds₀)] := by
    show c.pieces.map (Piece.pullTo fl) = _
    rw [hp]
    rfl
  have hread : (c.lpNext Kt move).deco.reading (pullList fl ds₀) = c.deco.reading ds₀ := by
    refine (c.onCut_reading (move.cut c.C) (c.lpData Kt move) rfl _).trans ?_
    show (c.lpDeco pl).reading ((pullList fl ds₀).map fl) = _
    rw [pullList_map_of_surv _ hsurv]
    exact inv.lpReading_same hL hk
  have hor : (c.lpNext Kt move).strip.frame.outerReading = c.strip.frame.outerReading := by
    rw [strip_outerReading _ hp', strip_outerReading _ hp, hread]
  have hmap : (c.lpNext Kt move).strip.outerMap = c.strip.outerMap := by
    show (c.lpNext Kt move).stripMap = c.stripMap
    unfold OState.stripMap
    rw [hp', hp]
    show rotMap (c.lpOuterMap pl Kt) _ _ = _
    unfold OState.lpOuterMap
    rw [if_neg hkout]
    simp only
    rw [hread]
  rw [hor, hmap]
  refine faceMatch_untouched e e' fl rank hrank keep hkeep hf hdarts (fun y y' hy hy' => ?_) hlegs hcont
  rw [lp_strip_entry move, Deco.stripSeg_entry, strip_entry, Deco.stripSeg_entry,
    lp_entry_off' (fun h => hk (h ▸ hy)) (fun h => lp_kb_not_mem cyc hk (h ▸ hy'))]

end Beyond

end SymPlGH.Paper.Section14Record
