module

public import SymPlGH.Paper.Section14RecordMoveWLPBeyondOuter
public import SymPlGH.Paper.Section14RecordMoveWLPUntouched

/-!
# The faces after the move at an unshaded doubled leaf (Lemma 14.11)

The faces of the record after the move are the old faces without the bigon, their darts numbered by rank; the face
beyond the leg of `P_z` has new entries and a new content. Against the stripped state after the move: the first face
is the outer face (the face beyond, `wlp_beyond_outer`, or untouched, `wlp_untouched_outer`), and the other faces are,
in the order of the old ones without the bigon, the inner white faces other than the petal (`wlp_beyond_face`,
`wlp_untouched_face`): `wlp_faces`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

include dat in
/-- **The darts of the petal are the only darts of the state on it**: no other inner white face holds `d`. -/
theorem LeafData.d_not_rest (inv : StateInv Kt letters decs PM c) {w : WRec Dt} (hw : w ∈ pl.restW) :
    pl.d ∉ w.ds := by
  intro h
  have hnd := inv.records.faceNodup
  have hw' : w ∈ c.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hw
  have hall : (c.blacks ++ c.whites.map (·.ds) ++ facePieces c.pieces).flatten.Nodup := hnd
  rw [dat.whites] at hall
  simp only [List.map_cons, List.append_assoc, List.flatten_append, List.flatten_cons] at hall
  have h₁ := (List.nodup_append.mp hall).2.1
  have h₂ := List.nodup_append.mp h₁
  have hmem : pl.d ∈ (pl.restW.map (·.ds)).flatten :=
    List.mem_flatten.mpr ⟨w.ds, List.mem_map_of_mem hw, h⟩
  exact h₂.2.2 pl.d (by simp [OState.lpR₂]) pl.d (List.mem_append_left _ hmem) rfl

theorem filterMap_ite_none {α β : Type} (P : α → Prop) [DecidablePred P] (φ : α → β) :
    ∀ l : List α, l.filterMap (fun x => if P x then none else some (φ x)) = (l.filter fun x => !decide (P x)).map φ
  | [] => rfl
  | a :: l => by
    rw [List.filterMap_cons, List.filter_cons, filterMap_ite_none P φ l]
    by_cases h : P a <;> simp [h]

include inv dat in
/-- **The faces after the move.** The record `r'` has the faces of `r` without the face of `d` (the bigon), the
darts numbered by rank, the face beyond the leg of `P_z` (the face of `P_i`) with the entries `(X.map f).modify i g`
at the position `i` of `P_i` and the content `node'`, and the others unchanged. When every untouched face keeps the
legs of its items and its content, and the face beyond has the facts of `wlp_beyond_face`, the faces of `r'` match
the stripped state after the move. -/
theorem wlp_faces {K : RecordKit} {r r' : Record} {nm nm' : Naming} (e : Dt ≃ Fin r.graph.count)
    (hL : ∀ x, (e (c.S.left x)).val = r.graph.left.getD (e x) 0)
    (hR : ∀ x, (e (c.S.right x)).val = r.graph.right.getD (e x) 0) (hdim : K.A.dim = Kt.dim)
    (hold : ∃ outer inner, r.faces = outer :: inner ∧
      (∃ ds₀, c.strip.pieces = [.face ds₀] ∧
        FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr outer ds₀ c.strip.outerMap c.strip.frame.outerReading) ∧
      ∃ ws : List (WRec Dt), ws.Perm c.strip.whites ∧
        List.Forall₂ (fun f (w : WRec Dt) =>
          FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr f w.ds w.R (c.strip.frame.dc.reading w.ds)) inner ws)
    {m' : ℕ} (e' : (move.cut c.C).Dart ≃ Fin m')
    (he' : ∀ y, (e' y).val = r.graph.leafRank (e pl.d) (e ((move.cut c.C).flag y)))
    (f g : List RItem → List RItem) (node' : ℕ)
    (hfaces : r'.faces = r.faces.filterMap fun F => if (e pl.d).val ∈ F.1 then none
      else if (e (c.lpKi pl)).val ∈ F.1 then
        some (F.1.map (r.graph.leafRank (e pl.d)), (F.2.1.map f).modify (F.1.idxOf (e (c.lpKi pl)).val) g, node')
      else some (F.1.map (r.graph.leafRank (e pl.d)), F.2.1, F.2.2))
    (hdarts : ∀ F ∈ r.faces, (e pl.d).val ∉ F.1 → ∀ i ∈ F.1, i < r.graph.count ∧
      r.graph.leafKeep (e pl.d) i = true)
    (hXl : ∀ F ∈ r.faces, F.2.1.length = F.1.length)
    (hun : ∀ F ∈ r.faces, (e pl.d).val ∉ F.1 → (e (c.lpKi pl)).val ∉ F.1 → ∀ (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd → L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces →
      (∀ its ∈ F.2.1, readingLegs r'.program nm' its = readingLegs r.program nm its) ∧
        contentMap K r' F.2.2 = contentMap K r F.2.2)
    (hoff : ∀ F ∈ r.faces, (e (c.lpKi pl)).val ∈ F.1 → ∀ (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd → L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces →
      ∀ (k : ℕ) (hk : k < F.2.1.length),
      k ≠ F.1.idxOf (e (c.lpKi pl)).val → readingLegs r'.program nm' (f F.2.1[k]) = readingLegs r.program nm F.2.1[k])
    (hon : ∀ F ∈ r.faces, (e (c.lpKi pl)).val ∈ F.1 → ∀ (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd → L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces →
      ∀ (hk : F.1.idxOf (e (c.lpKi pl)).val < F.2.1.length),
      ∃ Rest, readingLegs r.program nm F.2.1[F.1.idxOf (e (c.lpKi pl)).val] =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ stackSecond pl.ps ++ Rest ∧
      readingLegs r'.program nm' (g (f F.2.1[F.1.idxOf (e (c.lpKi pl)).val])) =
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) ++ (pl.y' ++ pl.n) ++ Rest)
    (hnd : ∀ F ∈ r.faces, (e (c.lpKi pl)).val ∈ F.1 → ∀ (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd → L ∈ pl.restW.map (·.ds) ++ facePieces c.pieces →
      ∀ Pre Suf,
      readingLegs r.program nm (Record.faceReading F) = Pre ++ stackSecond pl.ps ++ Suf →
      (Pre ++ stackSecond pl.ps ++ Suf ++ pl.y' ++ pl.n).Nodup)
    (Wt : Word) (hWt : Wt.map Prod.fst = (((stackSecond pl.ps).map c.ltr).map Prod.fst).reverse)
    (E : List ℕ → ℂ)
    (hE : ∀ a b u, a.length = pl.y'.length → b.length = pl.n.length → u.length = (stackSecond pl.ps).length →
      Valid Kt.dim (pl.y'.map c.ltr) a → Valid Kt.dim (pl.n.map c.ltr) b → Valid Kt.dim Wt u →
      E (a ++ b ++ u) = pl.c * pl.L (u ++ a) b)
    (hcont : ∀ F ∈ r.faces, (e (c.lpKi pl)).val ∈ F.1 → ∀ Pre Suf,
      Pre = ((F.2.1.drop (F.1.idxOf (e (c.lpKi pl)).val + 1)).map (readingLegs r.program nm)).reverse.flatten ++
        c.deco.fringeLegs (c.S.right (c.lpKi pl)) →
      readingLegs r.program nm (Record.faceReading F) = Pre ++ stackSecond pl.ps ++ Suf →
      readingLegs r'.program nm'
        (Record.faceReading (F.1.map (r.graph.leafRank (e pl.d)),
          (F.2.1.map f).modify (F.1.idxOf (e (c.lpKi pl)).val) g, node')) = Pre ++ (pl.y' ++ pl.n) ++ Suf →
      ∀ l, Valid Kt.dim ((Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr) l →
        contentMap K r' node' l = sumOver Kt.dim Wt (fun u =>
          E ((l.drop Pre.length).take pl.y'.length ++ (l.drop (Pre.length + pl.y'.length)).take pl.n.length ++ u) *
            contentMap K r F.2.2 (l.take Pre.length ++ u.reverse ++
              l.drop (Pre.length + pl.y'.length + pl.n.length))))
    (hdout : ∀ outer inner, r.faces = outer :: inner → (e pl.d).val ∉ outer.1) :
    ∃ outer inner, r'.faces = outer :: inner ∧
      (∃ ds₀, (c.lpNext Kt move).strip.pieces = [.face ds₀] ∧
        FaceMatch K r' nm' e' (c.lpNext Kt move).strip.frame.dc.entry (c.lpNext Kt move).strip.ltr outer ds₀
          (c.lpNext Kt move).strip.outerMap (c.lpNext Kt move).strip.frame.outerReading) ∧
      ∃ ws : List (WRec (move.cut c.C).Dart), ws.Perm (c.lpNext Kt move).strip.whites ∧
        List.Forall₂ (fun F (w : WRec (move.cut c.C).Dart) =>
          FaceMatch K r' nm' e' (c.lpNext Kt move).strip.frame.dc.entry (c.lpNext Kt move).strip.ltr F w.ds w.R
            ((c.lpNext Kt move).strip.frame.dc.reading w.ds)) inner ws := by
  obtain ⟨outer, inner, hrf, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩ := hold
  set fl := (move.cut c.C).flag
  set rank := r.graph.leafRank (e pl.d)
  set keep := r.graph.leafKeep (e pl.d)
  set i₀ := e pl.d
  set ki := e (c.lpKi pl)
  have hrank : ∀ y, (e' y).val = rank (e (fl y)) := he'
  have hkeep : ∀ x, (∃ y, fl y = x) ↔ keep (e x) = true := leafKeep_iff e hL hR move
  have hp₀ : c.pieces = [.face ds₀] := hp
  set φ : List ℕ × List (List RItem) × ℕ → List ℕ × List (List RItem) × ℕ := fun F =>
    if ki.val ∈ F.1 then (F.1.map rank, (F.2.1.map f).modify (F.1.idxOf ki.val) g, node')
    else (F.1.map rank, F.2.1, F.2.2) with hφ
  have hfm : ∀ F, (if i₀.val ∈ F.1 then none else if ki.val ∈ F.1 then
      some (F.1.map rank, (F.2.1.map f).modify (F.1.idxOf ki.val) g, node')
      else some (F.1.map rank, F.2.1, F.2.2)) = if i₀.val ∈ F.1 then none else some (φ F) := fun F => by
    by_cases h₁ : i₀.val ∈ F.1 <;> by_cases h₂ : ki.val ∈ F.1 <;> simp [h₁, h₂, hφ]
  -- the match of one face
  have hmatch : ∀ (F : List ℕ × List (List RItem) × ℕ) (hF : F ∈ r.faces) (hd : i₀.val ∉ F.1)
      (L : List Dt) (R : List ℕ → ℂ) (rd : List SymPlGH.Decision.Even.Open.Item),
      FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F L R rd →
      (∀ x, x ∈ L ↔ (e x).val ∈ F.1) := fun F _ _ L R rd hf x => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    rw [hds, List.mem_rotate, dartsOf_mem_iff]
  have hDL : ∀ F ∈ r.faces, i₀.val ∉ F.1 → (dartsOf e' (F.1.map rank)).map fl = dartsOf e F.1 := fun F hF hd =>
    dartsOf_rank e e' fl rank hrank keep hkeep F.1 (hdarts F hF hd)
  have hFlt : ∀ F ∈ r.faces, i₀.val ∉ F.1 → ∀ i ∈ F.1, i < r.graph.count := fun F hF hd i hi =>
    (hdarts F hF hd i hi).1
  -- the outer face
  have hd₀ : i₀.val ∉ outer.1 := hdout outer inner hrf
  have hout_mem : outer ∈ r.faces := by rw [hrf]; exact List.mem_cons_self
  have hp' : (c.lpNext Kt move).strip.pieces = [.face (pullList fl ds₀)] := by
    show c.pieces.map (Piece.pullTo fl) = _
    rw [hp₀]
    rfl
  -- the inner faces
  set p : List ℕ × List (List RItem) × ℕ → Bool := fun F => !decide (i₀.val ∈ F.1)
  set q : WRec Dt → Bool := fun w => !decide (pl.d ∈ w.ds)
  have hpq : ∀ F w, FaceMatch K r nm e c.strip.frame.dc.entry c.strip.ltr F w.ds w.R
      (c.strip.frame.dc.reading w.ds) → p F = q w := fun F w hf => by
    obtain ⟨-, j, t, hds, -⟩ := hf
    simp only [p, q, hds, List.mem_rotate, dartsOf_mem_iff, i₀]
  have hfil := forall₂_filter' hwf fun F w h => hpq F w h
  have hwq : (c.strip.whites).filter q = pl.restW := by
    show c.whites.filter q = _
    rw [dat.whites, List.filter_cons, if_neg (by simp [q, OState.lpR₂])]
    exact List.filter_eq_self.mpr fun w hw => by simpa [q] using LeafData.d_not_rest dat inv hw
  have hwp' : (ws.filter q).Perm pl.restW := hwq ▸ hwp.filter q
  set newW : WRec Dt → WRec (move.cut c.C).Dart := fun w => ⟨pullList fl w.ds,
    if c.lpKi pl ∈ w.ds then c.lpCompose pl Kt (itemLegs (c.deco.reading w.ds))
      (itemLegs ((c.lpDeco pl).reading w.ds)) w.R else w.R⟩ with hnewW
  have hwhites' : (c.lpNext Kt move).strip.whites = pl.restW.map newW := by
    show (c.lpWhitesD pl Kt).map (fun w => (⟨pullList fl w.ds, w.R⟩ : WRec _)) = _
    unfold OState.lpWhitesD
    rw [List.map_map]
    rfl
  have hinner : r'.faces = φ outer :: (inner.filter p).map φ := by
    rw [hfaces, hrf, List.filterMap_cons]
    simp only [hfm, if_neg hd₀]
    congr 1
    exact filterMap_ite_none (fun F : List ℕ × List (List RItem) × ℕ => i₀.val ∈ F.1) φ inner
  refine ⟨φ outer, (inner.filter p).map φ, hinner, ⟨pullList fl ds₀, hp', ?_⟩,
    (ws.filter q).map newW, by rw [hwhites']; exact hwp'.map newW, ?_⟩
  · -- the outer face
    have hLo : ds₀ ∈ pl.restW.map (·.ds) ++ facePieces c.pieces :=
      List.mem_append_right _ (by rw [hp₀]; exact List.mem_singleton_self _)
    have hkL := hmatch outer hout_mem hd₀ ds₀ _ _ hfo (c.lpKi pl)
    by_cases hk : ki.val ∈ outer.1
    · have hkw : c.lpKi pl ∈ ds₀ := hkL.2 hk
      simp only [hφ, if_pos hk]
      exact wlp_beyond_outer inv dat move e e' hdim hp₀ hkw outer.1 outer.2.1 outer.2.2 node' hfo
        (hFlt outer hout_mem hd₀) rank (hDL outer hout_mem hd₀) hk (hXl outer hout_mem) f g
        (hoff outer hout_mem hk _ _ _ hfo hLo) (hon outer hout_mem hk _ _ _ hfo hLo) (hnd outer hout_mem hk _ _ _ hfo hLo)
        Wt hWt E hE
        (hcont outer hout_mem hk)
    · have hkw : c.lpKi pl ∉ ds₀ := fun h => hk (hkL.1 h)
      simp only [hφ, if_neg hk]
      obtain ⟨hl, hc⟩ := hun outer hout_mem hd₀ hk _ _ _ hfo hLo
      exact wlp_untouched_outer inv dat move e e' rank hrank keep hkeep hp₀ hkw hfo (hdarts outer hout_mem hd₀) hl hc
  · -- the inner faces
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_mem₂ hfil fun F w hF hw hfw => ?_
    have hFin : F ∈ inner := (List.mem_filter.mp hF).1
    have hFm : F ∈ r.faces := by rw [hrf]; exact List.mem_cons_of_mem _ hFin
    have hd : i₀.val ∉ F.1 := by simpa [p] using (List.mem_filter.mp hF).2
    have hwr : w ∈ pl.restW := hwp'.subset hw
    have hwc : w ∈ c.whites := by rw [dat.whites]; exact List.mem_cons_of_mem _ hwr
    have hLw : w.ds ∈ pl.restW.map (·.ds) ++ facePieces c.pieces := List.mem_append_left _ (List.mem_map_of_mem hwr)
    have hkL := hmatch F hFm hd w.ds _ _ hfw (c.lpKi pl)
    by_cases hk : ki.val ∈ F.1
    · have hkw : c.lpKi pl ∈ w.ds := hkL.2 hk
      simp only [hφ, if_pos hk, hnewW, if_pos hkw]
      exact wlp_beyond_face inv dat move e e' hdim w hwc hkw F.1 F.2.1 F.2.2 node' hfw (hFlt F hFm hd) rank
        (hDL F hFm hd) hk (hXl F hFm) f g (hoff F hFm hk _ _ _ hfw hLw) (hon F hFm hk _ _ _ hfw hLw)
        (hnd F hFm hk _ _ _ hfw hLw) Wt hWt E hE
        (hcont F hFm hk)
    · have hkw : c.lpKi pl ∉ w.ds := fun h => hk (hkL.1 h)
      simp only [hφ, if_neg hk, hnewW, if_neg hkw]
      obtain ⟨hl, hc⟩ := hun F hFm hd hk _ _ _ hfw hLw
      exact wlp_untouched_face inv move e e' rank hrank keep hkeep
        (List.mem_append_left _ (List.mem_map_of_mem hwc)) hkw hfw (hdarts F hFm hd) hl hc

end Faces

end SymPlGH.Paper.Section14Record
