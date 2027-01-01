module

public import SymPlGH.Paper.Section14RecordMoveWLPBeyond
public import SymPlGH.Paper.Section14RecordMoveWLPBeyondValue

/-!
# The face beyond the leg of `P_z` after the move at an unshaded doubled leaf (Lemma 14.11)

When the face beyond the leg of `P_z` is an inner white face, after the move it is matched by the face of the record
with the new entries and the new content (`wlp_beyond_face`): its darts survive, numbered by rank; its reading after
the move is the reading of its entries; and its map (the old map read through the term, `OState.lpCompose`) at the
rotated index lists is the content of the record, the sum over the indices `w` of the second sides of the stack of
the emitted vector at the new legs and `w` times the old content at `w` read backwards.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Source.Permutation
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The reading of a changed list of entries -/

/-- **A list of entries changed at one position** reads, against the order of the entries, the old reading with the
block `s` of the changed entry replaced by `s'`. -/
theorem flatten_reverse_split {α β : Type} (φ : α → List β) (φ' : α → List β) (X X' : List α) (i : ℕ)
    (hi : i < X.length) (hl : X'.length = X.length)
    (hoff : ∀ (k : ℕ) (h : k < X.length) (h' : k < X'.length), k ≠ i → φ' X'[k] = φ X[k])
    (A s B s' : List β) (h₁ : φ X[i] = A ++ s ++ B) (h₂ : φ' (X'[i]'(by omega)) = A ++ s' ++ B) :
    ∃ Pre Suf, Pre = ((X.drop (i + 1)).map φ).reverse.flatten ++ A ∧
      (X.reverse.map φ).flatten = Pre ++ s ++ Suf ∧ (X'.reverse.map φ').flatten = Pre ++ s' ++ Suf := by
  have hdrop : (X'.drop (i + 1)).map φ' = (X.drop (i + 1)).map φ := by
    refine List.ext_getElem (by simp [hl]) fun k h₁' h₂' => ?_
    simp only [List.getElem_map, List.getElem_drop]
    exact hoff _ (by simp at h₂'; omega) (by simp at h₁'; omega) (by omega)
  have htake : (X'.take i).map φ' = (X.take i).map φ := by
    refine List.ext_getElem (by simp [hl]) fun k h₁' h₂' => ?_
    simp only [List.getElem_map, List.getElem_take]
    exact hoff _ (by simp at h₂'; omega) (by simp at h₁'; omega) (by simp at h₂'; omega)
  have split : ∀ (Y : List α) (hY : i < Y.length), Y = Y.take i ++ Y[i] :: Y.drop (i + 1) := fun Y hY => by
    conv_lhs => rw [← List.take_append_drop i Y]
    rw [List.drop_eq_getElem_cons hY]
  refine ⟨((X.drop (i + 1)).map φ).reverse.flatten ++ A, B ++ ((X.take i).map φ).reverse.flatten, rfl, ?_, ?_⟩
  · conv_lhs => rw [split X hi]
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, h₁, List.map_reverse]
    simp only [List.append_assoc]
  · conv_lhs => rw [split X' (by omega)]
    simp only [List.reverse_append, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, h₂, List.map_reverse, hdrop,
      htake]
    simp only [List.append_assoc]

/-- A list whose rotation lists a cycle lists the cycle. -/
theorem IsCycleList.of_rotate {D : Type} {p : Equiv.Perm D} {l : List D} {j : ℕ} (h : IsCycleList p (l.rotate j)) :
    IsCycleList p l := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · exact absurd (List.length_eq_zero_iff.mp (by simpa using h0) ▸ h.ne_nil) (by simp)
  have h₂ := h.rotate (l.length - j % l.length)
  rw [List.rotate_rotate, ← List.rotate_mod] at h₂
  have hm : (j + (l.length - j % l.length)) % l.length = 0 := by
    have hlt := Nat.mod_lt j h0
    have e : j + (l.length - j % l.length) = l.length * (j / l.length + 1) := by
      have := Nat.div_add_mod j l.length
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [e, Nat.mul_mod_right]
  rwa [hm, List.rotate_zero] at h₂

/-! ## The face beyond -/

section Beyond

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

/-- The reading of the stripped state after the move, at the original addresses. -/
theorem lp_strip_reading (L : List (move.cut c.C).Dart) :
    (c.lpNext Kt move).strip.frame.dc.reading L = ((c.lpDeco pl).reading (L.map (move.cut c.C).flag)).filter notMark := by
  show (((c.lpNext Kt move).deco).stripSeg).reading L = _
  rw [Deco.stripSeg_reading]
  congr 1
  exact c.onCut_reading (move.cut c.C) (c.lpData Kt move) rfl L

include inv dat in
/-- **The inner face beyond the leg of `P_z` after the move.** For the inner white face `w` of the state holding
`P_i`, matched by the face `Y` of the record (darts `F`, entries `X`, content node `node`), the face of the record
after the move (darts numbered by rank, entries changed as in `wlp_beyond_entries`, content node `node'`) matches the
face of the state after the move, when the content `node'` is the sum over the indices `w` of the second sides of the
stack of the emitted vector `E` at the new legs and `w` times the old content at `w` read backwards. -/
theorem wlp_beyond_face {K : RecordKit} {r r' : Record} {nm nm' : Naming} {m m' : ℕ} (e : Dt ≃ Fin m)
    (e' : (move.cut c.C).Dart ≃ Fin m') (hdim : K.A.dim = Kt.dim)
    (w : WRec Dt) (hw : w ∈ c.whites) (hkw : c.lpKi pl ∈ w.ds)
    (F : List ℕ) (X : List (List RItem)) (node node' : ℕ)
    (hf : FaceMatch K r nm e c.strip.frame.dc.entry c.ltr (F, X, node) w.ds w.R (c.strip.frame.dc.reading w.ds))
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
      (pullList (move.cut c.C).flag w.ds)
      (c.lpCompose pl Kt (itemLegs (c.deco.reading w.ds)) (itemLegs ((c.lpDeco pl).reading w.ds)) w.R)
      ((c.lpNext Kt move).strip.frame.dc.reading (pullList (move.cut c.C).flag w.ds)) := by
  obtain ⟨hent, j, t, hds, hrd, hR⟩ := hf
  set DL := dartsOf e F
  set DL' := dartsOf e' (F.map rank)
  set fl := (move.cut c.C).flag
  set i := F.idxOf (e (c.lpKi pl)).val
  have hwL : w.ds ∈ c.whites.map (·.ds) ++ facePieces c.pieces := List.mem_append_left _ (List.mem_map_of_mem hw)
  obtain ⟨cyc, -⟩ := inv.white_face hwL
  have hcyc : IsCycleList (facePerm c.S) DL := IsCycleList.of_rotate (hds ▸ cyc)
  -- the entries
  have hent' := wlp_beyond_entries inv dat move e e' F hF rank hDL hcyc hki X r.program r'.program nm nm' hent f g
    hoff hon
  have hlenX : i < X.length := by rw [hXl]; exact List.idxOf_lt_length_iff.mpr hki
  -- the darts
  have hds' : pullList fl w.ds = DL'.rotate j := by
    rw [hds, ← hDL, ← List.map_rotate, pullList_map]
  -- the readings
  set X' := (X.map f).modify i g with hX'
  have hmapE := forall₂_map_eq hent'
  obtain ⟨t', ht'⟩ := Deco.reading_rotate_entries (c.lpNext Kt move).strip.frame.dc DL' _ hmapE j
  have hrd' : (c.lpNext Kt move).strip.frame.dc.reading (pullList fl w.ds) =
      ((readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))).map Sum.inl).rotate t' := by
    rw [hds', ht', Record.faceReading, readingLegs_flatten]
    congr 1
    simp [List.map_flatten, List.map_reverse, Function.comp_def]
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
  refine ⟨hent', j, t', hds', hrd', fun l hl => ?_⟩
  -- the map at the rotated index lists
  have hnew : itemLegs ((c.lpDeco pl).reading w.ds) = (Pre ++ pl.y' ++ pl.n ++ Suf).rotate t' := by
    have h₀ := congrArg itemLegs hrd'
    rw [lp_strip_reading move, itemLegs_filter_notMark, hds', List.map_rotate, hDL, ← hds, hNL', ← List.map_rotate,
      itemLegs_map_inl] at h₀
    rw [h₀]
    simp only [List.append_assoc]
  have hold : itemLegs (c.deco.reading w.ds) = (Pre ++ stackSecond pl.ps ++ Suf).rotate t := by
    have h₀ := congrArg itemLegs hrd
    rw [show c.strip.frame.dc.reading w.ds = (c.deco.reading w.ds).filter notMark from
      Deco.stripSeg_reading c.deco w.ds, itemLegs_filter_notMark, hOL', ← List.map_rotate, itemLegs_map_inl] at h₀
    exact h₀
  have hnd' := hnd Pre Suf hOL'
  have hR' : ∀ ℓ : ℕ → ℕ, c.lpCompose pl Kt (itemLegs (c.deco.reading w.ds)) (itemLegs ((c.lpDeco pl).reading w.ds))
      w.R (((Pre ++ pl.y' ++ pl.n ++ Suf).rotate t').map ℓ) =
      sumVars (fun m => Kt.dim (c.ltr m).1) (stackSecond pl.ps) (fun ℓ₁ => pl.c *
        pl.L (((stackSecond pl.ps).map ℓ₁).reverse ++ pl.y'.map ℓ₁) (pl.n.map ℓ₁) *
        w.R (((Pre ++ stackSecond pl.ps ++ Suf).rotate t).map ℓ₁)) ℓ := by
    intro ℓ
    rw [← hnew, OState.lpCompose_apply c pl Kt _ _ w.R ℓ (fun m hm => ?_) (fun m hm => ?_), hold]
    · rw [hold, List.mem_rotate] at hm
      rw [hnew, List.mem_rotate]
      simp only [List.mem_append] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exact .inr (.inl (.inl (.inl hm)))
      · exact .inl hm
      · exact .inr (.inr hm)
    · rw [hnew, List.mem_rotate]
      simp only [List.mem_append] at hm ⊢
      rcases hm with hm | hm
      · exact .inl (.inl (.inr hm))
      · exact .inl (.inr hm)
  have hRo : ∀ l, Valid Kt.dim ((Pre ++ stackSecond pl.ps ++ Suf).map c.ltr) l →
      w.R (l.rotate t) = contentMap K r node l := fun l hl => by
    rw [← hdim] at hl
    exact hR l (by rw [hOL']; exact hl)
  have hl' : Valid Kt.dim ((Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr) l := by
    rw [← hdim]
    have : (readingLegs r'.program nm' (Record.faceReading (F.map rank, X', node'))).map
        (c.lpNext Kt move).strip.ltr = (Pre ++ pl.y' ++ pl.n ++ Suf).map c.ltr := by
      rw [hNL']; simp only [List.append_assoc]; rfl
    rw [← this]; exact hl
  have hnd'' : (Pre ++ stackSecond pl.ps ++ Suf ++ pl.y' ++ pl.n).Nodup := hnd'
  rw [beyond_content Kt.dim c.ltr Pre (stackSecond pl.ps) Suf pl.y' pl.n hnd'' Wt hWt w.R (contentMap K r node) t
    hRo E pl.c pl.L hE _ t' hR' l hl', hcont Pre Suf hPre hOL' hNL' l hl']

end Beyond

end SymPlGH.Paper.Section14Record
