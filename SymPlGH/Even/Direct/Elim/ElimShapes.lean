module

public import SymPlGH.Even.Direct.CopyShapes
public import SymPlGH.Even.Direct.Compile.CompileCutCaps
public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts

/-!
# The compiled expression of a drawing over two word programs of one shape

Lemma 14.23 (the planar elimination of the drawing), Lemmas 14.34 and 14.37.

The elimination of a drawing chooses its steps by the rows of its nodes only (`fuseSplit`, `capSplit`), and its
rotations, fusions and caps add identities, cups and caps at the ports of the rows. So over two word programs with the
same words at the ribbons of the rows and the same word at the empty address, two lists of nodes with the same rows and
expressions of one shape stay so along the elimination (`sameShape_elimStep`, `sameShape_eliminate`), and so do their
tensor products (`sameShape_closeNodes_eliminate`). The compiled caps of a word at corresponding cuts
(`sameShape_cutCap`), the translations of a recipe with them (`sameShape_translateRecipeCut`), the expressions of a node
with compiled caps (`sameShape_nodeExprC`) and the readers of the strand starts read at the same ends
(`sameShape_withReads`) are of one shape as well.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Elim

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram} {addr addr' : ℕ → ℕ} {e0 e0' : ℕ}
  {good : ℕ → Prop}

/-- Ports of ribbons with the same words read the same port words. -/
theorem portWordAt_portAt_eq (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e)) {q : ℕ × Bool}
    (hq : good q.1) : portWordAt ws (portAt addr q) = portWordAt ws' (portAt addr' q) :=
  portWordAt_eq_of_word (hw q.1 hq) q.2

/-- **The identities of a row are of one shape** over programs with the same words at its ribbons. -/
theorem sameShape_idRow (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, good q.1) →
      SameShape (S := S) ws ws' (idRow e0 addr row) (idRow e0' addr' row)
  | [], _ => sameShape_identity (portWordAt_eq_of_word h0 false)
  | q :: row, h => SameShape.tensor (sameShape_identity (portWordAt_portAt_eq hw (h q List.mem_cons_self)))
      (sameShape_idRow hw h0 row fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))

/-- **A rotation by one port keeps one shape.** -/
theorem sameShape_rotNode (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') {p : ℕ × Bool} (hp : good p.1) {row : List (ℕ × Bool)}
    (hrow : ∀ q ∈ row, good q.1) {c c' : CExpr S} (hc : SameShape ws ws' c c') :
    SameShape ws ws' (rotNode e0 addr p row c) (rotNode e0' addr' p row c') := by
  have hP : portWordAt ws (addr p.1, p.2) = portWordAt ws' (addr' p.1, p.2) := portWordAt_eq_of_word (hw p.1 hp) _
  have hQ : portWordAt ws (addr p.1, !p.2) = portWordAt ws' (addr' p.1, !p.2) :=
    portWordAt_eq_of_word (hw p.1 hp) _
  unfold rotNode rotateExpr portAt
  exact SameShape.comp (SameShape.comp (sameShape_cup hQ)
      (SameShape.tensor (SameShape.tensor (sameShape_identity hQ) hc) (sameShape_identity hP)))
    (SameShape.tensor (SameShape.tensor (sameShape_cap hP) (sameShape_idRow hw h0 row hrow)) (sameShape_identity hP))

/-- **A cap on the first ports keeps one shape.** -/
theorem sameShape_capNode (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') {p' : ℕ × Bool} (hp : good p'.1) {row : List (ℕ × Bool)}
    (hrow : ∀ q ∈ row, good q.1) {c c' : CExpr S} (hc : SameShape ws ws' c c') :
    SameShape ws ws' (capNode e0 addr p' row c) (capNode e0' addr' p' row c') := by
  unfold capNode
  exact SameShape.comp hc
    (SameShape.tensor (sameShape_cap (portWordAt_portAt_eq hw hp)) (sameShape_idRow hw h0 row hrow))

/-- **Rotations keep one shape.** -/
theorem sameShape_rotK (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') :
    ∀ (k : ℕ) (row : List (ℕ × Bool)) {c c' : CExpr S}, (∀ q ∈ row, good q.1) → SameShape ws ws' c c' →
      SameShape ws ws' (rotK e0 addr k (row, c)).2 (rotK e0' addr' k (row, c')).2
  | 0, _, _, _, _, hc => hc
  | _ + 1, [], _, _, _, hc => hc
  | k + 1, p :: row, c, c', h, hc => by
      show SameShape ws ws' (rotK e0 addr k (row ++ [p], rotNode e0 addr p row c)).2
        (rotK e0' addr' k (row ++ [p], rotNode e0' addr' p row c')).2
      refine sameShape_rotK hw h0 k (row ++ [p]) (fun q hq => ?_)
        (sameShape_rotNode hw h0 (h p List.mem_cons_self) (fun q hq => h q (List.mem_cons_of_mem _ hq)) hc)
      rcases List.mem_append.mp hq with hq | hq
      · exact h q (List.mem_cons_of_mem _ hq)
      · rw [List.mem_singleton.mp hq]
        exact h p List.mem_cons_self

/-- **A fusion keeps one shape**: the same row, at ribbons of `good`, and expressions of one shape. -/
theorem sameShape_fuseNodes (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') {e : ℕ} (he : good e) (b : Bool) {row row' : List (ℕ × Bool)}
    {c c' d d' : CExpr S} (hr : ∀ q ∈ row, good q.1) (hr' : ∀ q ∈ row', good q.1) (hc : SameShape ws ws' c c')
    (hd : SameShape ws ws' d d') :
    (fuseNodes e0 addr e b (row, c) (row', d)).1 = (fuseNodes e0' addr' e b (row, c') (row', d')).1 ∧
      (∀ q ∈ (fuseNodes e0 addr e b (row, c) (row', d)).1, good q.1) ∧
      SameShape ws ws' (fuseNodes e0 addr e b (row, c) (row', d)).2
        (fuseNodes e0' addr' e b (row, c') (row', d')).2 := by
  have hR : ∀ q ∈ row.rotate (row.idxOf (e, b) + 1) ++ row'.rotate (row'.idxOf (e, !b)), good q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hr q (List.mem_rotate.mp hq)
    · exact hr' q (List.mem_rotate.mp hq)
  have hg : ∀ q ∈ ((row.rotate (row.idxOf (e, b) + 1) ++ row'.rotate (row'.idxOf (e, !b))).rotate
      ((row.rotate (row.idxOf (e, b) + 1)).length - 1)).drop 2, good q.1 :=
    fun q hq => hR q (List.mem_rotate.mp (List.mem_of_mem_drop hq))
  refine ⟨?_, ?_, ?_⟩
  · simp only [fuseNodes, rotK_fst]
  · simp only [fuseNodes, rotK_fst]
    exact hg
  · simp only [fuseNodes, rotK_fst]
    exact sameShape_capNode hw h0 he hg (sameShape_rotK hw h0 _ _ hR
      (SameShape.tensor (sameShape_rotK hw h0 _ row hr hc) (sameShape_rotK hw h0 _ row' hr' hd)))

/-- **A cap of a loop keeps one shape.** -/
theorem sameShape_capLoop (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') {e : ℕ} (he : good e) (b : Bool) {row : List (ℕ × Bool)} {c c' : CExpr S}
    (hr : ∀ q ∈ row, good q.1) (hc : SameShape ws ws' c c') :
    (capLoop e0 addr e b (row, c)).1 = (capLoop e0' addr' e b (row, c')).1 ∧
      (∀ q ∈ (capLoop e0 addr e b (row, c)).1, good q.1) ∧
      SameShape ws ws' (capLoop e0 addr e b (row, c)).2 (capLoop e0' addr' e b (row, c')).2 := by
  have hg : ∀ q ∈ (row.rotate (row.idxOf (e, b))).drop 2, good q.1 :=
    fun q hq => hr q (List.mem_rotate.mp (List.mem_of_mem_drop hq))
  refine ⟨?_, ?_, ?_⟩
  · simp only [capLoop, rotK_fst]
  · simp only [capLoop, rotK_fst]
    exact hg
  · simp only [capLoop, rotK_fst]
    exact sameShape_capNode hw h0 he hg (sameShape_rotK hw h0 _ row hr hc)

/-- A node of two lists side by side, with its row at ribbons of `good` and its two expressions of one shape. -/
def PairShape (good : ℕ → Prop) (ws ws' : WordProgram) (z : List (ℕ × Bool) × (CExpr S × CExpr S)) : Prop :=
  (∀ q ∈ z.1, good q.1) ∧ SameShape ws ws' z.2.1 z.2.2

/-- **A step of the elimination keeps one shape**: on two lists of nodes with the same rows it takes the same step. -/
theorem sameShape_elimStep (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') (P : List (List (ℕ × Bool) × (CExpr S × CExpr S)))
    (hP : ∀ z ∈ P, PairShape good ws ws' z) :
    ∃ P' : List (List (ℕ × Bool) × (CExpr S × CExpr S)), (∀ z ∈ P', PairShape good ws ws' z) ∧
      elimStep e0 addr (P.map (mapSnd Prod.fst)) = P'.map (mapSnd Prod.fst) ∧
      elimStep e0' addr' (P.map (mapSnd Prod.snd)) = P'.map (mapSnd Prod.snd) := by
  rcases hf : fuseSplit P with _ | ⟨p, x, y, rest⟩
  · rcases hcs : capSplit P with _ | ⟨p, x, rest⟩
    · refine ⟨P, hP, ?_, ?_⟩
      · unfold elimStep
        rw [fuseSplit_mapSnd, hf, capSplit_mapSnd, hcs]
        rfl
      · unfold elimStep
        rw [fuseSplit_mapSnd, hf, capSplit_mapSnd, hcs]
        rfl
    · obtain ⟨hperm, hpx, -⟩ := capSplit_spec hcs
      have hx := hP x (hperm.mem_iff.mpr List.mem_cons_self)
      have hrest : ∀ z ∈ rest, PairShape good ws ws' z := fun z hz =>
        hP z (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hz))
      obtain ⟨h1, hg, hs⟩ := sameShape_capLoop hw h0 (e0 := e0) (e0' := e0') (addr := addr) (addr' := addr')
        (hx.1 p hpx) p.2 hx.1 hx.2
      refine ⟨((capLoop e0 addr p.1 p.2 (x.1, x.2.1)).1, (capLoop e0 addr p.1 p.2 (x.1, x.2.1)).2,
        (capLoop e0' addr' p.1 p.2 (x.1, x.2.2)).2) :: rest, ?_, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hg, hs⟩
        · exact hrest z hz
      · unfold elimStep
        rw [fuseSplit_mapSnd, hf, capSplit_mapSnd, hcs]
        rfl
      · unfold elimStep
        rw [fuseSplit_mapSnd, hf, capSplit_mapSnd, hcs]
        show capLoop e0' addr' p.1 p.2 (x.1, x.2.2) :: rest.map (mapSnd Prod.snd) =
          ((capLoop e0 addr p.1 p.2 (x.1, x.2.1)).1, (capLoop e0' addr' p.1 p.2 (x.1, x.2.2)).2) ::
            rest.map (mapSnd Prod.snd)
        rw [h1]
  · obtain ⟨hperm, hpx, -⟩ := fuseSplit_spec hf
    have hx := hP x (hperm.mem_iff.mpr List.mem_cons_self)
    have hy := hP y (hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
    have hrest : ∀ z ∈ rest, PairShape good ws ws' z := fun z hz =>
      hP z (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
    obtain ⟨h1, hg, hs⟩ := sameShape_fuseNodes hw h0 (e0 := e0) (e0' := e0') (addr := addr) (addr' := addr')
      (hx.1 p hpx) p.2 hx.1 hy.1 hx.2 hy.2
    refine ⟨((fuseNodes e0 addr p.1 p.2 (x.1, x.2.1) (y.1, y.2.1)).1,
      (fuseNodes e0 addr p.1 p.2 (x.1, x.2.1) (y.1, y.2.1)).2,
      (fuseNodes e0' addr' p.1 p.2 (x.1, x.2.2) (y.1, y.2.2)).2) :: rest, ?_, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hg, hs⟩
      · exact hrest z hz
    · unfold elimStep
      rw [fuseSplit_mapSnd, hf]
      rfl
    · unfold elimStep
      rw [fuseSplit_mapSnd, hf]
      show fuseNodes e0' addr' p.1 p.2 (x.1, x.2.2) (y.1, y.2.2) :: rest.map (mapSnd Prod.snd) =
        ((fuseNodes e0 addr p.1 p.2 (x.1, x.2.1) (y.1, y.2.1)).1,
          (fuseNodes e0' addr' p.1 p.2 (x.1, x.2.2) (y.1, y.2.2)).2) :: rest.map (mapSnd Prod.snd)
      rw [h1]

/-- **The elimination keeps one shape.** -/
theorem sameShape_eliminate (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') :
    ∀ (k : ℕ) (P : List (List (ℕ × Bool) × (CExpr S × CExpr S))), (∀ z ∈ P, PairShape good ws ws' z) →
      ∃ P' : List (List (ℕ × Bool) × (CExpr S × CExpr S)), (∀ z ∈ P', PairShape good ws ws' z) ∧
        eliminate e0 addr k (P.map (mapSnd Prod.fst)) = P'.map (mapSnd Prod.fst) ∧
        eliminate e0' addr' k (P.map (mapSnd Prod.snd)) = P'.map (mapSnd Prod.snd)
  | 0, P, hP => ⟨P, hP, rfl, rfl⟩
  | k + 1, P, hP => by
      obtain ⟨P₁, hP₁, e₁, e₁'⟩ := sameShape_elimStep hw h0 P hP
      obtain ⟨P₂, hP₂, e₂, e₂'⟩ := sameShape_eliminate hw h0 k P₁ hP₁
      exact ⟨P₂, hP₂, by rw [eliminate, e₁, e₂], by rw [eliminate, e₁', e₂']⟩

/-- **The tensor products of two lists of nodes of one shape are of one shape.** -/
theorem sameShape_closeNodes (h0 : ws.word e0 = ws'.word e0') :
    ∀ P : List (List (ℕ × Bool) × (CExpr S × CExpr S)), (∀ z ∈ P, SameShape ws ws' z.2.1 z.2.2) →
      SameShape ws ws' (closeNodes e0 (P.map (mapSnd Prod.fst))) (closeNodes e0' (P.map (mapSnd Prod.snd)))
  | [], _ => sameShape_identity (portWordAt_eq_of_word h0 false)
  | z :: P, h => SameShape.tensor (h z List.mem_cons_self)
      (sameShape_closeNodes h0 P fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))

/-- **The eliminations of a drawing read through expressions of one shape are of one shape** (Section 14), over two
word programs with the same words at the ribbons of its rows and the same word at the empty address. -/
theorem sameShape_closeNodes_eliminate (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') (k : ℕ) (m : Macro) {f f' : MacroVertex → CExpr S}
    (hg : ∀ v ∈ m.2.2, ∀ q ∈ v.2, good q.1) (hf : ∀ v ∈ m.2.2, SameShape ws ws' (f v) (f' v)) :
    SameShape ws ws' (closeNodes e0 (eliminate e0 addr k (drawingNodes m f)))
      (closeNodes e0' (eliminate e0' addr' k (drawingNodes m f'))) := by
  have e1 : drawingNodes m f = (m.2.2.map fun v => (v.2, (f v, f' v))).map (mapSnd Prod.fst) := by
    simp only [drawingNodes, List.map_map]
    rfl
  have e2 : drawingNodes m f' = (m.2.2.map fun v => (v.2, (f v, f' v))).map (mapSnd Prod.snd) := by
    simp only [drawingNodes, List.map_map]
    rfl
  obtain ⟨P', hP', h1, h2⟩ := sameShape_eliminate hw h0 k (m.2.2.map fun v => (v.2, (f v, f' v))) (by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact ⟨hg v hv, hf v hv⟩)
  rw [e1, e2, h1, h2]
  exact sameShape_closeNodes h0 P' fun z hz => (hP' z hz).2

end Elim

section Caps

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram}

/-- **The compiled caps of two words with the same word at corresponding cuts are of one shape**: the cuts have the
same words at their prefixes, letters and suffixes, and their readers read the same letters. -/
theorem sameShape_cutCap {letter letter' : ℕ × Bool → Fin n} {A A' : ℕ} (hA : ws.word A = ws'.word A') :
    ∀ {ts ts' : List (ℕ × ℕ × ℕ)}, List.Forall₂ (fun t t' => ws.word t.1 = ws'.word t'.1 ∧
        ws.word t.2.1 = ws'.word t'.2.1 ∧ ws.word t.2.2 = ws'.word t'.2.2 ∧
        letter (t.2.1, false) = letter' (t'.2.1, false)) ts ts' →
      SameShape (S := S) ws ws' (cutCap letter A ts) (cutCap letter' A' ts') := by
  intro ts ts' h
  induction h with
  | nil => exact sameShape_cap (portWordAt_eq_of_word hA false)
  | @cons t t' ts ts' ht _ ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ht
      simp only [cutCap, cutLayer, readPiece]
      exact SameShape.comp (SameShape.tensor (sameShape_identity (portWordAt_eq_of_word hA true))
        (SameShape.tensor (sameShape_identity (portWordAt_eq_of_word h1 false))
          (SameShape.tensor (SameShape.comp (sameShape_identity (portWordAt_eq_of_word h2 false))
            ⟨by simp only [CExpr.eraseAddr, h4], rfl⟩) (sameShape_identity (portWordAt_eq_of_word h3 false))))) ih

/-- **The translations of a recipe with compiled caps at two address maps are of one shape** when its coupons and its
compiled caps are, and its words at the two maps are equal. -/
theorem sameShape_translateRecipeCut {ra ra' : ℕ → ℕ} {cp cp' : ℕ → ℕ → ℕ → CExpr S}
    {capOf capOf' : ℕ → CExpr S} :
    ∀ r : SymPlGH.Record.Direct.Expr,
      (∀ c ∈ recipeTriples r, SameShape ws ws' (cp c.1 (ra c.2.1) (ra c.2.2)) (cp' c.1 (ra' c.2.1) (ra' c.2.2))) →
      (∀ w ∈ r.addresses, ws'.word (ra' w) = ws.word (ra w)) →
      (∀ w ∈ Expr.capAddrs r, SameShape ws ws' (capOf w) (capOf' w)) →
        SameShape ws ws' (translateRecipeCut ra cp capOf r) (translateRecipeCut ra' cp' capOf' r)
  | .coupon l s t, hc, _, _ => hc (l, s, t) (by simp [recipeTriples])
  | .identity w, _, hw, _ => sameShape_identity_word (hw w (by simp [Expr.addresses]))
  | .cup w, _, hw, _ => sameShape_cup (portWordAt_eq_of_word (hw w (by simp [Expr.addresses])).symm false)
  | .cap w, _, _, hk => hk w (by simp [Expr.capAddrs])
  | .comp f g, hc, hw, hk => SameShape.comp
      (sameShape_translateRecipeCut f (fun c h => hc c (by simp [recipeTriples, h]))
        (fun w h => hw w (by simp [Expr.addresses, h])) fun w h => hk w (by simp [Expr.capAddrs, h]))
      (sameShape_translateRecipeCut g (fun c h => hc c (by simp [recipeTriples, h]))
        (fun w h => hw w (by simp [Expr.addresses, h])) fun w h => hk w (by simp [Expr.capAddrs, h]))
  | .tensor f g, hc, hw, hk => SameShape.tensor
      (sameShape_translateRecipeCut f (fun c h => hc c (by simp [recipeTriples, h]))
        (fun w h => hw w (by simp [Expr.addresses, h])) fun w h => hk w (by simp [Expr.capAddrs, h]))
      (sameShape_translateRecipeCut g (fun c h => hc c (by simp [recipeTriples, h]))
        (fun w h => hw w (by simp [Expr.addresses, h])) fun w h => hk w (by simp [Expr.capAddrs, h]))

/-- **The expression of a node with compiled caps over two programs is of one shape** when its ports read the same
row words, a coupon node of list other than `1` without an occurrence reads the same word at the empty address, the
recipe words of an owner are copies within the two programs, and its compiled caps are of one shape. -/
theorem sameShape_nodeExprC {K : Type} [Field K] [StarRing K] (NT : NodeTables S) (T : ReplayTable K)
    (ws₀ : WordProgram) {addr addr' ra ra' : ℕ → ℕ} {capOf capOf' : ℕ → CExpr S} (v : MacroVertex)
    (hrow : rowWord ws addr v.2 = rowWord ws' addr' v.2)
    (hcoupon : ∀ l, v.1 = .inl l → NT.listOne l = false ∧
      (NT.occNode l (rowWord ws addr v.2) = none → ws'.word 0 = ws.word 0))
    (hrec : ∀ r, v.1 = .inr r → ∀ w ∈ r.addresses,
      CopyRel ws ws' (ra w) (ra' w) ∧ ra w < ws.length ∧ ra' w < ws'.length)
    (hcap : ∀ r, v.1 = .inr r → ∀ w ∈ Expr.capAddrs r, SameShape ws ws' (capOf w) (capOf' w)) :
    SameShape ws ws' (nodeExprC NT T ws₀ ws addr ra capOf v) (nodeExprC NT T ws₀ ws' addr' ra' capOf' v) := by
  obtain ⟨vk, row⟩ := v
  cases vk with
  | inl l =>
      simp only [nodeExprC]
      exact sameShape_nodeExpr NT T ws₀ (.inl l, row) hrow hcoupon hrec
  | inr r =>
      simp only [nodeExprC]
      refine sameShape_translateRecipeCut r (fun c hc => ?_) (fun w hw => (hrec r rfl w hw).1.word) (hcap r rfl)
      obtain ⟨hcs, hct⟩ := recipeTriples_addresses r c hc
      obtain ⟨hs, hsl, hsl'⟩ := hrec r rfl _ hcs
      obtain ⟨ht, htl, htl'⟩ := hrec r rfl _ hct
      exact sameShape_couponExpr NT hs ht hsl hsl' htl htl'

end Caps

section Reads

variable {n : ℕ} {S : CouponSignature n} {ws ws' : WordProgram} {addr addr' : ℕ → ℕ} {e0 e0' : ℕ}
  {good : ℕ → Prop}

/-- **A read layer keeps one shape.** -/
theorem sameShape_readLayer (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') (q0 : ℕ × Bool) {piece piece' : CExpr S} (hp : SameShape ws ws' piece piece') :
    ∀ row : List (ℕ × Bool), (∀ q ∈ row, good q.1) →
      SameShape ws ws' (readLayer e0 addr q0 piece row) (readLayer e0' addr' q0 piece' row)
  | [], _ => sameShape_identity (portWordAt_eq_of_word h0 false)
  | q :: row, h => by
      refine SameShape.tensor ?_ (sameShape_readLayer hw h0 q0 hp row fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
      by_cases hq : q = q0
      · rw [ite_eq_left hq, ite_eq_left hq]
        exact hp
      · rw [ite_eq_right hq, ite_eq_right hq]
        exact sameShape_identity (portWordAt_portAt_eq hw (h q List.mem_cons_self))

/-- Two strand starts with their pieces read alike: the same start, read at the same end, the same words at its three
pieces, and the same letter read. -/
def ReadsAlike (ws ws' : WordProgram) (letter letter' : ℕ × Bool → Fin n) (endOf endOf' : ℕ → Bool)
    (st st' : StrandStart × (ℕ × ℕ × ℕ)) : Prop :=
  st.1 = st'.1 ∧ endOf st.2.2.1 = endOf' st'.2.2.1 ∧ ws.word st.2.1 = ws'.word st'.2.1 ∧
    ws.word st.2.2.1 = ws'.word st'.2.2.1 ∧ ws.word st.2.2.2 = ws'.word st'.2.2.2 ∧
    letter (st.2.2.1, endOf st.2.2.1) = letter' (st'.2.2.1, endOf' st'.2.2.1)

/-- Readers on ports of the same port words are of one shape. -/
theorem sameShape_readPiece {a : Fin n} {u u' : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)}
    (h1 : portWordAt ws u.1 = portWordAt ws' u'.1) (h2 : portWordAt ws u.2.1 = portWordAt ws' u'.2.1)
    (h3 : portWordAt ws u.2.2 = portWordAt ws' u'.2.2) :
    SameShape (S := S) ws ws' (readPiece a u) (readPiece a u') :=
  SameShape.tensor (sameShape_identity h1)
    (SameShape.tensor (SameShape.comp (sameShape_identity h2) ⟨rfl, rfl⟩) (sameShape_identity h3))

/-- **The readers of two strand starts read alike are of one shape.** -/
theorem sameShape_readPieceOf {letter letter' : ℕ × Bool → Fin n} {endOf endOf' : ℕ → Bool}
    {st st' : StrandStart × (ℕ × ℕ × ℕ)} (h : ReadsAlike ws ws' letter letter' endOf endOf' st st') :
    SameShape (S := S) ws ws' (readPieceOf letter endOf st) (readPieceOf letter' endOf' st') := by
  obtain ⟨-, he, h1, h2, h3, h4⟩ := h
  unfold readPieceOf
  rw [h4, he]
  cases endOf' st'.2.2.1
  · exact sameShape_readPiece (portWordAt_eq_of_word h1 false) (portWordAt_eq_of_word h2 false)
      (portWordAt_eq_of_word h3 false)
  · exact sameShape_readPiece (portWordAt_eq_of_word h3 true) (portWordAt_eq_of_word h2 true)
      (portWordAt_eq_of_word h1 true)

/-- **The reads of a node keep one shape** at strand starts read alike. -/
theorem sameShape_withReads (hw : ∀ e, good e → ws.word (addr e) = ws'.word (addr' e))
    (h0 : ws.word e0 = ws'.word e0') {letter letter' : ℕ × Bool → Fin n} {endOf endOf' : ℕ → Bool}
    {row : List (ℕ × Bool)} (hrow : ∀ q ∈ row, good q.1) :
    ∀ {pieces pieces' : List (StrandStart × (ℕ × ℕ × ℕ))},
      List.Forall₂ (ReadsAlike ws ws' letter letter' endOf endOf') pieces pieces' →
      ∀ {c c' : CExpr S}, SameShape ws ws' c c' →
        SameShape ws ws' (withReads letter endOf e0 addr row pieces c)
          (withReads letter' endOf' e0' addr' row pieces' c') := by
  intro pieces pieces' h
  induction h with
  | nil => exact fun hc => hc
  | @cons st st' rest rest' hst _ ih =>
      intro c c' hc
      have hport : readPort endOf st = readPort endOf' st' := by
        unfold readPort
        rw [hst.1, hst.2.1]
      have hcons : ∀ (L : ℕ × Bool → Fin n) (E : ℕ → Bool) (z : ℕ) (ad : ℕ → ℕ) (x : CExpr S),
          withReads L E z ad row (st :: rest) x = withReads L E z ad row rest (if readPort E st ∈ row then
            .comp x (readLayer z ad (readPort E st) (readPieceOf L E st) row) else x) := fun _ _ _ _ _ => rfl
      have hcons' : ∀ (L : ℕ × Bool → Fin n) (E : ℕ → Bool) (z : ℕ) (ad : ℕ → ℕ) (x : CExpr S),
          withReads L E z ad row (st' :: rest') x = withReads L E z ad row rest' (if readPort E st' ∈ row then
            .comp x (readLayer z ad (readPort E st') (readPieceOf L E st') row) else x) := fun _ _ _ _ _ => rfl
      rw [hcons, hcons']
      refine ih ?_
      rw [hport]
      by_cases hin : readPort endOf' st' ∈ row
      · rw [ite_eq_left hin, ite_eq_left hin]
        exact SameShape.comp hc (sameShape_readLayer hw h0 _ (sameShape_readPieceOf hst) row hrow)
      · rw [ite_eq_right hin, ite_eq_right hin]
        exact hc

end Reads

end SymPlGH.Record.Direct
