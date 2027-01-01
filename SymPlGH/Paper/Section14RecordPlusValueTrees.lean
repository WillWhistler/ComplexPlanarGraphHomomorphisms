module

public import SymPlGH.Paper.Section14RecordPlusValuePieces
public import SymPlGH.Paper.Section14RecordDenotes
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The local tensors and the trees of the expansion denote their values

The pieces at the legs of a local tensor are readers or identities, each the identity of its letter (`LegsRead`,
`legsRead_stdLeg`); so a local tensor with its readers denotes its coupon (`cden_wrapOcc`, `cden_occAt`). A listed
readout with its absorbed crossings denotes `readoutV` (`cden_readoutMap`), and the tree of a detached tree from its
root leg denotes `treeV` (`cden_treeMap`), when the program refers backwards and the tree to nodes of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Exist
open scoped BigOperators

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

/-- **The pieces at the legs are identities**: every piece at a leg on a listed letter denotes the identity of the
letter. -/
def LegsRead (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) : Prop :=
  ∀ i j o a, a ∈ Cat.letters → CDen (Cat.plusProgram ws) (leg i j o a) (NVal.idOn [a])

theorem legsRead_stdLeg (starts : ℕ → ℕ → ℕ → Bool) : LegsRead Cat ws (Cat.stdLeg ws starts) := by
  intro i j o a ha
  unfold PlusCatalogue.stdLeg
  split
  · exact cden_read a
  · have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.leafAddr ws a, false)
    simpa [portWordAt, Cat.word_leafAddr ws a ha] using this

theorem cden_readsAt (h : PieceHyps Cat ws dimE) {lg : ℕ → Letter → CExpr P.R.signature}
    (hl : ∀ o a, a ∈ Cat.letters → CDen (Cat.plusProgram ws) (lg o a) (NVal.idOn [a])) :
    ∀ (off : ℕ) (u : Word), Cat.Listed u → CDen (Cat.plusProgram ws) (Cat.readsAt ws lg off u) (NVal.idOn u)
  | _, [], _ => by
      have := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.emptyAddr ws, false)
      rwa [word_emptyPort] at this
  | off, a :: rest, hu => by
      rw [PlusCatalogue.listed_cons] at hu
      have := cden_tensor (hl off a hu.1) (cden_readsAt h hl (off + 1) rest hu.2)
      exact this.of_eqOn (dimE := dimE) (tensor_idOn_eqOn [a] rest)
        (h.dfits (by simp [NVal.tensor, NVal.idOn, hu.1, hu.2]))
        (h.dfits (by simp [NVal.tensor, NVal.idOn, hu.1, hu.2]))

/-- **A local tensor with its readers denotes its coupon.** -/
theorem cden_wrapOcc (h : PieceHyps Cat ws dimE) {lg : ℕ → Letter → CExpr P.R.signature}
    (hl : ∀ o a, a ∈ Cat.letters → CDen (Cat.plusProgram ws) (lg o a) (NVal.idOn [a]))
    (k : Fin P.R.signature.coupons) (u v : Word) (hu : P.R.signature.input k = u.map P.X.letterOf)
    (hv : P.R.signature.output k = v.map P.X.letterOf) (lu : Cat.Listed u) (lv : Cat.Listed v) :
    CDen (Cat.plusProgram ws) (Cat.wrapOcc ws lg k u v) (couponVal k u v) := by
  have c1 := cden_readsAt h hl 0 u lu
  have c2 := cden_occ (pw := Cat.plusProgram ws) k u v hu hv
  have c3 := cden_readsAt h hl u.length v lv
  have c23 := cden_comp (dimE := dimE) c2 c3 rfl (h.dfits lv)
  have c := cden_comp (dimE := dimE) c1 c23 rfl (h.dfits lu)
  refine c.of_eqOn (dimE := dimE) ?_ (h.dfits lu) (h.dfits lv)
  exact (NVal.EqOn.comp (NVal.EqOn.refl _) (comp_idOn_right' _ rfl) rfl).trans (comp_idOn_left' _ rfl)

/-- **A local tensor of the catalogue at an address denotes its coupon.** -/
theorem cden_occAt (h : PieceHyps Cat ws dimE) {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (hl : LegsRead Cat ws leg) (i j : ℕ) {k : Option (Fin P.R.signature.coupons)} {u v : Word}
    {c : CExpr P.R.signature} (hc : Cat.occAt ws leg i j k u v = some c)
    (hw : ∀ kk, k = some kk → P.R.signature.input kk = u.map P.X.letterOf ∧ P.R.signature.output kk = v.map P.X.letterOf)
    (lu : Cat.Listed u) (lv : Cat.Listed v) :
    ∃ kk, k = some kk ∧ CDen (Cat.plusProgram ws) c (couponVal kk u v) := by
  cases k with
  | none => simp [PlusCatalogue.occAt] at hc
  | some kk =>
      simp only [PlusCatalogue.occAt, Option.map_some, Option.some.injEq] at hc
      subst hc
      obtain ⟨hu, hv⟩ := hw kk rfl
      exact ⟨kk, rfl, cden_wrapOcc h (fun o a ha => hl i j o a ha) kk u v hu hv lu lv⟩

theorem cden_select {pw : WordProgram} (W : Word) : CDen (P := P) pw (.select (W.map P.X.letterOf)) (NVal.idOn W) :=
  ⟨_, _, rfl, mapRep_readsOn _⟩

/-- **A local tensor with readers on its inputs and a selection on its outputs denotes its coupon.** -/
theorem cden_occSelAt (h : PieceHyps Cat ws dimE) {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (hl : LegsRead Cat ws leg) (i j : ℕ) {k : Option (Fin P.R.signature.coupons)} {u v : Word}
    {c : CExpr P.R.signature} (hc : Cat.occSelAt ws leg i j k u v = some c)
    (hw : ∀ kk, k = some kk → P.R.signature.input kk = u.map P.X.letterOf ∧ P.R.signature.output kk = v.map P.X.letterOf)
    (lu : Cat.Listed u) (lv : Cat.Listed v) :
    ∃ kk, k = some kk ∧ CDen (Cat.plusProgram ws) c (couponVal kk u v) := by
  exact cden_occAt h hl i j hc hw lu lv

/-! ## Readouts and trees -/

/-- **The program refers backwards and the trees to nodes of the program.** -/
structure TreeHyps (ws : WordProgram) : Prop where
  back : Backward ws

theorem flatAddr_lt_n1 (Cat : PlusCatalogue P) {i : ℕ} (hi : i < ws.length) : Cat.flatAddr ws i < Cat.n1 ws := by
  have := Cat.flatAddr_lt ws i hi
  simp only [PlusCatalogue.n1]
  unfold PlusCatalogue.n0
  omega

theorem port_flat {i : ℕ} (hi : i < ws.length) (b : Bool) :
    portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws i, b) =
      if b then WordNode.dualWord (Cat.flatW (ws.word i)) else Cat.flatW (ws.word i) := by
  cases b <;> simp [portWordAt, Cat.word_flatAddr ws i hi, PlusCatalogue.flatW]

theorem readoutSplit_lt (hB : Backward ws) {p : ℕ} {xz : ℕ × ℕ} (h : readoutSplit ws p = some xz) :
    p < ws.length ∧ xz.1 < ws.length ∧ xz.2 < ws.length := by
  unfold readoutSplit at h
  by_cases hp : p < ws.length
  · rw [List.getD_eq_getElem _ _ hp] at h
    have hb := hB p hp
    split at h
    · rename_i l x hlx
      rw [hlx] at hb
      have hl : l < ws.length := by omega
      rw [List.getD_eq_getElem _ _ hl] at h
      have hb' := hB l hl
      split at h
      · rename_i a z haz
        rw [haz] at hb'
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨hp, by omega, by omega⟩
      · simp at h
    · simp at h
  · rw [List.getD_eq_default _ _ (by omega)] at h
    simp at h

theorem PieceHyps.wlListed (h : PieceHyps Cat ws dimE) (a : Letter) : Cat.Listed (Cat.wl a) := h.wl a

theorem PieceHyps.flatListed (h : PieceHyps Cat ws dimE) {i : ℕ} (hi : i < ws.length) :
    Cat.Listed (Cat.flatW (ws.word i)) := by
  have := h.port (Cat.flatAddr ws i, false)
  rwa [port_flat hi] at this

theorem PieceHyps.flatW_old (h : PieceHyps Cat ws dimE) : ∀ (W : Word), ∀ a ∈ Cat.flatW W, a.1 ∈ Cat.oldNames
  | [], a, ha => by simp [PlusCatalogue.flatW] at ha
  | b :: W, a, ha => by
      simp only [PlusCatalogue.flatW, List.flatMap_cons, List.mem_append] at ha
      rcases ha with ha | ha
      · exact h.old b a ha
      · exact h.flatW_old W a ha

theorem PieceHyps.portOK_flat (h : PieceHyps Cat ws dimE) {i : ℕ} (hi : i < ws.length) (b : Bool) :
    Cat.PortOK ws (Cat.flatAddr ws i, b) := by
  refine ⟨flatAddr_lt_n1 Cat hi, fun a ha => ?_⟩
  rw [port_flat hi] at ha
  cases b
  · exact h.flatW_old _ a ha
  · simp only [↓reduceIte, WordNode.dualWord, List.mem_map, List.mem_reverse] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    exact h.flatW_old _ c hc

theorem readoutV_src (s : Bool) (k : ℕ) : ∀ (d p : ℕ) (v : NVal), Cat.readoutV dimE ws s k d p = some v →
    v.src = [Cat.colourLetter s false]
  | 0, p, v, hv => by
      simp only [PlusCatalogue.readoutV, Option.map_eq_some_iff] at hv
      obtain ⟨kk, _, rfl⟩ := hv
      rfl
  | d + 1, p, v, hv => by
      simp only [PlusCatalogue.readoutV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨xz, _, inner, _, rfl⟩ := hv
      rfl

theorem dualWord_append_t (U V : Word) :
    WordNode.dualWord (U ++ V) = WordNode.dualWord V ++ WordNode.dualWord U := by
  simp [WordNode.dualWord]

theorem dualWord_dualWord_t (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, Function.comp_def]

/-- **A crossing by the string of a node read from the left of the colour denotes its value**: the cup of the port
`P` on the right of the colour, the colour passing the string of `P` from its left, and the map `c` on the colour
between the two halves of the cup. -/
theorem cden_crossShape (h : PieceHyps Cat ws dimE) (s : Bool) {pP pD : ℕ × Bool} {Yw Ydw : Word}
    (hP : portWordAt (Cat.plusProgram ws) pP = Yw) (hD : portWordAt (Cat.plusProgram ws) pD = Ydw)
    (hYd : WordNode.dualWord Yw = Ydw) (okProgram : Cat.PortOK ws pP) {c : CExpr P.R.signature} {v : NVal}
    (hdv : CDen (Cat.plusProgram ws) c v) (hvs : v.src = [Cat.colourLetter s false]) :
    CDen (Cat.plusProgram ws)
      (.comp (.tensor (.identity (Cat.colourPort ws s false)) (.cup pP))
        (.comp (.tensor (Cat.crossRight ws s false [pP]) (.identity pD))
          (.tensor (.identity pP) (.tensor c (.identity pD)))))
      (NVal.comp dimE (NVal.tensor (NVal.idOn [Cat.colourLetter s false]) (NVal.cupOf Yw))
        (NVal.comp dimE (NVal.tensor (Cat.crossRightV dimE s false [Yw]) (NVal.idOn Ydw))
          (NVal.tensor (NVal.idOn Yw) (NVal.tensor v (NVal.idOn Ydw))))) := by
  have lY : Cat.Listed Yw := hP ▸ h.port pP
  have lYd : Cat.Listed Ydw := hD ▸ h.port pD
  have hA := word_colourPort (Cat := Cat) (ws := ws) s false
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [hA] at iA
  have iY := cden_identity (P := P) (pw := Cat.plusProgram ws) pP
  rw [hP] at iY
  have iYd := cden_identity (P := P) (pw := Cat.plusProgram ws) pD
  rw [hD] at iYd
  have uY := cden_cup (pw := Cat.plusProgram ws) h.turns pP (h.dfits (h.port _))
  rw [hP] at uY
  have cr := cden_crossRight h s [pP] (by simpa using okProgram)
  simp only [List.map_cons, List.map_nil, hP] at cr
  have c1 := cden_tensor iA uY
  have c2 := cden_tensor cr iYd
  have c3 := cden_tensor iY (cden_tensor hdv iYd)
  have c23 := cden_comp (dimE := dimE) c2 c3
    (by simp [NVal.tensor, NVal.idOn, crossRightV_tgt, hvs])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, crossRightV_tgt, lY, lYd]))
  exact cden_comp (dimE := dimE) c1 c23
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, crossRightV_src, hYd])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, lY]))

/-- **A listed readout with its absorbed crossings denotes `readoutV`.** -/
theorem cden_readoutMap (h : PieceHyps Cat ws dimE) {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (hl : LegsRead Cat ws leg) (hB : Backward ws) (i : ℕ) (s : Bool) (k : ℕ) :
    ∀ (d p j : ℕ) (c : CExpr P.R.signature), Cat.readoutMap ws leg i s k d p j = some c →
      ∃ v, Cat.readoutV dimE ws s k d p = some v ∧ CDen (Cat.plusProgram ws) c v
  | 0, p, j, c, hc => by
      obtain ⟨kk, hk, hd⟩ := cden_occSelAt h hl i j hc
        (fun kk e => by
          obtain ⟨h1, h2⟩ := Cat.readout_words s k kk e
          exact ⟨by rw [h1, ← colourLetter_false]; rfl, h2⟩)
        (by simp) (h.wlListed _)
      exact ⟨_, by simp [PlusCatalogue.readoutV, hk], hd⟩
  | d + 1, p, j, c, hc => by
      simp only [PlusCatalogue.readoutMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := hc
      obtain ⟨v, hv, hdv⟩ := cden_readoutMap h hl hB i s k d xz.2 j inner hin
      obtain ⟨_, hx, _⟩ := readoutSplit_lt hB hxz
      have hvs := readoutV_src (Cat := Cat) (ws := ws) (dimE := dimE) s k d xz.2 v hv
      simp only [PlusCatalogue.readoutV, hxz, hv, Option.bind_some, Option.map_some, Option.some.injEq,
        exists_eq_left']
      exact cden_crossShape h s (by rw [port_flat hx, if_pos rfl]) (by rw [port_flat hx, if_neg (by simp)])
        (dualWord_dualWord_t _) (h.portOK_flat hx true) hdv hvs

mutual
/-- **The tree of a detached tree from its root leg denotes `treeV`.** -/
theorem cden_treeMap (h : PieceHyps Cat ws dimE) {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (hl : LegsRead Cat ws leg) (hB : Backward ws) (i : ℕ) (s : Bool) :
    ∀ (t : RTree) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.treeMap ws leg i s t j = some c →
      t.NodesBelow ws.length →
      ∃ v, Cat.treeV dimE ws s t = some v ∧ v.src = [Cat.colourLetter s false] ∧ CDen (Cat.plusProgram ws) c.1 v
  | .equality cs, j, c, hc, hb => by
      simp only [PlusCatalogue.treeMap] at hc
      simp only [RTree.NodesBelow] at hb
      simp only [PlusCatalogue.treeV]
      exact cden_forestMap h hl hB i s cs j c hc hb
  | .crossing key p inv cc, j, c, hc, hb => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at hc
      obtain ⟨cj, hcj, rfl⟩ := hc
      simp only [RTree.NodesBelow] at hb
      obtain ⟨v, hv, hvs, hdv⟩ := cden_treeMap h hl hB i s cc j cj hcj hb.2
      have hp := hb.1
      simp only [PlusCatalogue.treeV, hv, Option.map_some, Option.some.injEq, exists_eq_left']
      cases inv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [NVal.comp, NVal.tensor, NVal.cupOf, NVal.idOn], ?_⟩
        exact cden_crossShape h s (by rw [port_flat hp, if_pos rfl]) (by rw [port_flat hp, if_neg (by simp)])
          (dualWord_dualWord_t _) (h.portOK_flat hp true) hdv hvs
      · simp only [↓reduceIte]
        refine ⟨by simp [NVal.comp, NVal.tensor, NVal.cupOf, NVal.idOn], ?_⟩
        exact cden_crossShape h s (by rw [port_flat hp, if_neg (by simp)]) (by rw [port_flat hp, if_pos rfl])
          rfl (h.portOK_flat hp false) hdv hvs
  | .readout key k p d, j, c, hc, hb => by
      simp only [PlusCatalogue.treeMap, Option.map_eq_some_iff] at hc
      obtain ⟨e, he, rfl⟩ := hc
      obtain ⟨v, hv, hdv⟩ := cden_readoutMap h hl hB i s k d p j e he
      exact ⟨v, hv, readoutV_src s k d p v hv, hdv⟩
  | .corner _, j, c, hc, _ => by simp [PlusCatalogue.treeMap] at hc

/-- **The further legs of an equality tensor denote `forestV`.** -/
theorem cden_forestMap (h : PieceHyps Cat ws dimE) {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature}
    (hl : LegsRead Cat ws leg) (hB : Backward ws) (i : ℕ) (s : Bool) :
    ∀ (cs : RForest) (j : ℕ) (c : CExpr P.R.signature × ℕ), Cat.forestMap ws leg i s cs j = some c →
      cs.NodesBelow ws.length →
      ∃ v, Cat.forestV dimE ws s cs = some v ∧ v.src = [Cat.colourLetter s false] ∧ CDen (Cat.plusProgram ws) c.1 v
  | .nil, j, c, hc, _ => by simp [PlusCatalogue.forestMap] at hc
  | .cons t .nil, j, c, hc, hb => by
      simp only [PlusCatalogue.forestMap] at hc
      simp only [RForest.NodesBelow] at hb
      simp only [PlusCatalogue.forestV]
      exact cden_treeMap h hl hB i s t j c hc hb.1
  | .cons t (.cons t' rest), j, c, hc, hb => by
      simp only [PlusCatalogue.forestMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
      obtain ⟨dup, hdup, tj, htj, rj, hrj, rfl⟩ := hc
      simp only [RForest.NodesBelow] at hb
      obtain ⟨vt, hvt, hvts, hdt⟩ := cden_treeMap h hl hB i s t (j + 1) tj htj hb.1
      obtain ⟨vr, hvr, hvrs, hdr⟩ := cden_forestMap h hl hB i s (.cons t' rest) tj.2 rj hrj hb.2
      obtain ⟨kd, hkd, hdd⟩ := cden_occAt h hl i j hdup
        (fun kk e => by
          obtain ⟨h1, h2⟩ := Cat.eqDup_words s kk e
          exact ⟨by rw [h1, colourLetter_false]; rfl, by rw [h2, colourLetter_false]; rfl⟩)
        (by simp) (by simp)
      simp only [PlusCatalogue.forestV, hkd, hvt, hvr, Option.bind_some, Option.map_some, Option.some.injEq,
        exists_eq_left']
      refine ⟨rfl, ?_⟩
      exact cden_comp (dimE := dimE) hdd (cden_tensor hdr hdt)
        (by simp [couponVal, NVal.tensor, hvts, hvrs]) (h.dfits (by simp [couponVal]))
end

/-! ## The strings of the trees -/

section Flat

variable {wk : ℕ → Word}

theorem flatW_eq (hwl : ∀ a, Cat.wl a = wholeWord wk a) : ∀ w : Word, Cat.flatW w = expandW wk w
  | [] => rfl
  | a :: w => by
      simp only [PlusCatalogue.flatW, List.flatMap_cons] at *
      rw [hwl a, show w.flatMap Cat.wl = Cat.flatW w from rfl, flatW_eq hwl w]
      rfl

theorem flatW_append (u v : Word) : Cat.flatW (u ++ v) = Cat.flatW u ++ Cat.flatW v := by
  simp [PlusCatalogue.flatW]

theorem flatW_dual (hwl : ∀ a, Cat.wl a = wholeWord wk a) (w : Word) :
    Cat.flatW (WordNode.dualWord w) = WordNode.dualWord (Cat.flatW w) := by
  rw [flatW_eq hwl, flatW_eq hwl, expandW_dual]

end Flat


theorem readoutV_tgt (s : Bool) (k : ℕ) : ∀ (d p : ℕ) (v : NVal), Cat.ReadSpell ws s k d p →
    Cat.readoutV dimE ws s k d p = some v → v.tgt = WordNode.dualWord (Cat.flatW (ws.word p))
  | 0, p, v, hs, hv => by
      simp only [PlusCatalogue.readoutV, Option.map_eq_some_iff] at hv
      obtain ⟨kk, _, rfl⟩ := hv
      exact hs
  | d + 1, p, v, hs, hv => by
      simp only [PlusCatalogue.readoutV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨xz, hxz, inner, hin, rfl⟩ := hv
      obtain ⟨he, hs'⟩ := hs xz hxz
      have := readoutV_tgt s k d xz.2 inner hs' hin
      show WordNode.dualWord (Cat.flatW (ws.word xz.1)) ++ (inner.tgt ++ Cat.flatW (ws.word xz.1)) = _
      rw [this, he]
      simp only [dualWord_append_t, dualWord_dualWord_t, List.append_assoc]

mutual
/-- **The tree value goes to the dual of the expansion of the string of the items.** -/
theorem treeV_tgt {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) :
    ∀ (t : RTree) (v : NVal) (l : List Item), t.SpellsV Cat ws s → Cat.treeV dimE ws s t = some v →
      t.items = some l → v.tgt = WordNode.dualWord (Cat.flatW (itemsWord ws l))
  | .equality cs, v, l, hs, hv, hl => treeV_tgt_forest hwl s cs v l hs hv hl
  | .crossing _ p inv c, v, l, hs, hv, hl => by
      simp only [PlusCatalogue.treeV, Option.map_eq_some_iff] at hv
      obtain ⟨cj, hcj, rfl⟩ := hv
      simp only [RTree.items, Option.map_eq_some_iff] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      have ih := treeV_tgt hwl s c cj l' hs hcj hl'
      cases inv
      · show WordNode.dualWord (Cat.flatW (ws.word p)) ++ (cj.tgt ++ Cat.flatW (ws.word p)) = _
        simp [ih, itemsWord, Item.word, flatW_append, flatW_dual hwl, List.flatMap_append, dualWord_append_t,
          dualWord_dualWord_t]
      · show Cat.flatW (ws.word p) ++ (cj.tgt ++ WordNode.dualWord (Cat.flatW (ws.word p))) = _
        simp [ih, itemsWord, Item.word, flatW_append, flatW_dual hwl, List.flatMap_append, dualWord_append_t,
          dualWord_dualWord_t]
  | .readout _ k p d, v, l, hs, hv, hl => by
      simp only [RTree.items, Option.some.injEq] at hl
      subst hl
      rw [readoutV_tgt s k d p v hs hv]
      simp [itemsWord, Item.word]
  | .corner _, v, l, _, hv, _ => by simp [PlusCatalogue.treeV] at hv

theorem treeV_tgt_forest {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) :
    ∀ (cs : RForest) (v : NVal) (l : List Item), cs.SpellsV Cat ws s → Cat.forestV dimE ws s cs = some v →
      cs.items = some l → v.tgt = WordNode.dualWord (Cat.flatW (itemsWord ws l))
  | .nil, v, l, _, hv, _ => by simp [PlusCatalogue.forestV] at hv
  | .cons t .nil, v, l, hs, hv, hl => by
      simp only [PlusCatalogue.forestV] at hv
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at hl
      obtain ⟨lt, hlt, rfl⟩ := hl
      rw [treeV_tgt hwl s t v lt hs.1 hv hlt]
      simp
  | .cons t (.cons t' rest), v, l, hs, hv, hl => by
      simp only [PlusCatalogue.forestV, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
      obtain ⟨kd, _, tj, htj, rj, hrj, rfl⟩ := hv
      simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hl
      obtain ⟨lt, hlt, lr, hlr, rfl⟩ := hl
      have h1 := treeV_tgt hwl s t tj lt hs.1 htj hlt
      have h2 := treeV_tgt_forest hwl s (.cons t' rest) rj lr hs.2 hrj (by
        simp only [RForest.items, Option.bind_eq_some_iff, Option.map_eq_some_iff]; exact hlr)
      show rj.tgt ++ tj.tgt = _
      rw [h1, h2]
      simp [itemsWord, List.flatMap_append, flatW_append, dualWord_append_t]
end

/-- The dual items spell the dual string. -/
theorem itemsWord_dualItems_t (l : List Item) :
    itemsWord ws (dualItems l) = WordNode.dualWord (itemsWord ws l) := by
  induction l with
  | nil => rfl
  | cons it l ih =>
      simp only [dualItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
      simp only [itemsWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
      rw [ih, dualWord_append_t]
      congr 1
      cases it with
      | node i b => cases b <;> simp [Item.dual, Item.word, dualWord_dualWord_t]
      | wire a => simp [Item.dual, Item.word, WordNode.dualWord]

/-- **The tree value goes to the expansion of the string of the dual items.** -/
theorem treeV_tgt_dual {wk : ℕ → Word} (hwl : ∀ a, Cat.wl a = wholeWord wk a) (s : Bool) (t : RTree) (v : NVal)
    (l : List Item) (hs : t.SpellsV Cat ws s) (hv : Cat.treeV dimE ws s t = some v) (hl : t.items = some l) :
    v.tgt = Cat.flatW (itemsWord ws (dualItems l)) := by
  rw [treeV_tgt hwl s t v l hs hv hl, itemsWord_dualItems_t, flatW_dual hwl]

end SymPlGH.Paper.Section14Record
