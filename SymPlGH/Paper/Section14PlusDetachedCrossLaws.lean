module

public import SymPlGH.Paper.Section14PlusDetachedCrossing
public import SymPlGH.Paper.Section14PlusDetachedCrossBefore

/-!
# The values used at the crossing of a detached tree (proof of Lemma 14.36, with Lemma 14.43, 'Trees')

The two value identities of the case of a crossing by the string of a node `p`:

* `crossAfterValue_of`: the part of the bent map after the map splits at the string (`afterSplit`);
* `crossBeforeValue_of`: the parts with no code before the map of the subtree (`beforeT`) and those of the wraps by
  the blocks of the string cut at any positions (`wrapsFree`) have the same words and the same value. Both have the
  entries `beforeF` (`HasBeforeF`): the cup of the string slides under the loop, and the wraps by the blocks compose
  along the concatenation of the blocks (`hasBeforeF_comp`).

The ports of the string of the subtree are ports of nodes before the duals with strings of old letters
(`Cat.PortOK`), and the values over the datum are carried to the data `Dt` by `hval`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

variable {d : ℕ} {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

/-- **The part of the bent map of a crossing after the map splits at the string** of the node `p`, for a string `Yc`
of the subtree on ports before the duals with strings of old letters. -/
theorem crossAfterValue_of (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (h : PieceHyps Cat ws dimE)
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') :
    ∀ (p : ℕ) (inv : Bool) (Yc : List (ℕ × Bool)), p < ws.length → (∀ q ∈ Yc, Cat.PortOK ws q) →
      ∀ (u v : List (Fin P.R.letters)) (e : Expr P.R.signature u v) (ps : List ℕ),
        CExpr.expandVars X (Cat.plusProgram ws)
            (bentFree Cat ws s ((Cat.flatAddr ws p, !inv) :: (Yc ++ [(Cat.flatAddr ws p, inv)]))) = some (⟨u, v, e⟩, ps) →
          ∃ (e' : Expr P.R.signature u v) (ps' : List ℕ),
            CExpr.expandVars X (Cat.plusProgram ws)
                (afterSplit Cat ws s (Cat.flatAddr ws p, !inv) (Cat.flatAddr ws p, inv) Yc) = some (⟨u, v, e'⟩, ps') ∧
              Expr.value Dt.dim Dt.mat e' = Expr.value Dt.dim Dt.mat e := by
  intro p inv Yc hp hYc u v e ps he
  exact afterSplitBody_value Dt X s hX h hval (h.portOK_flat hp _) (h.portOK_flat hp _) hYc u v e ps he

/-- **The parts before the map of a crossing denote their value.** -/
theorem cden_beforeT (h : PieceHyps Cat ws dimE) (s : Bool) {Y Yd : ℕ × Bool} (hY : Cat.PortOK ws Y)
    (hYd : Yd = (Y.1, !Y.2)) :
    CDen (Cat.plusProgram ws) (beforeT Cat ws s Y Yd) (beforeV Cat dimE s (portWordAt (Cat.plusProgram ws) Y)) := by
  subst hYd
  have hAv := colourLetter_true_eq Cat s
  have iAv := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s true)
  rw [word_colourPort, hAv] at iAv
  have iA := cden_identity (P := P) (pw := Cat.plusProgram ws) (Cat.colourPort ws s false)
  rw [word_colourPort] at iA
  have uY := cden_cup (pw := Cat.plusProgram ws) h.turns Y (h.dfits (h.port Y))
  have cR := cden_crossRight h s [Y] (by simpa using hY)
  simp only [List.map_cons, List.map_nil] at cR
  have iYd := cden_identity (P := P) (pw := Cat.plusProgram ws) (Y.1, !Y.2)
  rw [portWordAt_flip] at iYd
  have cD := (pieceDen_crossDual (dimE := dimE) h s hY).1
  have cLd := cden_crossLeft h s [(Y.1, !Y.2)] (by simpa using portOK_flip hY)
  simp only [List.map_cons, List.map_nil, portWordAt_flip] at cLd
  have lY := h.port Y
  have lYd : Cat.Listed (WordNode.dualWord (portWordAt (Cat.plusProgram ws) Y)) := listed_dual_of lY
  have lA := listed_colour (Cat := Cat) s false
  have lAv : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by
    rw [← hAv]; exact listed_colour s true
  have c12 := cden_comp (dimE := dimE) (cden_tensor iAv (cden_tensor (cden_tensor iA uY) iA))
    (cden_tensor iAv (cden_tensor (cden_tensor cR iYd) iA))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, crossRightV_one_src])
    (h.dfits (by
      simp only [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append]
      exact ⟨lAv, ⟨lA, lY, lYd⟩, lA⟩))
  refine cden_comp (dimE := dimE) c12 (cden_tensor cD (cden_tensor iA cLd))
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_tgt, bendColV_src, crossLeftV_src']) (h.dfits ?_)
  simp only [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_tgt, PlusCatalogue.listed_append]
  exact ⟨lAv, ⟨⟨lY, lA⟩, lYd⟩, lA⟩

/-- **The parts with no code of a wrap by the string of a port denote their value.** -/
theorem cden_wrapFree (h : PieceHyps Cat ws dimE) (s : Bool) {q : ℕ × Bool} (hq : Cat.PortOK ws q) :
    CDen (Cat.plusProgram ws) (wrapFree Cat ws s q) (wrapV Cat dimE s (portWordAt (Cat.plusProgram ws) q)) := by
  have hAv := colourLetter_true_eq Cat s
  have hW : Cat.pws ws [q] = portWordAt (Cat.plusProgram ws) q := pws_single q
  have lW : Cat.Listed (portWordAt (Cat.plusProgram ws) q) := h.port q
  have lWd : Cat.Listed (WordNode.dualWord (portWordAt (Cat.plusProgram ws) q)) := listed_dual_of lW
  have lA := listed_colour (Cat := Cat) s false
  have lAv := listed_colour (Cat := Cat) s true
  have iP := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := detPort Cat s)
    (by simp only [detPort]; exact listed_cons_mk (Cat.colourLetter_mem s true) (listed_cons_mk (Cat.colourLetter_mem s false) lA))
  have uW := cden_cupPorts h (Section14Composite.leafPorts Cat ws (Cat.pws ws [q]))
  rw [pws_leafPorts _ (by rw [hW]; exact lW), hW] at uW
  have iWd := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := dualStr (plusKinds Cat ws) (Cat.pws ws [q]))
    (by rw [dualStr_eq, hW]; exact lWd)
  rw [dualStr_eq, hW] at iWd
  have cR := cden_crossRight h s [q] (by simpa using hq)
  simp only [List.map_cons, List.map_nil] at cR
  have cD := (pieceDen_crossDual (dimE := dimE) h s hq).1
  have i2 := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := [Cat.colourLetter s true, Cat.colourLetter s false])
    (listed_cons_mk (Cat.colourLetter_mem s true) lA)
  have i1 := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := [Cat.colourLetter s true]) lAv
  have i1' := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := [Cat.colourLetter s false]) lA
  have i2' := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := [Cat.colourLetter s false, Cat.colourLetter s false])
    (listed_cons_mk (Cat.colourLetter_mem s false) lA)
  simp only [detPort, hAv] at iP i2 i1
  have lAd : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2)] := by rw [← hAv]; exact lAv
  have c23 := cden_comp (dimE := dimE) (cden_tensor i1 (cden_tensor cR i1')) (cden_tensor cD i2')
    (by simp [NVal.tensor, NVal.idOn, crossRightV_one_tgt, bendColV_src])
    (h.dfits (by
      simp only [NVal.tensor, NVal.idOn, crossRightV_one_tgt, PlusCatalogue.listed_append]
      exact ⟨lAd, ⟨lW, lA⟩, lA⟩))
  have cchi := cden_comp (dimE := dimE) (cden_tensor i2 cR) c23
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, crossRightV_one_tgt, crossRightV_one_src])
    (h.dfits (by
      simp only [NVal.tensor, NVal.idOn, crossRightV_one_tgt, PlusCatalogue.listed_append]
      exact ⟨listed_cons_mk (by rw [← hAv]; exact Cat.colourLetter_mem s true) lA, lW, lA⟩))
  unfold wrapFree
  rw [dualStr_eq, hW]
  refine cden_comp (dimE := dimE) (cden_tensor iP uW) (cden_tensor cchi iWd)
    (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf, crossRightV_one_src, chiFreeV_src]) (h.dfits ?_)
  simp only [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append]
  exact ⟨listed_cons_mk (by rw [← hAv]; exact Cat.colourLetter_mem s true)
    (listed_cons_mk (Cat.colourLetter_mem s false) lA), lW, lWd⟩

theorem wrapV_src (s : Bool) (W : Word) :
    (wrapV Cat dimE s W).src = [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false,
      Cat.colourLetter s false] := by
  simp [wrapV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

theorem wrapV_tgt (s : Bool) (W : Word) :
    (wrapV Cat dimE s W).tgt = W ++ ([((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2),
      Cat.colourLetter s false, Cat.colourLetter s false] ++ WordNode.dualWord W) := by
  simp [wrapV, NVal.comp, NVal.tensor, NVal.idOn, chiFreeV_tgt]

/-- **The parts with no code of the wraps by the blocks of a string have the entries of the parts before the map of a
crossing by the string.** -/
theorem wrapsFree_den (h : PieceHyps Cat ws dimE) (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (s : Bool) : ∀ (qs : List (ℕ × Bool)) (q : ℕ × Bool), (∀ r ∈ q :: qs, Cat.PortOK ws r) →
      ∃ V, CDen (Cat.plusProgram ws) (wrapsFree Cat ws s q qs) V ∧ HasBeforeF Cat dimE s (Cat.pws ws (q :: qs)) V
  | [], q, hr => ⟨_, cden_wrapFree h s (hr q List.mem_cons_self), by
      rw [pws_single]; exact hasBeforeF_wrapV s _⟩
  | q' :: qs, q, hr => by
      obtain ⟨V', c', hV'⟩ := wrapsFree_den h hPA s qs q' (fun r hr' => hr r (List.mem_cons_of_mem _ hr'))
      have hq := hr q List.mem_cons_self
      have hW : Cat.pws ws [q] = portWordAt (Cat.plusProgram ws) q := pws_single q
      have lW : Cat.Listed (portWordAt (Cat.plusProgram ws) q) := h.port q
      have lWd : Cat.Listed (WordNode.dualWord (portWordAt (Cat.plusProgram ws) q)) := listed_dual_of lW
      have iW := cden_flatten_ident (Cat := Cat) (ws := ws) h (w := portWordAt (Cat.plusProgram ws) q) lW
      have iWd := cden_flatten_ident (Cat := Cat) (ws := ws) h
        (w := WordNode.dualWord (portWordAt (Cat.plusProgram ws) q)) lWd
      have hold : ∀ a ∈ portWordAt (Cat.plusProgram ws) q ++ Cat.pws ws (q' :: qs), a.1 ∈ Cat.oldNames := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hq.2 a ha
        · simp only [PlusCatalogue.pws, List.mem_flatMap] at ha
          obtain ⟨r, hr', ha⟩ := ha
          exact (hr r (List.mem_cons_of_mem _ hr')).2 a ha
      refine ⟨NVal.comp dimE (wrapV Cat dimE s (portWordAt (Cat.plusProgram ws) q))
        ((NVal.idOn (portWordAt (Cat.plusProgram ws) q)).tensor
          (V'.tensor (NVal.idOn (WordNode.dualWord (portWordAt (Cat.plusProgram ws) q))))), ?_, ?_⟩
      · simp only [wrapsFree]
        rw [dualStr_eq, hW]
        refine cden_comp (dimE := dimE) (cden_wrapFree h s hq) (cden_tensor iW (cden_tensor c' iWd))
          (by simp [NVal.tensor, NVal.idOn, wrapV_tgt, hV'.1]) (h.dfits ?_)
        rw [wrapV_tgt]
        simp only [PlusCatalogue.listed_append]
        refine ⟨lW, ⟨?_, lWd⟩⟩
        intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · rw [← colourLetter_true_eq Cat s]; exact Cat.colourLetter_mem s true
        · exact Cat.colourLetter_mem s false
        · exact Cat.colourLetter_mem s false
      · rw [pws_cons]
        exact hasBeforeF_comp hPA s hold (hasBeforeF_wrapV s _) hV'

/-- **The blocks of the string of a node cut at any positions spell the string of the node.** -/
theorem pws_refsCut (hB : Backward ws) (f p : ℕ) (b : Bool) (cuts : List ℕ) (hp : p < ws.length) :
    Cat.pws ws ((refsCut Cat ws f p b cuts).map fun r => (Cat.flatAddr ws r.1, r.2)) =
      portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, b) := by
  have hlt := refsCut_lt Cat ws hB f p b cuts hp
  simp only [PlusCatalogue.pws, List.flatMap_map]
  rw [List.flatMap_congr (fun r hr => portWordAt_flatAddr Cat ws (hlt r hr) r.2), portWordAt_flatAddr Cat ws hp,
    oflat_eq_flatW]
  have e2 : (refsCut Cat ws f p b cuts).flatMap (fun r => oflat Cat ws r.1 r.2) =
      Cat.flatW ((refsCut Cat ws f p b cuts).flatMap fun r => Item.word ws (.node r.1 r.2)) := by
    simp only [oflat_eq_flatW, PlusCatalogue.flatW, List.flatMap_assoc]
  rw [e2, refsCut_spellW hB f p b cuts hp]

/-- **The parts with no code before the bent map of the subtree of a crossing agree**: the part of the bent map of a
crossing by the string of the node `p` before the map of the subtree and the parts with no code of the wraps by the
blocks of the string cut at any positions have the same words and the same value in the data `Dt`. -/
theorem crossBeforeValue_of (Dt : PTData P.R.signature d) (X : CompressedExpansion P.R.signature) (s : Bool)
    (hX : X = P.X) (hB : Backward ws) (h : PieceHyps Cat ws dimE)
    (hPA : PassAppendLaw Cat dimE (fun a => a.1 ∈ Cat.oldNames))
    (hval : ∀ {u v : List (Fin P.R.letters)} (e e' : Expr P.R.signature u v),
      Expr.value P.R.letterDim P.R.signatureMat e = Expr.value P.R.letterDim P.R.signatureMat e' →
        Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') :
    CrossBeforeValue Cat ws Dt X s := by
  subst hX
  intro p inv cuts q qs hp hmap u v u' v' e e' ps ps' he he'
  have hlt := refsCut_lt Cat ws hB (p + 1) p (!inv) cuts hp
  have hports : ∀ r ∈ q :: qs, Cat.PortOK ws r := by
    rw [← hmap]
    intro r hr
    obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
    exact h.portOK_flat (hlt r0 hr0) _
  have hword : Cat.pws ws (q :: qs) = portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv) := by
    rw [← hmap]; exact pws_refsCut hB (p + 1) p (!inv) cuts hp
  obtain ⟨V, cV, hV⟩ := wrapsFree_den h hPA s qs q hports
  rw [hword] at hV
  have cB := cden_beforeT (dimE := dimE) h s (h.portOK_flat hp (!inv)) (Yd := (Cat.flatAddr ws p, inv)) (by simp)
  have eV := (hasBeforeF_beforeV (Cat := Cat) (dimE := dimE) s _).eqOn hV
  have lY := h.port (Cat.flatAddr ws p, !inv)
  have lYd : Cat.Listed (WordNode.dualWord (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv))) :=
    listed_dual_of lY
  have lP : Cat.Listed [((Cat.colourLetter s false).1, !(Cat.colourLetter s false).2), Cat.colourLetter s false,
      Cat.colourLetter s false] := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · rw [← colourLetter_true_eq Cat s]; exact Cat.colourLetter_mem s true
    · exact Cat.colourLetter_mem s false
    · exact Cat.colourLetter_mem s false
  have hBs := (hasBeforeF_beforeV (Cat := Cat) (dimE := dimE) s
    (portWordAt (Cat.plusProgram ws) (Cat.flatAddr ws p, !inv)))
  obtain ⟨hu, hv, hE⟩ := value_heq_of_cden cB cV eV (by rw [hBs.1]; exact h.dfits lP)
    (by rw [hBs.2.1]; refine h.dfits ?_; simp only [PlusCatalogue.listed_append]; exact ⟨lY, lP, lYd⟩) he he'
  subst hu hv
  exact ⟨rfl, rfl, heq_of_eq (hval e e' (eq_of_heq hE))⟩

end SymPlGH.Paper.Section14Record
