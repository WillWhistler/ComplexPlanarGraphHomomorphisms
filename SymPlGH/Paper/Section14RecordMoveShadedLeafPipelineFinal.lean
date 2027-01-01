module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafRunInvW

/-!
# The pipeline of the shaded doubled leaf in the final digon (proof of Lemma 14.23, `Boxes`)

In the final digon the content left by the closed tree of the leaf is retired against the whole contour of the closed
tree of the hub (`Record.slRf₄F`), and the record after the move has that node as the content of its one face
(`shadedLeafOpAt_final_pipeline`). When the content left by the leaf merges to the entries of the contour of the hub's closed
tree, the pipeline keeps the invariants through the contents on the scratch record and the final content spells
nothing (`Record.slScratchF_final`); a record with one face whose content is that of the first face of a record
keeping the invariants keeps them too (`Record.GState.firstFace`), so the record after the move keeps them
(`shadedLeafOp_gstate_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The closed tree of the hub retired against its whole contour, in the final digon. -/
def Record.slRf₄F (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r : Record) (d N N' : ℕ) :
    Record × BVForm :=
  slRetire ops scale (!r.graph.slSide d) (r.slHubTree d) (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 none
    (r.slRf₃ ops scale d N)

/-- **The record after the shaded doubled leaf in the final digon**, in terms of the pipeline. -/
theorem shadedLeafOpAt_final_pipeline (ops : KitFormOps K Kt letters bank Gen)
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true) :
    ∃ N N', test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N ∧
      test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N' ∧
      r'.program = (r.slRf₄F ops scale d N N').1.program ∧ r'.exprs = (r.slRf₄F ops scale d N N').1.exprs ∧
      r'.forms = r.slForms₀ d ++ [(r.slRf₄F ops scale d N N').2] ∧
      r'.faces = [([], [], (r.slRf₄F ops scale d N N').2.node)] := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i N hN
    rw [if_pos hf] at h
    split at h
    · cases h
    · rename_i N' hN'
      cases h
      exact ⟨N, N', hN, hN', rfl, rfl, rfl, rfl⟩

/-- **A record with one face whose content is that of the first face of a record keeping the invariants through the
contents**, with the same program, expressions and forms, keeps them. -/
theorem Record.GState.firstFace {s s' : Record} (hg : s.GState K Kt letters bank Gen)
    {x : List ℕ × List (List RItem) × ℕ} {rest : List (List ℕ × List (List RItem) × ℕ)} (hs : s.faces = x :: rest)
    {x' : List ℕ × List (List RItem) × ℕ} (hs' : s'.faces = [x']) (hx : x'.2.2 = x.2.2)
    (hp : s'.program = s.program) (he : s'.exprs = s.exprs) (hf : s'.forms = s.forms) :
    s'.GState K Kt letters bank Gen := by
  have hmem : ∀ f ∈ s'.faces, f.2.2 = x.2.2 ∧ x ∈ s.faces := by
    intro f hf'; rw [hs'] at hf'; simp at hf'; subst hf'; exact ⟨hx, by rw [hs]; simp⟩
  have hbe := below_congr_e he
  have hv := nodeValue_eq_of K hp he
  obtain ⟨b₁, b₂, b₃⟩ := hg.belowSep
  refine ⟨oldExprs_congr_pe hp he hg.old, exprTyped_congr_pe hp he hg.exprTyped, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show s'.ExprsBackward ↔ s.ExprsBackward by unfold Record.ExprsBackward; rw [he]]; exact hg.exprBackward
  · rw [hp]; exact hg.ne
  · rw [hp]; exact hg.on
  · unfold Record.ExprsLinear; rw [he]; exact hg.linear
  · refine ⟨by rw [hs']; simp, fun f hf' => ?_⟩
    obtain ⟨e, hx'⟩ := hmem f hf'
    rw [e, he]; exact hg.contentsFree.2 x hx'
  · intro fm hfm
    rw [hf] at hfm
    obtain ⟨a, b, c⟩ := hg.mapsFree fm hfm
    refine ⟨by rw [he]; exact a, by rw [he]; exact b, fun f hf' => ?_⟩
    obtain ⟨e, hx'⟩ := hmem f hf'
    rw [e]; exact c x hx'
  · rw [hf]; exact hg.formsNodup
  · refine ⟨fun h hh => ?_, fun f hf' => ?_⟩
    · rw [hf] at hh; rw [he]; exact hg.below.forms h hh
    · obtain ⟨e, hx'⟩ := hmem f hf'
      rw [e, he]; exact hg.below.faces x hx'
  · intro fm hfm
    rw [hf] at hfm
    obtain ⟨src, tgt, h₁, h₂⟩ := hg.formItems fm hfm
    exact ⟨src, tgt, by rw [exprLegs_eq_of K hp he]; exact h₁, by rw [exprLegs_eq_of K hp he]; exact h₂⟩
  · intro fm hfm; rw [hf] at hfm; exact (hg.sound fm hfm).of_eq hp he
  · intro fm hfm; rw [hf] at hfm; exact hg.banks fm hfm
  · intro fm hfm; rw [hf] at hfm; rw [hv]; exact hg.gen fm hfm
  · intro f hf'
    obtain ⟨e, hx'⟩ := hmem f hf'
    obtain ⟨g, hg', hn⟩ := hg.hasForm x hx'
    exact ⟨g, by rw [hf]; exact hg', by rw [e, hn]⟩
  · unfold Record.BelowSep
    rw [hbe, he, hf, hs', List.map_singleton, List.flatMap_singleton, hx]
    rw [hs, List.map_cons, List.flatMap_cons] at b₁
    refine ⟨(List.nodup_append.mp b₁).1, b₂, fun f hf' fm hfm hne y hy hy' => ?_⟩
    obtain ⟨e, hx'⟩ := hmem f (by rw [hs']; exact hf')
    rw [e] at hne hy
    exact b₃ x hx' fm hfm hne y hy hy'
  · rw [hp, he]; exact hg.fixedArity

variable {r : Record} {d : ℕ}

/-- **The pipeline of the shaded doubled leaf in the final digon keeps the invariants through the contents**: when the
content left by the leaf merges to the entries of the contour of the closed tree of the hub, on the scratch record the
final content spells nothing. -/
theorem Record.slScratchF_final (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (N : ℕ) (nm : Naming)
    (hI : RunInv K r) (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW d) = r.slY₀ d ++ T)
    (hT₂ : T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d)
    -- the box of the closed tree of the leaf
    (ht : (r.slLeafTree d).NodesBelow (r.slProgram d).length) (hN : kbank K (r.graph.slSide d) N)
    (hsrc : (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    (hgen : kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    {l : List Item} (hitems : (r.slLeafTree d).isEmptyEquality = false → (r.slLeafTree d).items = some l)
    (htgt : (r.slLeafTree d).isEmptyEquality = false →
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt = itemsWord (r.slProgram d) (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet : (r.slLeafTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour))
    (hU : (r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = [])
    -- the closed tree of the leaf before its normal form
    (ht₀ : (r.slTu₀ d).NodesBelow (r.slProgram d).length)
    (hc₀ : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length)
    (hc₀' : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    -- the block: the strings of `S_u B`, item by item, merge to the strings of the entries of `V`
    (hcoarse : ∃ B : List (List Word), B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2))
    (hCf : (∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) ∧ itemsString (r.slProgram d) (r.slCfine d) =
      WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))))
    (hS5 : r.SLDigonCoarse d) (N' : ℕ)
    -- the box of the closed tree of the hub
    (hth : (r.slHubTree d).NodesBelow (r.slProgram d).length) (hN' : kbank K (!r.graph.slSide d) N')
    (hsrc' : (K.detached (r.slHubTree d) (r.slProgram d) N').src = [K.wire N'])
    (hnat' : NaturalVal Kt (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')))
    (hgen' : kgen K (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')))
    {l' : List Item} (hitems' : (r.slHubTree d).isEmptyEquality = false → (r.slHubTree d).items = some l')
    (htgt' : (r.slHubTree d).isEmptyEquality = false →
      (K.detached (r.slHubTree d) (r.slProgram d) N').tgt = itemsWord (r.slProgram d) (dualItems l'))
    (hl' : ∀ x ∈ dualItems l', x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet' : (r.slHubTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l') =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTh₀ d).clearStubs.contour))
    (hU' : (r.slHubTree d).isEmptyEquality = true → (r.slTh₀ d).clearStubs.contour = [])
    -- the closed tree of the hub before its normal form
    (hth₀ : (r.slTh₀ d).NodesBelow (r.slProgram d).length)
    (hh₀ : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slProgram d).length)
    (hh₀' : ∀ x ∈ (r.slTh₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hkh : (r.slTh₀ d).keys.Nodup)
    (hmineh : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross) :
    (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₄F ops scale d N N')).GState
        K Kt letters (kbank K) (kgen K) ∧
      (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₄F ops scale d N N')).FaceW K 0 [] ∧
      ∃ more, (r.slRf₄F ops scale d N N').1.program = r.slProgram d ++ more := by
  obtain ⟨g₃, f₃, ⟨m₃, hm₃⟩, -⟩ := Record.slScratchF_rf₃ (letters := letters) hK hdim PL ops hrot M hbl scale N nm hI
    hF hon hiW hT₁ hT₂ ht hN hsrc hnat hgen hitems htgt hl hDet hU ht₀ hc₀ hc₀' hk hmine hcoarse hCf
  obtain ⟨hρ, B, hB₁, hB₂⟩ := hS5
  rw [hρ, List.append_nil] at f₃
  rw [← hB₁] at f₃
  have f₃c := f₃.coarsen
  rw [hB₂] at f₃c
  have hF₀ : 0 < (r.slScratchF d).length := by simp [Record.slScratchF]
  have hlen₃ : (r.slProgram d).length ≤ (r.slRf₃ ops scale d N).1.program.length := by rw [hm₃]; simp
  have hdet : ∀ more : WordProgram, K.detached (r.slHubTree d) (r.slProgram d ++ more) N' =
      K.detached (r.slHubTree d) (r.slProgram d) N' := fun more => hK _ _ more N' (Record.sl_norm_y hI d shadedKit₀ false).backward hth
  have hinw : ∀ x ∈ dualItems l', x.InProgram (r.slRf₃ ops scale d N).1.program ∧
      x.word (r.slRf₃ ops scale d N).1.program = x.word (r.slProgram d) := fun x hx =>
    ⟨by rw [hm₃]; exact (hl' x hx).1.append m₃, by rw [hm₃]; exact Item.word_append _ _ x (hl' x hx).1⟩
  have hiw : itemsWord (r.slRf₃ ops scale d N).1.program (dualItems l') = itemsWord (r.slProgram d) (dualItems l') := by
    rw [hm₃]; exact itemsWord_append_prog _ _ _ fun x hx => (hl' x hx).1
  have hcw₃ : ∀ L : List (ℕ × Bool), (∀ x ∈ L, x.1 < (r.slProgram d).length) →
      itemsString (r.slRf₃ ops scale d N).1.program L = itemsString (r.slProgram d) L :=
    fun L hL => by rw [hm₃]; exact itemsString_grow_sl _ _ L hL
  have hW : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₃ ops scale d N)).FaceW K 0
      ((r.slTh₀ d).contour.map (fun x => crossWord (r.slRf₃ ops scale d N).1.program x.1 x.2) ++ []) := by
    rw [List.append_nil]
    have e : (r.slTh₀ d).contour.map (fun x => crossWord (r.slRf₃ ops scale d N).1.program x.1 x.2) =
        (r.slTh₀ d).contour.map (fun x => crossWord (r.slProgram d) x.1 x.2) :=
      List.map_congr_left fun x hx => by rw [hm₃]; exact crossWord_append_sl _ (hh₀ x hx) _
    rw [e]; exact f₃c
  obtain ⟨g₄, f₄, hp₄⟩ := sl_retire_chain hK hdim PL ops hrot M hbl scale (!r.graph.slSide d) (r.slHubTree d)
    (r.slTh₀ d) N' (r.slStubs d) (r.slTh₀ d).contour 0 nm hF₀ (rf := r.slRf₃ ops scale d N) g₃ hW rfl
    (fun x hx => lt_of_lt_of_le (hh₀ x hx) hlen₃)
    (RTree.nodesBelow_mono hlen₃ _ hth) hN' (by rw [hm₃, hdet]; exact hsrc') (by rw [hm₃, hdet]; exact hnat')
    (by rw [hm₃, hdet]; exact hgen') hitems' (fun hu => by rw [hiw, hm₃, hdet]; exact htgt' hu)
    (fun x hx => ⟨(hinw x hx).1, by rw [(hinw x hx).2]; exact (hl' x hx).2⟩)
    (fun hu => by rw [hiw, hcw₃ _ hh₀']; exact hDet' hu) hU'
    (RTree.nodesBelow_mono hlen₃ _ hth₀) (fun x hx => lt_of_lt_of_le (hh₀ x hx) hlen₃)
    (fun x hx => lt_of_lt_of_le (hh₀' x hx) hlen₃) hkh hmineh (List.append_nil _).symm rfl none
    (fun C hC => by cases hC)
  obtain ⟨m₄, hm₄⟩ := hp₄
  refine ⟨g₄, by unfold Record.slRf₄F; simpa [slCoutWords] using f₄, m₃ ++ m₄, ?_⟩
  show (slRetire ops scale _ _ _ N' _ _ 0 none (r.slRf₃ ops scale d N)).1.program = _
  rw [hm₄, hm₃, List.append_assoc]

/-- **The record after the shaded doubled leaf in the final digon keeps the invariants through the contents** when
the pipeline does on the scratch record, and its one face reads nothing. -/
theorem shadedLeafOp_gstate_final (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (test : Bool × RTree × WordProgram → Option ℕ) (scale : ℕ → ℕ) {r' : Record}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true) {N N' : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hN' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (hG : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₄F ops scale d N N')).GState
      K Kt letters (kbank K) (kgen K))
    (hW : (Record.slScratch (r.slScratchF d) 0 (r.slForms₀ d) (r.slRf₄F ops scale d N N')).FaceW K 0 []) :
    r'.GState K Kt letters (kbank K) (kgen K) ∧ r'.FaceW K 0 [] := by
  obtain ⟨N₁, N₁', h₁, h₁', hp, he, hfo, hfa⟩ := shadedLeafOpAt_final_pipeline ops test scale h hf
  rw [hN] at h₁; cases h₁
  rw [hN'] at h₁'; cases h₁'
  have g := Record.GState.firstFace (s' := r') hG (x := ((r.slW d).1, (r.slW d).2.1, (r.slRf₄F ops scale d N N').2.node))
    (rest := r.faces.eraseIdx (Section14Record.faceOf r (r.graph.L d))) (by simp [Record.slScratch, Record.slScratchF])
    hfa rfl hp he hfo
  refine ⟨g, hW.congr_perm hp he (by rw [hfo]; rfl) hG.formsNodup.1 ?_⟩
  rw [slScratch_contentOf (by simp [Record.slScratchF])]
  unfold Record.contentOf; rw [hfa]; rfl

/-- **The record after the shaded doubled leaf in the final digon keeps the invariants of the run with sound forms**,
from the strings of the block, of the output list of the leaf's box and of the content left by the leaf
(`Record.SLBlockCoarse`, `Record.SLCfineString`, `Record.SLDigonCoarse`), the facts of the boxes of the two closed
trees and the invariants of the trees, stretches, darts and keys after the move. -/
theorem shadedLeafOp_runInv_final (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters (kbank K) (kgen K)) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    (scale : ℕ → ℕ) (N : ℕ) (nm : Naming)
    (hI : RunInv K r) (hF : r.FormsSound K Kt) (hon : ∀ p < r.program.length, MagicBlocks.OnWord letters (r.program.word p))
    (hiW : Section14Record.faceOf r (r.graph.L d) < r.faces.length) {T : List RItem}
    (hT₁ : Record.faceReading (r.slW d) = r.slY₀ d ++ T)
    (hT₂ : T ++ r.slY₀ d = r.slA d ++ (r.slSegU d ++ r.slBs d) ++ r.slSegR d ++ r.slRho d)
    -- the box of the closed tree of the leaf
    (ht : (r.slLeafTree d).NodesBelow (r.slProgram d).length) (hN : kbank K (r.graph.slSide d) N)
    (hsrc : (K.detached (r.slLeafTree d) (r.slProgram d) N).src = [K.wire N])
    (hnat : NaturalVal Kt (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    (hgen : kgen K (NVal.smul (K.const (scale N)) (K.detached (r.slLeafTree d) (r.slProgram d) N)))
    {l : List Item} (hitems : (r.slLeafTree d).isEmptyEquality = false → (r.slLeafTree d).items = some l)
    (htgt : (r.slLeafTree d).isEmptyEquality = false →
      (K.detached (r.slLeafTree d) (r.slProgram d) N).tgt = itemsWord (r.slProgram d) (dualItems l))
    (hl : ∀ x ∈ dualItems l, x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet : (r.slLeafTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l) =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTu₀ d).clearStubs.contour))
    (hU : (r.slLeafTree d).isEmptyEquality = true → (r.slTu₀ d).clearStubs.contour = [])
    -- the closed tree of the leaf before its normal form
    (ht₀ : (r.slTu₀ d).NodesBelow (r.slProgram d).length)
    (hc₀ : ∀ x ∈ (r.slTu₀ d).contour, x.1 < (r.slProgram d).length)
    (hc₀' : ∀ x ∈ (r.slTu₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hk : (r.slTu₀ d).keys.Nodup)
    (hmine : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTu₀ d).keys)) = (r.slTu₀ d).deadCross)
    -- the block: the strings of `S_u B`, item by item, merge to the strings of the entries of `V`
    (hcoarse : ∃ B : List (List Word), B.flatten = (r.slSegU d ++ r.slBs d).map (fun it => crossWord (r.slProgram d)
        (r.slItemFlag it).1 (r.slItemFlag it).2) ∧
      B.map List.flatten = (r.slV d).map (fun x => crossWord (r.slProgram d) x.1 x.2))
    (hCf : (∀ x ∈ r.slCfine d, x.1 < (r.slProgram d).length) ∧ itemsString (r.slProgram d) (r.slCfine d) =
      WordNode.dualWord (itemsString (r.slProgram d) ((r.slTu₀ d).contour.drop (r.slCntU d))))
    (hS5 : r.SLDigonCoarse d) (N' : ℕ)
    -- the box of the closed tree of the hub
    (hth : (r.slHubTree d).NodesBelow (r.slProgram d).length) (hN' : kbank K (!r.graph.slSide d) N')
    (hsrc' : (K.detached (r.slHubTree d) (r.slProgram d) N').src = [K.wire N'])
    (hnat' : NaturalVal Kt (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')))
    (hgen' : kgen K (NVal.smul (K.const (scale N')) (K.detached (r.slHubTree d) (r.slProgram d) N')))
    {l' : List Item} (hitems' : (r.slHubTree d).isEmptyEquality = false → (r.slHubTree d).items = some l')
    (htgt' : (r.slHubTree d).isEmptyEquality = false →
      (K.detached (r.slHubTree d) (r.slProgram d) N').tgt = itemsWord (r.slProgram d) (dualItems l'))
    (hl' : ∀ x ∈ dualItems l', x.InProgram (r.slProgram d) ∧ x.word (r.slProgram d) ≠ [])
    (hDet' : (r.slHubTree d).isEmptyEquality = false →
      itemsWord (r.slProgram d) (dualItems l') =
        WordNode.dualWord (itemsString (r.slProgram d) (r.slTh₀ d).clearStubs.contour))
    (hU' : (r.slHubTree d).isEmptyEquality = true → (r.slTh₀ d).clearStubs.contour = [])
    -- the closed tree of the hub before its normal form
    (hth₀ : (r.slTh₀ d).NodesBelow (r.slProgram d).length)
    (hh₀ : ∀ x ∈ (r.slTh₀ d).contour, x.1 < (r.slProgram d).length)
    (hh₀' : ∀ x ∈ (r.slTh₀ d).clearStubs.contour, x.1 < (r.slProgram d).length)
    (hkh : (r.slTh₀ d).keys.Nodup)
    (hmineh : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTh₀ d).keys)) = (r.slTh₀ d).deadCross)
    (test : Bool × RTree × WordProgram → Option ℕ) {r' : Record}
    (h : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hNt : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N)
    (hNt' : test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = some N')
    (htrees : r'.TreesNormal ∧ (∀ t ∈ r'.trees, t.NodesBelow r'.program.length) ∧
      (∀ t ∈ r'.trees, t.ReadoutsFit r'.program) ∧ r'.ItemsKeyed ∧
      ((r'.stretches.map Prod.fst).Nodup ∧ ∀ s ∈ r'.stretches, s.1 < r'.graph.count) ∧
      ((r'.faces.flatMap Prod.fst).Nodup ∧ (∀ f ∈ r'.faces, ∀ i ∈ f.1, i < r'.graph.count) ∧
        ∀ f ∈ r'.faces, f.2.1.length = f.1.length) ∧
      (r'.rtrees.flatMap RTree.keys).Nodup ∧ r'.EntriesStart ∧
      (∀ it ∈ r'.allItems, it ∈ r'.rtrees.flatMap RTree.ritems) ∧
      (∀ s ∈ r'.stretches, r'.graph.shaded.getD s.1 false = true)) :
    RunInv K r' ∧ r'.FormsSound K Kt := by
  obtain ⟨hG, hW, -⟩ := Record.slScratchF_final (letters := letters) hK hdim PL ops hrot M hbl scale N nm hI hF hon
    hiW hT₁ hT₂ ht hN hsrc hnat hgen hitems htgt hl hDet hU ht₀ hc₀ hc₀' hk hmine hcoarse hCf hS5 N' hth hN' hsrc'
    hnat' hgen' hitems' htgt' hl' hDet' hU' hth₀ hh₀ hh₀' hkh hmineh
  obtain ⟨hG', hW'⟩ := shadedLeafOp_gstate_final ops test scale h hf hNt hNt' hG hW
  obtain ⟨N₂, N₂', h₂, h₂', -, -, -, hfa⟩ := shadedLeafOpAt_final_pipeline ops test scale h hf
  rw [hNt] at h₂; cases h₂
  rw [hNt'] at h₂'; cases h₂'
  have hE := hG'.exprInv
  have hC : ∀ f ∈ r'.faces,
      (∃ its : List (List Item), r'.exprLegs K f.2.2 = some ([], its.flatten) ∧
        List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord r'.program l).length =
          (r'.program.word it.node).length) (Record.faceReading f) its) ∧
      (nodeValue K r' f.2.2).tgt = (Record.faceReading f).flatMap r'.itemWord := by
    intro f hf'
    have h0 : 0 < r'.faces.length := by rw [hfa]; simp
    have e0 : r'.faces[0]'h0 = ([], [], (r.slRf₄F ops scale d N N').2.node) := by simp [hfa]
    have hf0 : f = ([], [], (r.slRf₄F ops scale d N N').2.node) := by rw [hfa] at hf'; simpa using hf'
    have := Record.FaceW.content_of_coarse hG' h0 (B := []) hW' (by rw [e0]; simp [Record.faceReading])
    rw [e0] at this
    rw [hf0]; exact this
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := htrees
  exact ⟨{ backward := hE.backward
           normal := t1
           treesBelow := t2
           fit := t3
           keyed := t4
           typed := hE.typed
           exprsBelow := hE.exprsBelow
           exprLinear := hE.exprLinear
           exprBackward := hE.exprBackward
           contentsFree := hE.contentsFree
           contentItems := fun f hf' => (hC f hf').1
           stretchesKeyed := t5
           facesNodup := t6
           keysNodup := t7
           wordsNonempty := hE.wordsNonempty
           formItems := hE.formItems
           mapsFree := hE.mapsFree
           formsNodup := hE.formsNodup
           formsInBanks := hE.formsInBanks
           formsGen := hE.formsGen
           exprTyped := hE.exprTyped
           entriesStart := t8
           itemsOfTrees := t9
           fixedArity := hE.fixedArity
           stretchesShaded := t10
           contentLetters := fun f hf' => by rw [(hC f hf').2, List.map_flatMap]
           belowSep := hE.belowSep
           contentWord := fun f hf' => (hC f hf').2 }, hG'.formsSound⟩

end SymPlGH.Paper.Section14Record
