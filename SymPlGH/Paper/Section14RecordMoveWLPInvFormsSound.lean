module

public import SymPlGH.Paper.Section14RecordMoveWLPInvContents
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentForms
public import SymPlGH.Paper.Section14RecordKitFormClose

/-!
# The forms of the juxtaposition and of the closing of the content of the face beyond (Lemma 14.23, `Boxes`)

The juxtaposition step (`wlpJuxtStep`) gives the juxtaposed node the sound form of the gathered wires, whose map is
generated (`juxtStep_sound`); the closing step along `U` (`wlpCloseStep`) gives the closed node the sound form with the
same wires and the closed map (`closeStep_sound`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The form of the juxtaposition step**: sound, with the gathered bank wires, its map generated and with the
target of its node. -/
theorem juxtStep_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (ops : KitFormOps K Kt letters bank Gen)
    (M : MapClosure K.A.dim letters Gen) {s : Record} (hg : WlpGood s) {f₁ f₂ : BVForm}
    (hf₁ : s.FormSoundAt K Kt f₁) (hf₂ : s.FormSoundAt K Kt f₂) (b₁R : OptBank bank true f₁.right)
    (b₁L : OptBank bank false f₁.left) (b₂R : OptBank bank true f₂.right) (b₂L : OptBank bank false f₂.left)
    (ht₁ : (nodeValue K s f₁.node).tgt = (nodeValue K s f₁.map).tgt)
    (ht₂ : (nodeValue K s f₂.node).tgt = (nodeValue K s f₂.map).tgt)
    (hG₁ : Gen (nodeValue K s f₁.map)) (hG₂ : Gen (nodeValue K s f₂.map)) :
    (wlpJuxtStep ops s f₁ f₂).1.FormSoundAt K Kt (wlpJuxtStep ops s f₁ f₂).2 ∧
      OptBank bank true (wlpJuxtStep ops s f₁ f₂).2.right ∧ OptBank bank false (wlpJuxtStep ops s f₁ f₂).2.left ∧
      Gen (nodeValue K (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2.map) ∧
      (nodeValue K (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2.node).tgt =
        (nodeValue K (wlpJuxtStep ops s f₁ f₂).1 (wlpJuxtStep ops s f₁ f₂).2.map).tgt := by
  set gR := ops.gatherR f₁.right f₁.left f₂.right f₂.left
  set gL := ops.gatherL f₁.right f₁.left f₂.right f₂.left
  set tag := ops.gatherTag f₁.right f₁.left f₂.right f₂.left
  set ci := ops.gatherConst f₁.right f₁.left f₂.right f₂.left
  set src := wlpOptWires gR gL
  set tgt := wlpOptWires f₁.right f₁.left ++ wlpOptWires f₂.right f₂.left
  set W := wlpWireNodes K (src ++ tgt)
  set n₀ := s.program.length
  set g := s.exprs.length
  set s₁ : Record := s.vacPushWords W
  set eF : ENode := .fixedMap tag ((List.range src.length).map (n₀ + ·)) ((List.range tgt.length).map (n₀ + src.length + ·))
  set r₁ := s₁.pushExpr eF
  have hr₁ : r₁.exprs.length = g + 1 := by simp [r₁, s₁, Record.vacPushWords, g]
  have hx : wlpJuxtStep ops s f₁ f₂ = (r₁.pushExprs (juxtNodes r₁.exprs.length f₁ f₂ g ci),
      ⟨r₁.exprs.length + 3, gR, gL, r₁.exprs.length + 2⟩) := by
    rw [hr₁]; rfl
  rw [hx]
  dsimp only
  have bR := ops.gather_bankR _ _ _ _ b₁R b₁L b₂R b₂L
  have bL := ops.gather_bankL _ _ _ _ b₁R b₁L b₂R b₂L
  obtain ⟨bs₁, bt₁⟩ := baseOf_shape ops b₁R b₁L
  obtain ⟨bs₂, bt₂⟩ := baseOf_shape ops b₂R b₂L
  obtain ⟨bsg, btg⟩ := baseOf_shape ops bR bL
  have hv₁ : ∀ i < g, nodeValue K r₁ i = nodeValue K s i := fun i hi => by
    rw [nodeValue_pushExpr_lt K s₁ eF (by simpa [s₁, Record.vacPushWords] using hi)]
    exact nodeValue_vacPushWords hK hg W hi
  have lwS : legWord s₁.program ((List.range src.length).map (n₀ + ·)) = src.map K.wire := by
    have := legWord_wireNodes_range (K := K) s.program (src ++ tgt) 0 src.length (by simp)
    simp only [Nat.add_zero, List.drop_zero, List.take_left'] at this
    exact this
  have lwT : legWord s₁.program ((List.range tgt.length).map (n₀ + src.length + ·)) = tgt.map K.wire := by
    have := legWord_wireNodes_range (K := K) s.program (src ++ tgt) src.length tgt.length (by simp)
    rw [List.drop_left, List.take_length] at this
    exact this
  have vg : nodeValue K r₁ g = K.fixedVal tag (K.baseWordOf gR gL)
      (K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left) := by
    show nodeValue K (s₁.pushExpr eF) s₁.exprs.length = _
    rw [nodeValue_pushExpr_last]
    show (⟨legWord s₁.program _, legWord s₁.program _, _⟩ : NVal) = _
    rw [lwS, lwT, baseWordOf_wlpOptWires, baseWordOf_wlpOptWires, baseWordOf_wlpOptWires]
    simp [RecordKit.fixedVal, tgt, src]
  have sf₁ : r₁.FormSoundAt K Kt f₁ := (hf₁.vacPushWords hK hg W).pushExpr eF
  have sf₂ : r₁.FormSoundAt K Kt f₂ := (hf₂.vacPushWords hK hg W).pushExpr eF
  have hglt : g < r₁.exprs.length := by omega
  have key := formSound_juxt (R := gR) (L := gL) (g := g) (ci := ci) hdim sf₁ sf₂ hglt
    (ops.gatherC_ne _ _ _ _ b₁R b₁L b₂R b₂L) (ops.gather_const _ _ _ _ b₁R b₁L b₂R b₂L)
    (by rw [hv₁ _ hf₁.1, hv₁ _ hf₁.2.1]; exact ht₁) (by rw [hv₁ _ hf₂.1, hv₁ _ hf₂.2.1]; exact ht₂)
    (by rw [vg, hv₁ _ hf₁.2.1, hv₁ _ hf₂.2.1, hf₁.2.2.1, hf₂.2.2.1, bt₁, bt₂]; rfl)
    (by rw [vg, btg]; rfl) bsg (by rw [vg]; exact ops.gather_sends _ _ _ _ b₁R b₁L b₂R b₂L)
    (by rw [vg]; exact ops.gather_natural _ _ _ _ b₁R b₁L b₂R b₂L)
  set n := r₁.exprs.length
  -- the values of the map and the node
  have v₂ : nodeValue K (r₁.pushExprs (juxtNodes n f₁ f₂ g ci)) (n + 2) = NVal.smul (K.const ci)
      (NVal.comp K.A.dim (nodeValue K r₁ g) ((nodeValue K s f₁.map).tensor (nodeValue K s f₂.map))) := by
    have e₁ := nodeValue_pushExprs_mid K r₁ [.mtensor f₁.map f₂.map, .mcomp g n] (.scalar ci (n + 1))
      [.juxt f₁.node f₂.node]
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e₁
    rw [show juxtNodes n f₁ f₂ g ci = [ENode.mtensor f₁.map f₂.map, ENode.mcomp g n, ENode.scalar ci (n + 1),
      ENode.juxt f₁.node f₂.node] from rfl, e₁]
    show NVal.smul (K.const ci) (nodeValue K (r₁.pushExprs [.mtensor f₁.map f₂.map, .mcomp g n]) (n + 1)) = _
    have e₂ := nodeValue_pushExprs_mid K r₁ [.mtensor f₁.map f₂.map] (.mcomp g n) []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e₂
    rw [e₂]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K (r₁.pushExprs [.mtensor f₁.map f₂.map]) g)
      (nodeValue K (r₁.pushExprs [.mtensor f₁.map f₂.map]) n)) = _
    have e₃ := nodeValue_pushExprs_mid K r₁ [] (.mtensor f₁.map f₂.map) []
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at e₃
    rw [nodeValue_pushExprs_lt K r₁ _ hglt, e₃]
    show NVal.smul (K.const ci) (NVal.comp K.A.dim (nodeValue K r₁ g)
      ((nodeValue K r₁ f₁.map).tensor (nodeValue K r₁ f₂.map))) = _
    rw [hv₁ _ hf₁.2.1, hv₁ _ hf₂.2.1]
  have v₃ : nodeValue K (r₁.pushExprs (juxtNodes n f₁ f₂ g ci)) (n + 3) =
      (nodeValue K s f₁.node).tensor (nodeValue K s f₂.node) := by
    have e₁ := nodeValue_pushExprs_mid K r₁ [.mtensor f₁.map f₂.map, .mcomp g n, .scalar ci (n + 1)]
      (.juxt f₁.node f₂.node) []
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at e₁
    rw [show juxtNodes n f₁ f₂ g ci = [ENode.mtensor f₁.map f₂.map, ENode.mcomp g n, ENode.scalar ci (n + 1),
      ENode.juxt f₁.node f₂.node] from rfl, e₁]
    show (nodeValue K (r₁.pushExprs [.mtensor f₁.map f₂.map, .mcomp g n, .scalar ci (n + 1)]) f₁.node).tensor
      (nodeValue K (r₁.pushExprs [.mtensor f₁.map f₂.map, .mcomp g n, .scalar ci (n + 1)]) f₂.node) = _
    rw [nodeValue_pushExprs_lt K r₁ _ (by have := hf₁.1; omega), nodeValue_pushExprs_lt K r₁ _ (by have := hf₂.1; omega),
      hv₁ _ hf₁.1, hv₁ _ hf₂.1]
  refine ⟨key, bR, bL, ?_, ?_⟩
  · rw [v₂, vg]
    refine M.juxt (K.const ci) ?_ (ops.gather_gen _ _ _ _ b₁R b₁L b₂R b₂L) hG₁ hG₂
    show K.baseWordOf f₁.right f₁.left ++ K.baseWordOf f₂.right f₂.left =
      (nodeValue K s f₁.map).src ++ (nodeValue K s f₂.map).src
    rw [hf₁.2.2.1, hf₂.2.2.1, bt₁, bt₂]
  · rw [v₃, v₂]
    show (nodeValue K s f₁.node).tgt ++ (nodeValue K s f₂.node).tgt =
      (nodeValue K s f₁.map).tgt ++ (nodeValue K s f₂.map).tgt
    rw [ht₁, ht₂]

/-- **The form of the closing step along `U`**: sound, with the same wires, its map generated and with the target of
its node, the closed string and its dual removed. -/
theorem closeStep_sound (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters Gen) {s : Record} (hg : WlpGood s) {fm : BVForm} (hf : s.FormSoundAt K Kt fm)
    (pos k p : ℕ) (inv : Bool)
    (hon : MagicBlocks.OnWord letters (s.program.word p)) {Y₁ Y₂ : Word} (hk : Y₁.length = pos)
    (hv : (nodeValue K s fm.node).tgt =
      Y₁ ++ ((wlpCloseWord s.program p inv ++ WordNode.dualWord (wlpCloseWord s.program p inv)) ++ Y₂))
    (hJ : (nodeValue K s fm.map).tgt = (nodeValue K s fm.node).tgt) (hG : Gen (nodeValue K s fm.map)) :
    (wlpCloseStep s fm pos (some (k, p, inv))).1.FormSoundAt K Kt (wlpCloseStep s fm pos (some (k, p, inv))).2 ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).2.right = fm.right ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).2.left = fm.left ∧
      Gen (nodeValue K (wlpCloseStep s fm pos (some (k, p, inv))).1 (wlpCloseStep s fm pos (some (k, p, inv))).2.map) ∧
      (nodeValue K (wlpCloseStep s fm pos (some (k, p, inv))).1
        (wlpCloseStep s fm pos (some (k, p, inv))).2.node).tgt = Y₁ ++ Y₂ ∧
      (nodeValue K (wlpCloseStep s fm pos (some (k, p, inv))).1
        (wlpCloseStep s fm pos (some (k, p, inv))).2.map).tgt =
      (nodeValue K (wlpCloseStep s fm pos (some (k, p, inv))).1
        (wlpCloseStep s fm pos (some (k, p, inv))).2.node).tgt := by
  obtain ⟨s', p₀, hs', hf', hw, hv', hJ', hG'⟩ : ∃ (s' : Record) (p₀ : ℕ),
      wlpCloseStep s fm pos (some (k, p, inv)) = closeStep pos p₀ (s', fm) ∧ s'.FormSoundAt K Kt fm ∧
      s'.program.word p₀ = wlpCloseWord s.program p inv ∧
      (nodeValue K s' fm.node).tgt = (nodeValue K s fm.node).tgt ∧
      (nodeValue K s' fm.map).tgt = (nodeValue K s fm.map).tgt ∧ Gen (nodeValue K s' fm.map) := by
    cases inv
    · refine ⟨s.vacPushWords [.dual p], s.program.length, rfl, hf.vacPushWords hK hg _, ?_,
        by rw [nodeValue_vacPushWords hK hg _ hf.1], by rw [nodeValue_vacPushWords hK hg _ hf.2.1],
        by rw [nodeValue_vacPushWords hK hg _ hf.2.1]; exact hG⟩
      show (s.program ++ [WordNode.dual p]).word s.program.length = _
      rw [word_snoc_wlpi]; rfl
    · exact ⟨s, p, rfl, hf, rfl, rfl, rfl, hG⟩
  rw [hs']
  have hon' : MagicBlocks.OnWord letters (s'.program.word p₀) := by
    rw [hw]
    cases inv
    · exact onWord_dualWord hon
    · exact hon
  obtain ⟨-, S, -, -, T, TJ, GG⟩ := formSound_closeStep hdim PL hf' hk hon' (by rw [hw, hv', hv])
    (by rw [hJ', hv', hJ])
  exact ⟨S, rfl, rfl, GG M hG', T, TJ⟩

end SymPlGH.Paper.Section14Record
