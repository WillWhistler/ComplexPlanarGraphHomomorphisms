module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionRot

/-!
# The run of the emission (Lemma 14.11, (B5), proof of Lemma 14.23, `Boxes`)

When the stored form of the bigon is sound and reads the string `P₁ R₁` with `P₁` the string of the items before
`U` and `R₁ P₁ = U Y` (`U` the string of the near side of the crossing of the hub), the aligned form is sound and
reads `U Y` (`leafAligned_spec`). With the wire `M` of the side of the hub present, the emitted vector is sound, reads
`Y M^∨ U`, and at `a b u` it is the fixed scalar of `M` times `J(u a, β b)` (the left side) or `J(u a, b β)` (the
right side) summed against the base vector of the other side (`leafRun_some`); without `M` it reads `Y U` and is the
aligned node turned (`leafRun_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-- The strings of items of a program do not change when nodes are appended. -/
theorem itemsString_progExt (ws more : WordProgram) :
    ∀ (l : List (ℕ × Bool)), (∀ x ∈ l, x.1 < ws.length) → itemsString (ws ++ more) l = itemsString ws l
  | [], _ => rfl
  | x :: l, hl => by
    have h₁ := itemsString_progExt ws more l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    simp only [itemsString, List.flatMap_cons] at h₁ ⊢
    rw [h₁]
    simp only [crossWord, WordProgram.word_append _ _ (hl x List.mem_cons_self)]

section Run

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The aligned form of the bigon.** -/
theorem leafAligned_spec (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {r : Record} {d : ℕ} (hg : WlpGood r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue K r (r.bigonForm d).node).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue K r (r.bigonForm d).map).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y) :
    (r.leafAligned ops d).1.FormSoundAt K Kt (r.leafAligned ops d).2 ∧
      OptBank bank true (r.leafAligned ops d).2.right ∧ OptBank bank false (r.leafAligned ops d).2.left ∧
      Gen (nodeValue K (r.leafAligned ops d).1 (r.leafAligned ops d).2.map) ∧
      (nodeValue K (r.leafAligned ops d).1 (r.leafAligned ops d).2.map).tgt = Pu ++ Y ∧
      (nodeValue K (r.leafAligned ops d).1 (r.leafAligned ops d).2.node).tgt = Pu ++ Y ∧
      WlpGood (r.leafAligned ops d).1 ∧ r.Extends (r.leafAligned ops d).1 := by
  obtain ⟨h₁, h₂, h₃, h₄, -, h₆, h₇, h₈, h₉, -⟩ :=
    wlpRotStep_sound hK hdim PL ops MC hbl hg hf hR hL _ hl₁ hv hJ hQ hgen
  exact ⟨h₁, h₂, h₃, h₄, h₆.trans hRY, h₇.trans hRY, h₈, h₉⟩

/-- **The last rotation of the emitted vector**: from `U Y M^∨` (the left side) or `M^∨ U Y` (the right side) to
`Y M^∨ U`. -/
theorem run_finish (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) {s₁ : Record} {x₂ : Record × BVForm} (side : Bool) (m : ℕ)
    (o : Option ℕ) (hmB : bank side m) {Pu Y : Word} (lU : List (ℕ × Bool))
    (hlU : ∀ x ∈ lU, x.1 < s₁.program.length) (hPu : itemsString s₁.program lU = Pu)
    (hQu : MagicBlocks.OnWord letters Pu)
    (hS : x₂.1.FormSoundAt K Kt x₂.2) (hR : OptBank bank true x₂.2.right) (hL : OptBank bank false x₂.2.left)
    (hgen : Gen (nodeValue K x₂.1 x₂.2.map)) (hP : VacProg x₂.1)
    (hprog : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m o)
    (hnt : (nodeValue K x₂.1 x₂.2.node).tgt =
      if side then WordNode.dualWord [K.wire m] ++ (Pu ++ Y) else (Pu ++ Y) ++ WordNode.dualWord [K.wire m])
    (hmt : (nodeValue K x₂.1 x₂.2.map).tgt = (nodeValue K x₂.1 x₂.2.node).tgt)
    (F : List ℕ → ℕ → ℂ)
    (hF : ∀ z b, z.length = Pu.length + Y.length → b < K.A.dim (K.wire m).1 →
      (nodeValue K x₂.1 x₂.2.node).f (if side then [b] ++ z else z ++ [b]) [] = F z b) :
    let x := wlpRotStep ops x₂.1 x₂.2 ((if side then [(s₁.program.length + 1, false)] else []) ++ lU)
    x.1.FormSoundAt K Kt x.2 ∧ OptBank bank true x.2.right ∧ OptBank bank false x.2.left ∧
      Gen (nodeValue K x.1 x.2.map) ∧ WlpGood x.1 ∧ x₂.1.Extends x.1 ∧
      (nodeValue K x.1 x.2.node).tgt = Y ++ WordNode.dualWord [K.wire m] ++ Pu ∧
      ∀ a b u, a.length = Y.length → u.length = Pu.length → b < K.A.dim (K.wire m).1 →
        (nodeValue K x.1 x.2.node).f (a ++ [b] ++ u) [] = F (u ++ a) b := by
  intro x
  set l := (if side then [(s₁.program.length + 1, false)] else []) ++ lU with hl
  have hpl : x₂.1.program.length = s₁.program.length + 2 + o.toList.length := by
    rw [hprog, List.length_append, emitWords_length]; omega
  have hlx : ∀ y ∈ l, y.1 < x₂.1.program.length := by
    intro y hy
    rw [hpl]
    rcases List.mem_append.mp hy with hy | hy
    · cases side
      · simp at hy
      · simp only [if_true, List.mem_singleton] at hy; subst hy; show s₁.program.length + 1 < _; omega
    · have := hlU y hy; omega
  have hDw : x₂.1.program.word (s₁.program.length + 1) = WordNode.dualWord [K.wire m] := by
    rw [hprog]; exact emitWords_word₁ K s₁.program m o
  have hPu' : itemsString x₂.1.program lU = Pu := by
    rw [hprog, itemsString_progExt _ _ lU hlU, hPu]
  have hstr : itemsString x₂.1.program l = (if side then WordNode.dualWord [K.wire m] else []) ++ Pu := by
    rw [hl]
    cases side
    · simp only [Bool.false_eq_true, if_false, List.nil_append]; exact hPu'
    · simp only [if_true, itemsString, List.singleton_append, List.flatMap_cons] at hPu' ⊢
      rw [hPu']
      simp only [crossWord, Bool.false_eq_true, if_false, hDw]
  have hMl : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire m]) := by
    refine MapClosure.onWord_dual ?_
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl side m hmB
  have hQ : MagicBlocks.OnWord letters (itemsString x₂.1.program l) := by
    rw [hstr]
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · cases side
      · simp at hy
      · exact hMl y hy
    · exact hQu y hy
  set Rr : Word := if side then Y else Y ++ WordNode.dualWord [K.wire m] with hRr
  have hv : (nodeValue K x₂.1 x₂.2.node).tgt = itemsString x₂.1.program l ++ Rr := by
    rw [hnt, hstr, hRr]; cases side <;> simp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -, h₇, h₈, h₉, -⟩ :=
    wlpRotStep_sound hK hdim PL ops MC hbl hP hS hR hL l hlx hv (by rw [hmt]; exact hv) hQ hgen
  have htgt : (nodeValue K x.1 x.2.node).tgt = Y ++ WordNode.dualWord [K.wire m] ++ Pu := by
    rw [h₇, hstr, hRr]; cases side <;> simp
  refine ⟨h₁, h₂, h₃, h₄, h₈, h₉, htgt, fun a b u ha hu hb => ?_⟩
  have hlen : (a ++ [b] ++ u).length = (nodeValue K x.1 x.2.node).tgt.length := by
    rw [htgt]; simp [ha, hu, WordNode.dualWord]
  rw [h₅.2.2 _ [] hlen]
  have hlenE : (nodeValue K x₂.1 x₂.2.node).tgt.length = Pu.length + Y.length + 1 := by
    rw [hnt]; cases side <;> simp [WordNode.dualWord] <;> omega
  have hk : (itemsString x₂.1.program l).length = (if side then 1 else 0) + Pu.length := by
    rw [hstr]; cases side <;> simp [WordNode.dualWord]; omega
  simp only [NVal.rotateOut]
  rw [hlenE, hk]
  cases side
  · simp only [Bool.false_eq_true, if_false, Nat.zero_add] at hF ⊢
    have e₁ : Pu.length + Y.length + 1 - Pu.length = a.length + 1 := by omega
    rw [e₁, show a ++ [b] ++ u = (a ++ [b]) ++ u by simp, List.drop_left' (by simp),
      List.take_left' (by simp)]
    rw [← List.append_assoc]
    exact hF (u ++ a) b (by simp [ha, hu]) hb
  · simp only [if_true] at hF ⊢
    have e₁ : Pu.length + Y.length + 1 - (1 + Pu.length) = a.length := by omega
    rw [e₁, show a ++ [b] ++ u = a ++ ([b] ++ u) by simp, List.drop_left, List.take_left,
      List.append_assoc]
    exact hF (u ++ a) b (by simp [ha, hu]) hb

/-- Extensions compose. -/
theorem Record.Extends.emitTrans {r₁ r₂ r₃ : Record} (h₁ : r₁.Extends r₂) (h₂ : r₂.Extends r₃) : r₁.Extends r₃ := by
  obtain ⟨⟨p₁, hp₁⟩, ⟨e₁, he₁⟩⟩ := h₁
  obtain ⟨⟨p₂, hp₂⟩, ⟨e₂, he₂⟩⟩ := h₂
  exact ⟨⟨p₁ ++ p₂, by rw [hp₂, hp₁, List.append_assoc]⟩, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩⟩

/-- The items of the near side of `U`, with their pairs. -/
abbrev Record.leafUPairs (r : Record) (d : ℕ) : List (ℕ × Bool) := (leafNear (r.leafU d)).map r.wlpItemPair

theorem leafRun_eq (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (r : Record) (d : ℕ) {m : ℕ}
    (hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) :
    r.leafRun ops cT d = wlpRotStep ops
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).1
      (emitStep ops cT (r.hubSide d) (r.leafAligned ops d).1 (r.leafAligned ops d).2).2
      ((if r.hubSide d then [((r.leafAligned ops d).1.program.length + 1, false)] else []) ++ r.leafUPairs d) := by
  unfold Record.leafRun Record.emitMoved
  rw [hM]
  cases r.hubSide d <;> rfl

/-- **The emitted vector with the wire of the side of the hub.** -/
theorem leafRun_some (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {r : Record} {d : ℕ} (hg : WlpGood r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue K r (r.bigonForm d).node).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue K r (r.bigonForm d).map).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length) (hPu : itemsString r.program (r.leafUPairs d) = Pu)
    (hQu : MagicBlocks.OnWord letters Pu) {m : ℕ}
    (hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) = some m) :
    (r.leafRun ops cT d).1.FormSoundAt K Kt (r.leafRun ops cT d).2 ∧
      OptBank bank true (r.leafRun ops cT d).2.right ∧ OptBank bank false (r.leafRun ops cT d).2.left ∧
      Gen (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.map) ∧ WlpGood (r.leafRun ops cT d).1 ∧
      r.Extends (r.leafRun ops cT d).1 ∧ bank (r.hubSide d) m ∧
      (r.leafRun ops cT d).1.program.word ((r.leafAligned ops d).1.program.length + 1) =
        WordNode.dualWord [K.wire m] ∧
      (r.leafAligned ops d).1.program.length + 1 < (r.leafRun ops cT d).1.program.length ∧
      (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.node).tgt = Y ++ WordNode.dualWord [K.wire m] ++ Pu ∧
      ∀ a b u, a.length = Y.length → u.length = Pu.length → b < K.A.dim (K.wire m).1 →
        (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.node).f (a ++ [b] ++ u) [] =
          K.const (cT m) * sumOver K.A.dim (optWire K ((r.leafAligned ops d).2.sideWire !(r.hubSide d)))
            (fun β => (nodeValue K (r.leafAligned ops d).1 (r.leafAligned ops d).2.map).f (u ++ a)
              (if r.hubSide d then [b] ++ β else β ++ [b]) *
              (optBase K ((r.leafAligned ops d).2.sideWire !(r.hubSide d))).f β []) := by
  obtain ⟨aS, aR, aL, aG, aJt, aNt, aW, aE⟩ :=
    leafAligned_spec hK hdim PL ops MC hbl hg hf hR hL hgen hl₁ hv hJ hQ hRY
  rw [leafRun_eq ops cT r d hM]
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  set side := r.hubSide d with hside
  set J := nodeValue K s₁ f₁.map with hJdef
  have hlU₁ : ∀ x ∈ r.leafUPairs d, x.1 < s₁.program.length := by
    obtain ⟨⟨more, hmore⟩, -⟩ := aE
    intro x hx; have := hlU x hx; rw [hmore, List.length_append]; omega
  have hPu₁ : itemsString s₁.program (r.leafUPairs d) = Pu := by
    obtain ⟨⟨more, hmore⟩, -⟩ := aE
    rw [hmore, itemsString_progExt _ _ _ hlU, hPu]
  have hJl : ∀ z : List ℕ, z.length = Pu.length + Y.length → z.length = J.tgt.length := by
    intro z hz; rw [hJdef, aJt, List.length_append]; exact hz
  -- the wires
  have hmB : bank side m := by
    cases hsd : side
    · rw [hsd] at hM; exact aL m hM
    · rw [hsd] at hM; exact aR m hM
  have hfin := fun (x₂ : Record × BVForm) (o : Option ℕ) => run_finish (x₂ := x₂) (Y := Y) hK hdim PL ops MC hbl side m o hmB
    (r.leafUPairs d) hlU₁ hPu₁ hQu
  have hbs : ∀ (o : Option ℕ) (x₂ : Record × BVForm),
      x₂.1.program = s₁.program ++ emitWords K s₁.program.length m o →
      x₂.1.Extends (wlpRotStep ops x₂.1 x₂.2
        ((if side then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).1 →
      (wlpRotStep ops x₂.1 x₂.2
        ((if side then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).1.program.word
          (s₁.program.length + 1) = WordNode.dualWord [K.wire m] ∧
        s₁.program.length + 1 < (wlpRotStep ops x₂.1 x₂.2
          ((if side then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).1.program.length := by
    intro o x₂ hp he
    obtain ⟨⟨more, hmore⟩, -⟩ := he
    have hl : s₁.program.length + 1 < x₂.1.program.length := by
      rw [hp, List.length_append, emitWords_length]; omega
    refine ⟨?_, by rw [hmore, List.length_append]; omega⟩
    rw [hmore, WordProgram.word_append _ _ hl, hp]
    exact emitWords_word₁ K s₁.program m o
  cases hsd : side
  · -- the left side
    rw [hsd] at hfin hbs
    have hLm : f₁.left = some m := by rw [hsd] at hM; exact hM
    cases hRo : f₁.right with
    | some a =>
      have haB : bank true a := aR a hRo
      obtain ⟨xS, xF, xG, xV, xGen, xP, xE, xprog, -⟩ :=
        emitStep_left_some hK hdim PL ops MC hbl cT aW aS hRo haB hLm (hsd ▸ hmB) aG
      have hJs : J.src = [K.wire a, K.wire m] := by
        rw [hJdef, aS.2.2.1, (vacBaseOf_shape ops aR aL).2, hRo, hLm]; rfl
      have hRb : OptBank bank true (emitStep ops cT false s₁ f₁).2.right := by
        rw [xF]; intro y hy; cases hy; exact haB
      have hLb : OptBank bank false (emitStep ops cT false s₁ f₁).2.left := by
        rw [xF]; intro y hy; cases hy
      obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈⟩ := hfin (emitStep ops cT false s₁ f₁) (some a) xS hRb hLb (by rw [xG]; exact xGen) xP xprog
        (by rw [xV]; show (J.tensor (identVal (WordNode.dualWord [K.wire m]))).tgt = _
            simp only [Bool.false_eq_true, ite_false, NVal.tensor, identVal]; rw [aJt])
        (by rw [xV, xG]; rfl)
        (fun z b => K.const (cT m) * sumOver K.A.dim (optWire K (some a)) (fun β => J.f z (β ++ [b]) * (optBase K (some a)).f β [])) (fun z b hz hb => by
          rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true]
          rw [comp_smul_tensor_end_sends K.A.dim (β := K.fixedVal (ops.baseTag a) [] [K.wire a])
            (H := K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]) (C := NVal.cupOf [K.wire m]) (W := [K.wire a])
            rfl rfl rfl rfl rfl (ops.hold_sends_fixed haB) _ _]
          exact emitVal_left_some K.A.dim J _ (K.base a) hJs rfl
            (fun bb vb => ops.base_fixed true a haB bb [] vb List.Forall₂.nil) _ z (hJl z hz) b hb)
      obtain ⟨b₁, b₂⟩ := hbs (some a) _ xprog y₆
      refine ⟨y₁, y₂, y₃, y₄, y₅, aE.emitTrans (xE.emitTrans y₆), hsd ▸ hmB, b₁, b₂, y₇, fun a' b u ha hu hb => ?_⟩
      rw [y₈ a' b u ha hu hb]
      simp only [BVForm.sideWire, Bool.not_false, ite_true, hRo, Bool.false_eq_true, ite_false]
    | none =>
      obtain ⟨xS, xF, xG, xV, xGen, xP, xE, xprog, -⟩ :=
        emitStep_left_none hK hdim PL ops MC hbl cT aW aS hRo hLm (hsd ▸ hmB) aG
      have hJs : J.src = [K.wire m] := by
        rw [hJdef, aS.2.2.1, (vacBaseOf_shape ops aR aL).2, hRo, hLm]; rfl
      have hRb : OptBank bank true (emitStep ops cT false s₁ f₁).2.right := by
        rw [xF]; intro y hy; cases hy
      have hLb : OptBank bank false (emitStep ops cT false s₁ f₁).2.left := by
        rw [xF]; intro y hy; cases hy
      obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈⟩ := hfin (emitStep ops cT false s₁ f₁) none xS hRb hLb (by rw [xG]; exact xGen) xP xprog
        (by rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true, NVal.comp, NVal.smul, NVal.tensor, identVal]; rw [aJt])
        (by rw [xV, xG]; rfl)
        (fun z b => K.const (cT m) * sumOver K.A.dim (optWire K none) (fun β => J.f z (β ++ [b]) * (optBase K none).f β [])) (fun z b hz hb => by
          rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true]
          exact emitVal_left_none K.A.dim J _ hJs rfl ops.unit_fixed _ z (hJl z hz) b hb)
      obtain ⟨b₁, b₂⟩ := hbs none _ xprog y₆
      refine ⟨y₁, y₂, y₃, y₄, y₅, aE.emitTrans (xE.emitTrans y₆), hsd ▸ hmB, b₁, b₂, y₇, fun a' b u ha hu hb => ?_⟩
      rw [y₈ a' b u ha hu hb]
      simp only [BVForm.sideWire, Bool.not_false, ite_true, hRo, Bool.false_eq_true, ite_false]
  · -- the right side
    rw [hsd] at hfin hbs
    have hRm : f₁.right = some m := by rw [hsd] at hM; exact hM
    cases hLo : f₁.left with
    | some a =>
      have haB : bank false a := aL a hLo
      obtain ⟨xS, xF, xG, xV, xGen, xP, xE, xprog, -⟩ :=
        emitStep_right_some hK hdim PL ops MC hbl cT aW aS hRm (hsd ▸ hmB) hLo haB aG
      have hJs : J.src = [K.wire m, K.wire a] := by
        rw [hJdef, aS.2.2.1, (vacBaseOf_shape ops aR aL).2, hRm, hLo]; rfl
      have hRb : OptBank bank true (emitStep ops cT true s₁ f₁).2.right := by
        rw [xF]; intro y hy; cases hy
      have hLb : OptBank bank false (emitStep ops cT true s₁ f₁).2.left := by
        rw [xF]; intro y hy; cases hy; exact haB
      obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈⟩ := hfin (emitStep ops cT true s₁ f₁) (some a) xS hRb hLb (by rw [xG]; exact xGen) xP xprog
        (by rw [xV]; show ((identVal (WordNode.dualWord [K.wire m])).tensor J).tgt = _
            simp only [ite_true, NVal.tensor, identVal]; rw [aJt])
        (by rw [xV, xG]; rfl)
        (fun z b => K.const (cT m) * sumOver K.A.dim (optWire K (some a)) (fun β => J.f z ([b] ++ β) * (optBase K (some a)).f β [])) (fun z b hz hb => by
          rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true]
          rw [comp_smul_tensor_zero_sends K.A.dim (β := K.fixedVal (ops.baseTag a) [] [K.wire a])
            (H := K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])
            (C := NVal.cupOf (WordNode.dualWord [K.wire m])) (W := [K.wire a])
            rfl rfl rfl rfl rfl (ops.hold_sends_fixed haB) _ _]
          exact emitVal_right_some K.A.dim J _ (K.base a) hJs rfl
            (fun bb vb => ops.base_fixed false a haB bb [] vb List.Forall₂.nil) _ z (hJl z hz) b hb)
      obtain ⟨b₁, b₂⟩ := hbs (some a) _ xprog y₆
      refine ⟨y₁, y₂, y₃, y₄, y₅, aE.emitTrans (xE.emitTrans y₆), hsd ▸ hmB, b₁, b₂, y₇, fun a' b u ha hu hb => ?_⟩
      rw [y₈ a' b u ha hu hb]
      simp only [BVForm.sideWire, Bool.not_true, ite_true, hLo, Bool.false_eq_true, ite_false]
    | none =>
      obtain ⟨xS, xF, xG, xV, xGen, xP, xE, xprog, -⟩ :=
        emitStep_right_none hK hdim PL ops MC hbl cT aW aS hRm hLo (hsd ▸ hmB) aG
      have hJs : J.src = [K.wire m] := by
        rw [hJdef, aS.2.2.1, (vacBaseOf_shape ops aR aL).2, hRm, hLo]; rfl
      have hRb : OptBank bank true (emitStep ops cT true s₁ f₁).2.right := by
        rw [xF]; intro y hy; cases hy
      have hLb : OptBank bank false (emitStep ops cT true s₁ f₁).2.left := by
        rw [xF]; intro y hy; cases hy
      obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈⟩ := hfin (emitStep ops cT true s₁ f₁) none xS hRb hLb (by rw [xG]; exact xGen) xP xprog
        (by rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true, NVal.comp, NVal.smul, NVal.tensor, identVal]; rw [aJt])
        (by rw [xV, xG]; rfl)
        (fun z b => K.const (cT m) * sumOver K.A.dim (optWire K none) (fun β => J.f z ([b] ++ β) * (optBase K none).f β [])) (fun z b hz hb => by
          rw [xV]; simp only [Bool.false_eq_true, ite_false, ite_true]
          exact emitVal_right_none K.A.dim J _ hJs rfl ops.unit_fixed _ z (hJl z hz) b hb)
      obtain ⟨b₁, b₂⟩ := hbs none _ xprog y₆
      refine ⟨y₁, y₂, y₃, y₄, y₅, aE.emitTrans (xE.emitTrans y₆), hsd ▸ hmB, b₁, b₂, y₇, fun a' b u ha hu hb => ?_⟩
      rw [y₈ a' b u ha hu hb]
      simp only [BVForm.sideWire, Bool.not_true, ite_true, hLo, Bool.false_eq_true, ite_false]

/-- **The emitted vector without the wire of the side of the hub**: the aligned node turned. -/
theorem leafRun_none (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {r : Record} {d : ℕ} (hg : WlpGood r)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length) {R₁ Pu Y : Word}
    (hv : (nodeValue K r (r.bigonForm d).node).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hJ : (nodeValue K r (r.bigonForm d).map).tgt = itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ R₁)
    (hQ : MagicBlocks.OnWord letters (itemsString r.program ((r.bigonPre d).map r.wlpItemPair)))
    (hRY : R₁ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) = Pu ++ Y)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length) (hPu : itemsString r.program (r.leafUPairs d) = Pu)
    (hQu : MagicBlocks.OnWord letters Pu)
    (hM : (r.leafAligned ops d).2.sideWire (r.hubSide d) = none) :
    (r.leafRun ops cT d).1.FormSoundAt K Kt (r.leafRun ops cT d).2 ∧
      OptBank bank true (r.leafRun ops cT d).2.right ∧ OptBank bank false (r.leafRun ops cT d).2.left ∧
      Gen (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.map) ∧ WlpGood (r.leafRun ops cT d).1 ∧
      r.Extends (r.leafRun ops cT d).1 ∧
      (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.node).tgt = Y ++ Pu ∧
      ∀ a u, Valid K.A.dim Y a → Valid K.A.dim Pu u →
        (nodeValue K (r.leafRun ops cT d).1 (r.leafRun ops cT d).2.node).f (a ++ u) [] =
          sumOver K.A.dim (K.baseOf (r.leafAligned ops d).2.right (r.leafAligned ops d).2.left).tgt
            (fun β => (nodeValue K (r.leafAligned ops d).1 (r.leafAligned ops d).2.map).f (u ++ a) β *
              (K.baseOf (r.leafAligned ops d).2.right (r.leafAligned ops d).2.left).f β []) := by
  obtain ⟨aS, aR, aL, aG, aJt, aNt, aW, aE⟩ :=
    leafAligned_spec hK hdim PL ops MC hbl hg hf hR hL hgen hl₁ hv hJ hQ hRY
  have hx : r.leafRun ops cT d = wlpRotStep ops (r.leafAligned ops d).1 (r.leafAligned ops d).2 (r.leafUPairs d) := by
    unfold Record.leafRun Record.emitMoved emitStep
    rw [hM]
    simp
  rw [hx]
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  have hlU₁ : ∀ x ∈ r.leafUPairs d, x.1 < s₁.program.length := by
    obtain ⟨⟨more, hmore⟩, -⟩ := aE
    intro x hx; have := hlU x hx; rw [hmore, List.length_append]; omega
  have hPu₁ : itemsString s₁.program (r.leafUPairs d) = Pu := by
    obtain ⟨⟨more, hmore⟩, -⟩ := aE
    rw [hmore, itemsString_progExt _ _ _ hlU, hPu]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ := wlpRotStep_sound hK hdim PL ops MC hbl aW aS aR aL (r.leafUPairs d)
    hlU₁ (R := Y) (by rw [aNt, hPu₁]) (by rw [aJt, hPu₁]) (by rw [hPu₁]; exact hQu) aG
  rw [hPu₁] at h₅ h₇
  refine ⟨h₁, h₂, h₃, h₄, h₈, aE.emitTrans h₉, h₇, fun a u va vu => ?_⟩
  have la := valid_length va
  have lu := valid_length vu
  rw [h₅.2.2 _ [] (by rw [h₇]; simp [la, lu])]
  simp only [NVal.rotateOut]
  rw [aNt, List.length_append, show Pu.length + Y.length - Pu.length = a.length by omega, List.drop_left,
    List.take_left]
  rw [aS.2.2.2.1 (u ++ a) (by rw [aNt]; exact List.rel_append vu va), emitComp_f K.A.dim aS.2.2.1.symm]

end Run

end SymPlGH.Paper.Section14Record
