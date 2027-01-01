module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionLeft

/-!
# The emitted vector at a hub of the right side (Lemma 14.13, (B5))

At a hub of the right side the displacement wire `M` of the right side is taken out of the aligned form
`J(β_M ⊗ β_N)` and its leg is bent to the front: the map `G = (1_{M^∨} ⊗ J)(cup of M^∨ ⊗ 1_N)` from `N` to
`M^∨ U Y`, its multiple by the fixed scalar `c`, the base vector of `N` and `c G` applied to it
(`emitStep_right_some`); without `N` the map is `(1_{M^∨} ⊗ J)(cup of M^∨)` applied to the box `1`
(`emitStep_right_none`). The emitted vector has the sound form with the left wire `N` and the map `c G`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open scoped BigOperators

variable {K : RecordKit} {Kt : OpenKit}

/-- A cup placed in front of a value is the tensor product with it. -/
theorem insertOut_zero_eq_tensor (c x : NVal) (hc : c.src = []) : NVal.insertOut 0 c x = c.tensor x := by
  obtain ⟨cs, ct, cf⟩ := c
  simp only at hc
  subst hc
  simp [NVal.insertOut, NVal.tensor]

section Right

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The emitted vector at a hub of the right side, with a left wire.** -/
theorem emitStep_right_some (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hP : VacProg s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some m) (hmB : bank true m) (hL : f.left = some a)
    (haB : bank false a) (hg : Gen (nodeValue K s f.map)) :
    let x := emitStep ops cT true s f
    let G := NVal.smul (K.const (cT m)) (NVal.comp K.A.dim ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a]))
      ((identVal (WordNode.dualWord [K.wire m])).tensor (nodeValue K s f.map)))
    x.1.FormSoundAt K Kt x.2 ∧ x.2 = ⟨s.exprs.length + 8, none, some a, s.exprs.length + 6⟩ ∧
      nodeValue K x.1 x.2.map = G ∧
      nodeValue K x.1 x.2.node = NVal.comp K.A.dim (K.fixedVal (ops.baseTag a) [] [K.wire a]) G ∧
      Gen G ∧ VacProg x.1 ∧ s.Extends x.1 ∧
      x.1.program = s.program ++ emitWords K s.program.length m (some a) ∧ x.1.exprs.length = s.exprs.length + 9 := by
  intro x G
  have hm : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = some a := hL
  have hx : x = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm true s.exprs.length (some a)) := by
    show emitStep ops cT true s f = _
    rw [emitStep_unfold ops cT true s f hm, ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
  have hP₁ : VacProg r₁ := vacProg_pushWords hP (emitWords_refs K s.program m (some a))
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m (some a)
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m (some a)
  have wA : r₁.program.word (b + 2) = [K.wire a] := emitWords_word₂ K s.program m a
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have L : es.length = 9 := rfl
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by omega)]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag (!true) a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp [ENode.value, wD]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a]) := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) n) = _
    simp only [ENode.value]
    rw [pre 2 (by omega) _ (by omega), pre 2 (by omega) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by omega)]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 4 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor (n + 3) f.map) = _
    simp only [ENode.value]
    rw [old, pre 4 (by omega) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim
      ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])) ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 5 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5))) (ENode.mcomp (n + 2) (n + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by omega) _ (by omega), pre 5 (by omega) _ (by omega), v2, v4]
  have v6 : nodeValue K (r₁.pushExprs es) (n + 6) = G := by
    rw [v 6 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 6))) (ENode.scalar (cT m) (n + 5)) = _
    simp only [ENode.value]
    rw [pre 6 (by omega) _ (by omega), v5]
  have v7 : nodeValue K (r₁.pushExprs es) (n + 7) = K.fixedVal (ops.baseTag a) [] [K.wire a] := by
    rw [v 7 (by omega)]
    show ENode.value K r₁.program _ (ENode.fixed (ops.baseTag a) [] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v8 : nodeValue K (r₁.pushExprs es) (n + 8) =
      NVal.comp K.A.dim (K.fixedVal (ops.baseTag a) [] [K.wire a]) G := by
    rw [v 8 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 8))) (ENode.apply (n + 6) (n + 7)) = _
    simp only [ENode.value]
    rw [pre 8 (by omega) _ (by omega), pre 8 (by omega) _ (by omega), v6, v7]
  have hJs : J.src = [K.wire m, K.wire a] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact hmB) (by rw [hL]; intro y hy; cases hy; exact haB)).2, hR, hL]; rfl
  have hAB : ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])).tgt =
      ((identVal (WordNode.dualWord [K.wire m])).tensor J).src := by
    simp [NVal.cupOf, identVal, RecordKit.fixedVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire m] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl true m hmB
  have hAl : MagicBlocks.OnWord letters [K.wire a] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl false a haB
  have hMd : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire m]) := MapClosure.onWord_dual hMl
  have hbase : K.baseOf none (some a) = NVal.unit.tensor (K.base a) := rfl
  have hGs : G.src = [K.wire a] := rfl
  have l₂ : (r₁.pushExprs es).exprs.length = n + 9 := by rw [Record.pushExprs_length]; rfl
  rw [hx]
  refine ⟨⟨by rw [l₂]; show n + 8 < n + 9; omega, by rw [l₂]; show n + 6 < n + 9; omega, ?_, ?_⟩, rfl, v6, v8,
    ?_, ?_, ?_, rfl, l₂⟩
  · show (nodeValue K (r₁.pushExprs es) (n + 6)).src = (K.baseOf none (some a)).tgt
    rw [v6, hGs, hbase]; simp [NVal.tensor, NVal.unit, ops.base_tgt false a haB]
  · show FormOf K.A.dim Kt (nodeValue K (r₁.pushExprs es) (n + 8)) (K.baseOf none (some a))
      (nodeValue K (r₁.pushExprs es) (n + 6))
    rw [v8, v6]
    refine ⟨fun o _ => ?_, ?_⟩
    · have h₁ : (K.fixedVal (ops.baseTag a) [] [K.wire a]).tgt = G.src := rfl
      have h₂ : (K.baseOf none (some a)).tgt = G.src := by
        rw [hbase, hGs]; simp [NVal.tensor, NVal.unit, ops.base_tgt false a haB]
      simp only [NVal.comp, ite_eq_left h₁, ite_eq_left h₂]
      rw [show (K.baseOf none (some a)).tgt = [K.wire a] by rw [← hGs, ← h₂]]
      refine sumOver_congr _ _ fun mm vm => ?_
      rw [show (K.fixedVal (ops.baseTag a) [] [K.wire a]).tgt = [K.wire a] from rfl] at *
      rw [ops.base_fixed false a haB mm [] vm List.Forall₂.nil, hbase]
      have lm : mm.length = 1 := valid_length vm
      obtain ⟨y, rfl⟩ : ∃ y, mm = [y] := by
        match mm, lm with
        | [y], _ => exact ⟨y, rfl⟩
      simp [NVal.tensor, NVal.unit, ops.base_src false a haB, ops.base_tgt false a haB]
    · have hN : NaturalVal Kt G := by
        dsimp only [G]; rw [hdim]
        exact natural_smul _ (natural_comp hAB (natural_tensor (vac_natural_cupOf PL hMd) (ops.hold_natural haB)) (natural_tensor (natural_ident _) hf.2.2.2.2))
      exact hN
  · exact MC.smul _ (MC.comp hAB (MC.tensor (vac_gen_cupOf MC hMd) (ops.hold_gen haB)) (MC.tensor (MC.ident _ hMd) hg))
  · refine ⟨by rw [Record.pushExprs_program]; exact hP₁.1, fun e he => ?_⟩
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    have hl : r₁.program.length = b + 3 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
    rcases List.mem_append.mp he with h | h
    · exact hP₁.2 e h
    · simp only [hes, emitNodes, List.mem_cons, List.not_mem_nil, or_false] at h
      rw [hl]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨fun p hp => by simp at hp; omega, fun p hp => by simp at hp; omega⟩
      · show b + 1 < b + 3; omega
      · trivial
      · show b + 1 < b + 3; omega
      · trivial
      · trivial
      · trivial
      · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp; omega⟩
      · trivial
  · exact ⟨⟨_, by rw [Record.pushExprs_program]; rfl⟩, ⟨_, by rw [Record.pushExprs_exprs]; rfl⟩⟩

/-- **The emitted vector at a hub of the right side, without a left wire.** -/
theorem emitStep_right_none (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hP : VacProg s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = some m) (hL : f.left = none)
    (hmB : bank true m) (hg : Gen (nodeValue K s f.map)) :
    let x := emitStep ops cT true s f
    let G := NVal.smul (K.const (cT m)) (NVal.comp K.A.dim (NVal.cupOf (WordNode.dualWord [K.wire m]))
      ((identVal (WordNode.dualWord [K.wire m])).tensor (nodeValue K s f.map)))
    x.1.FormSoundAt K Kt x.2 ∧ x.2 = ⟨s.exprs.length + 6, none, none, s.exprs.length + 4⟩ ∧
      nodeValue K x.1 x.2.map = G ∧
      nodeValue K x.1 x.2.node = NVal.comp K.A.dim (K.fixedVal ops.unitTag [] []) G ∧
      Gen G ∧ VacProg x.1 ∧ s.Extends x.1 ∧
      x.1.program = s.program ++ emitWords K s.program.length m none ∧ x.1.exprs.length = s.exprs.length + 7 := by
  intro x G
  have hm : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = none := hL
  have hx : x = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm true s.exprs.length none) := by
    show emitStep ops cT true s f = _
    rw [emitStep_unfold ops cT true s f hm, ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) none with hes
  have hP₁ : VacProg r₁ := vacProg_pushWords hP (emitWords_refs K s.program m none)
  have wM : r₁.program.word b = [K.wire m] := emitWords_word₀ K s.program m none
  have wD : r₁.program.word (b + 1) = WordNode.dualWord [K.wire m] := emitWords_word₁ K s.program m none
  have km : nodeValue K r₁ f.map = J := nodeValue_vacPushWords hK hP _ hf.2.1
  have v : ∀ k (hk : k < es.length), nodeValue K (r₁.pushExprs es) (n + k) =
      es[k].value K r₁.program (nodeValue K (r₁.pushExprs (es.take k))) := fun k hk =>
    nodeValue_pushExprs_get K r₁ es k hk
  have hn₁ : r₁.exprs.length = n := rfl
  have pre : ∀ k (hk : k ≤ es.length) i, i < n + k →
      nodeValue K (r₁.pushExprs (es.take k)) i = nodeValue K (r₁.pushExprs es) i := by
    intro k hk i hi
    rw [← nodeValue_pushExprs_prefix K r₁ (es.take k) (es.drop k) (by simp; omega), List.take_append_drop]
  have old : ∀ k, nodeValue K (r₁.pushExprs (es.take k)) f.map = J := fun k => by
    rw [nodeValue_pushExprs_lt K r₁ _ hf.2.1, km]
  have L : es.length = 7 := rfl
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [show n = n + 0 from rfl, v 0 (by omega)]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp only [ENode.value, wD]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) f.map) = _
    simp only [ENode.value]
    rw [old, pre 2 (by omega) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf (WordNode.dualWord [K.wire m]))
      ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 3 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.mcomp n (n + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by omega) _ (by omega), pre 3 (by omega) _ (by omega), v0, v2]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = G := by
    rw [v 4 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.scalar (cT m) (n + 3)) = _
    simp only [ENode.value]
    rw [pre 4 (by omega) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = K.fixedVal ops.unitTag [] [] := by
    rw [v 5 (by omega)]
    show ENode.value K r₁.program _ (ENode.fixed ops.unitTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  have v6 : nodeValue K (r₁.pushExprs es) (n + 6) = NVal.comp K.A.dim (K.fixedVal ops.unitTag [] []) G := by
    rw [v 6 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 6))) (ENode.apply (n + 4) (n + 5)) = _
    simp only [ENode.value]
    rw [pre 6 (by omega) _ (by omega), pre 6 (by omega) _ (by omega), v4, v5]
  have hNo : OptBank bank false f.left := by rw [hL]; intro y hy; cases hy
  have hRo : OptBank bank true f.right := by rw [hR]; intro y hy; cases hy; exact hmB
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops hRo hNo).2, hR, hL]; rfl
  have hAB : (NVal.cupOf (WordNode.dualWord [K.wire m])).tgt =
      ((identVal (WordNode.dualWord [K.wire m])).tensor J).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire m] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl true m hmB
  have hMd : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire m]) := MapClosure.onWord_dual hMl
  have hGs : G.src = [] := rfl
  have l₂ : (r₁.pushExprs es).exprs.length = n + 7 := by rw [Record.pushExprs_length]; rfl
  rw [hx]
  refine ⟨⟨by rw [l₂]; show n + 6 < n + 7; omega, by rw [l₂]; show n + 4 < n + 7; omega, ?_, ?_⟩, rfl, v4, v6,
    ?_, ?_, ?_, rfl, l₂⟩
  · show (nodeValue K (r₁.pushExprs es) (n + 4)).src = (K.baseOf none none).tgt
    rw [v4, hGs]; rfl
  · show FormOf K.A.dim Kt (nodeValue K (r₁.pushExprs es) (n + 6)) (K.baseOf none none)
      (nodeValue K (r₁.pushExprs es) (n + 4))
    rw [v6, v4]
    refine ⟨fun o _ => ?_, ?_⟩
    · simp only [NVal.comp, show (K.fixedVal ops.unitTag [] []).tgt = G.src from rfl,
        show (K.baseOf none none).tgt = G.src from rfl, ite_true]
      rw [hGs]
      simp only [sumOver]
      rw [ops.unit_fixed]
      simp [RecordKit.baseOf, NVal.tensor, NVal.unit]
    · have hN : NaturalVal Kt G := by
        dsimp only [G]; rw [hdim]
        exact natural_smul _ (natural_comp hAB (vac_natural_cupOf PL hMd) (natural_tensor (natural_ident _) hf.2.2.2.2))
      exact hN
  · exact MC.smul _ (MC.comp hAB (vac_gen_cupOf MC hMd) (MC.tensor (MC.ident _ hMd) hg))
  · refine ⟨by rw [Record.pushExprs_program]; exact hP₁.1, fun e he => ?_⟩
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    have hl : r₁.program.length = b + 2 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
    rcases List.mem_append.mp he with h | h
    · exact hP₁.2 e h
    · simp only [hes, emitNodes, List.mem_cons, List.not_mem_nil, or_false] at h
      rw [hl]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show b + 1 < b + 2; omega
      · show b + 1 < b + 2; omega
      · trivial
      · trivial
      · trivial
      · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp⟩
      · trivial
  · exact ⟨⟨_, by rw [Record.pushExprs_program]; rfl⟩, ⟨_, by rw [Record.pushExprs_exprs]; rfl⟩⟩
end Right

end SymPlGH.Paper.Section14Record
