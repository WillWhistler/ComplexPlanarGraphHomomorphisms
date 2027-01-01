module

public import SymPlGH.Paper.Section14RecordMoveWLPEmissionMaps
public import SymPlGH.Paper.Section14RecordMoveWBTermVacContentForms

/-!
# The emitted vector at a hub of the left side (Lemma 14.13, (B5))

At a hub of the left side the displacement wire `M` of the left side is taken out of the aligned form
`J(β_{N'} ⊗ β_M)`: the program gets the letter of `M`, its dual and the letter of `N'`; the expressions get the map
`G = (J ⊗ 1_{M^∨})(1_{N'} ⊗ cup of M)`, its multiple `c G` by the fixed scalar `c`, the base vector of `N'` and
`c G` applied to it (`emitStep`). The emitted vector has the sound form with the right wire `N'` and the map `c G`;
it reads `c Σ_b J(o, b x) β_{N'}(b)` at `o x` (`emitStep_left_some`). Without `N'` the map is
`(J ⊗ 1_{M^∨})(cup of M)` applied to the box `1` (`emitStep_left_none`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open scoped BigOperators

variable {K : RecordKit} {Kt : OpenKit}

/-! ## The words of the emission -/

theorem emitWords_word₀ (K : RecordKit) (ws : WordProgram) (m : ℕ) (o : Option ℕ) :
    (ws ++ emitWords K ws.length m o).word ws.length = [K.wire m] := by
  rw [show ws ++ emitWords K ws.length m o = (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2]) ++
      ([.dual ws.length] ++ o.toList.map fun a => .letter (K.wire a).1 (K.wire a).2) by simp [emitWords],
    WordProgram.word_append _ _ (by simp), word_snoc]
  rfl

theorem emitWords_word₁ (K : RecordKit) (ws : WordProgram) (m : ℕ) (o : Option ℕ) :
    (ws ++ emitWords K ws.length m o).word (ws.length + 1) = WordNode.dualWord [K.wire m] := by
  rw [show ws ++ emitWords K ws.length m o = (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2, .dual ws.length]) ++
      (o.toList.map fun a => .letter (K.wire a).1 (K.wire a).2) by simp [emitWords],
    WordProgram.word_append _ _ (by simp), word_snoc_two']
  simp [WordNode.read]

theorem emitWords_word₂ (K : RecordKit) (ws : WordProgram) (m a : ℕ) :
    (ws ++ emitWords K ws.length m (some a)).word (ws.length + 2) = [K.wire a] := by
  rw [show ws ++ emitWords K ws.length m (some a) =
      (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2, .dual ws.length]) ++
        [WordNode.letter (K.wire a).1 (K.wire a).2] by simp [emitWords],
    show ws.length + 2 = (ws ++ [WordNode.letter (K.wire m).1 (K.wire m).2, .dual ws.length]).length by simp,
    word_snoc]
  rfl

theorem emitWords_old (K : RecordKit) (ws : WordProgram) (m : ℕ) (o : Option ℕ) {p : ℕ} (hp : p < ws.length) :
    (ws ++ emitWords K ws.length m o).word p = ws.word p :=
  WordProgram.word_append _ _ hp

theorem emitWords_length (K : RecordKit) (b m : ℕ) (o : Option ℕ) :
    (emitWords K b m o).length = 2 + o.toList.length := by
  simp [emitWords]; omega

theorem emitWords_refs (K : RecordKit) (ws : WordProgram) (m : ℕ) (o : Option ℕ) :
    ∀ k (hk : k < (emitWords K ws.length m o).length),
      vacRefsBelow (ws.length + k) (emitWords K ws.length m o)[k] := by
  intro k hk
  rw [emitWords_length] at hk
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h
  · trivial
  · show ws.length < ws.length + 1; omega
  · cases o with
    | none => simp at hk; omega
    | some a =>
      simp at hk
      obtain rfl : k = 2 := by omega
      trivial

/-! ## The values of the emission -/

theorem emitStep_unfold {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) {m : ℕ}
    (hm : f.sideWire side = some m) :
    emitStep ops cT side s f = ((s.vacPushWords (emitWords K s.program.length m (f.sideWire !side))).pushExprs
        (emitNodes ops side (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
          (s.program.length + 2) (f.sideWire !side)),
      emitForm side s.exprs.length (f.sideWire !side)) := by
  unfold emitStep
  rw [hm]
  rfl

section Left

variable {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The emitted vector at a hub of the left side, with a right wire.** -/
theorem emitStep_left_some (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hP : VacProg s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some a) (haB : bank true a) (hL : f.left = some m)
    (hmB : bank false m) (hg : Gen (nodeValue K s f.map)) :
    let x := emitStep ops cT false s f
    let G := NVal.smul (K.const (cT m)) (NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m]))
      ((nodeValue K s f.map).tensor (identVal (WordNode.dualWord [K.wire m]))))
    x.1.FormSoundAt K Kt x.2 ∧ x.2 = ⟨s.exprs.length + 8, some a, none, s.exprs.length + 6⟩ ∧
      nodeValue K x.1 x.2.map = G ∧
      nodeValue K x.1 x.2.node = NVal.comp K.A.dim (K.fixedVal (ops.baseTag a) [] [K.wire a]) G ∧
      Gen G ∧ VacProg x.1 ∧ s.Extends x.1 ∧
      x.1.program = s.program ++ emitWords K s.program.length m (some a) ∧ x.1.exprs.length = s.exprs.length + 9 := by
  intro x G
  have hm : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = some a := hR
  have hx : x = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm false s.exprs.length (some a)) := by
    show emitStep ops cT false s f = _
    rw [emitStep_unfold ops cT false s f hm, ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by omega)]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag (!false) a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf [K.wire m] := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m]) := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor n (n + 1)) = _
    simp only [ENode.value]
    rw [pre 2 (by omega) _ (by omega), pre 2 (by omega) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by omega)]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 4 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor f.map (n + 3)) = _
    simp only [ENode.value]
    rw [old, pre 4 (by omega) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim
      ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])) (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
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
  have hJs : J.src = [K.wire a, K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact haB) (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have hAB : ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])).tgt =
      (J.tensor (identVal (WordNode.dualWord [K.wire m]))).src := by
    simp [NVal.cupOf, identVal, RecordKit.fixedVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire m] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl false m hmB
  have hAl : MagicBlocks.OnWord letters [K.wire a] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl true a haB
  have hMd : MagicBlocks.OnWord letters (WordNode.dualWord [K.wire m]) := MapClosure.onWord_dual hMl
  have hbase : K.baseOf (some a) none = (K.base a).tensor NVal.unit := rfl
  have hGs : G.src = [K.wire a] := rfl
  have l₂ : (r₁.pushExprs es).exprs.length = n + 9 := by rw [Record.pushExprs_length]; rfl
  rw [hx]
  refine ⟨⟨by rw [l₂]; show n + 8 < n + 9; omega, by rw [l₂]; show n + 6 < n + 9; omega, ?_, ?_⟩, rfl, v6, v8,
    ?_, ?_, ?_, rfl, l₂⟩
  · show (nodeValue K (r₁.pushExprs es) (n + 6)).src = (K.baseOf (some a) none).tgt
    rw [v6, hGs, hbase]; simp [NVal.tensor, NVal.unit, ops.base_tgt true a haB]
  · show FormOf K.A.dim Kt (nodeValue K (r₁.pushExprs es) (n + 8)) (K.baseOf (some a) none)
      (nodeValue K (r₁.pushExprs es) (n + 6))
    rw [v8, v6]
    refine ⟨fun o _ => ?_, ?_⟩
    · have h₁ : (K.fixedVal (ops.baseTag a) [] [K.wire a]).tgt = G.src := rfl
      have h₂ : (K.baseOf (some a) none).tgt = G.src := by
        rw [hbase, hGs]; simp [NVal.tensor, NVal.unit, ops.base_tgt true a haB]
      simp only [NVal.comp, ite_eq_left h₁, ite_eq_left h₂]
      rw [show (K.baseOf (some a) none).tgt = [K.wire a] by rw [← hGs, ← h₂]]
      refine sumOver_congr _ _ fun mm vm => ?_
      rw [show (K.fixedVal (ops.baseTag a) [] [K.wire a]).tgt = [K.wire a] from rfl] at *
      rw [ops.base_fixed true a haB mm [] vm List.Forall₂.nil, hbase]
      have lm : mm.length = 1 := valid_length vm
      obtain ⟨y, rfl⟩ : ∃ y, mm = [y] := by
        match mm, lm with
        | [y], _ => exact ⟨y, rfl⟩
      simp [NVal.tensor, NVal.unit, ops.base_src true a haB, ops.base_tgt true a haB]
    · have hN : NaturalVal Kt G := by
        dsimp only [G]; rw [hdim]
        exact natural_smul _ (natural_comp hAB (natural_tensor (ops.hold_natural haB) (vac_natural_cupOf PL hMl)) (natural_tensor hf.2.2.2.2 (natural_ident _)))
      exact hN
  · exact MC.smul _ (MC.comp hAB (MC.tensor (ops.hold_gen haB) (vac_gen_cupOf MC hMl)) (MC.tensor hg (MC.ident _ hMd)))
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
      · show b < b + 3; omega
      · trivial
      · show b + 1 < b + 3; omega
      · trivial
      · trivial
      · trivial
      · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp; omega⟩
      · trivial
  · exact ⟨⟨_, by rw [Record.pushExprs_program]; rfl⟩, ⟨_, by rw [Record.pushExprs_exprs]; rfl⟩⟩

/-- **The emitted vector at a hub of the left side, without a right wire.** -/
theorem emitStep_left_none (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {s : Record} (hP : VacProg s) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = none) (hL : f.left = some m)
    (hmB : bank false m) (hg : Gen (nodeValue K s f.map)) :
    let x := emitStep ops cT false s f
    let G := NVal.smul (K.const (cT m)) (NVal.comp K.A.dim (NVal.cupOf [K.wire m])
      ((nodeValue K s f.map).tensor (identVal (WordNode.dualWord [K.wire m]))))
    x.1.FormSoundAt K Kt x.2 ∧ x.2 = ⟨s.exprs.length + 6, none, none, s.exprs.length + 4⟩ ∧
      nodeValue K x.1 x.2.map = G ∧
      nodeValue K x.1 x.2.node = NVal.comp K.A.dim (K.fixedVal ops.unitTag [] []) G ∧
      Gen G ∧ VacProg x.1 ∧ s.Extends x.1 ∧
      x.1.program = s.program ++ emitWords K s.program.length m none ∧ x.1.exprs.length = s.exprs.length + 7 := by
  intro x G
  have hm : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = none := hR
  have hx : x = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm false s.exprs.length none) := by
    show emitStep ops cT false s f = _
    rw [emitStep_unfold ops cT false s f hm, ho]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) none with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf [K.wire m] := by
    rw [show n = n + 0 from rfl, v 0 (by omega)]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by omega)]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 2 (by omega)]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor f.map (n + 1)) = _
    simp only [ENode.value]
    rw [old, pre 2 (by omega) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf [K.wire m])
      (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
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
  have hNo : OptBank bank false f.left := by rw [hL]; intro y hy; cases hy; exact hmB
  have hRo : OptBank bank true f.right := by rw [hR]; intro y hy; cases hy
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops hRo hNo).2, hR, hL]; rfl
  have hAB : (NVal.cupOf [K.wire m]).tgt = (J.tensor (identVal (WordNode.dualWord [K.wire m]))).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJs, WordNode.dualWord]
  have hMl : MagicBlocks.OnWord letters [K.wire m] := by
    intro y hy; simp only [List.mem_singleton] at hy; subst hy; exact hbl false m hmB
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
        exact natural_smul _ (natural_comp hAB (vac_natural_cupOf PL hMl) (natural_tensor hf.2.2.2.2 (natural_ident _)))
      exact hN
  · exact MC.smul _ (MC.comp hAB (vac_gen_cupOf MC hMl) (MC.tensor hg (MC.ident _ hMd)))
  · refine ⟨by rw [Record.pushExprs_program]; exact hP₁.1, fun e he => ?_⟩
    rw [Record.pushExprs_program]
    rw [Record.pushExprs_exprs] at he
    have hl : r₁.program.length = b + 2 := by simp [hr₁, hb, Record.vacPushWords, emitWords]
    rcases List.mem_append.mp he with h | h
    · exact hP₁.2 e h
    · simp only [hes, emitNodes, List.mem_cons, List.not_mem_nil, or_false] at h
      rw [hl]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show b < b + 2; omega
      · show b + 1 < b + 2; omega
      · trivial
      · trivial
      · trivial
      · exact ⟨fun p hp => by simp at hp, fun p hp => by simp at hp⟩
      · trivial
  · exact ⟨⟨_, by rw [Record.pushExprs_program]; rfl⟩, ⟨_, by rw [Record.pushExprs_exprs]; rfl⟩⟩

end Left

end SymPlGH.Paper.Section14Record
