module

public import SymPlGH.Paper.Section14RecordMoveWLPInvEmission
public import SymPlGH.Paper.Section14RecordMoveWLPInvAssembly

/-!
# The composites of the emitted vector typecheck (proof of Lemma 14.23, `Boxes`, Step 1 (c))

The emission at a hub (`emitStep`) writes two composites: the bent map `G` (the composite of the cup placed next to
the other wire with the aligned map tensored with the identity of `M^∨`) and the map `c G` applied to the base vector
of the other wire (the box `1` without it). Both typecheck, so the record after the emission typechecks at its
composites (`emitStep_exprTyped`). With the rotations (`wlpRotStep_exprTyped`) the run of the emission typechecks
(`leafRun_exprTyped`), and so do the nodes of the emitted vector (B5) on the record with the emitted vector
(`leafEmission_typedLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- A node typechecks on a record: its composites, applications and rotations have matching strings. -/
def exprNodeTyped (K : RecordKit) (r : Record) (e : ENode) : Prop :=
  match e with
    | .apply m a => (nodeValue K r a).tgt = (nodeValue K r m).src
    | .mcomp a b => (nodeValue K r a).tgt = (nodeValue K r b).src
    | .rotate a _ => (nodeValue K r a).src = []
    | .rotMap tR tL j k =>
      (nodeValue K r tR).src.take ((nodeValue K r tR).src.length - k) ++ (nodeValue K r tL).tgt =
          (nodeValue K r tR).src ++ (nodeValue K r tL).tgt.drop k ∧
        ((nodeValue K r tR).tgt.take k).length = k ∧ k ≤ (nodeValue K r tL).src.length ∧
        (nodeValue K r tL).src.drop ((nodeValue K r tL).src.length - k) = (nodeValue K r tR).tgt.take k ∧
        (nodeValue K r tR).tgt.drop k ++ (nodeValue K r tL).tgt.drop k = (nodeValue K r j).src ∧
        (nodeValue K r j).tgt.take k = SymPlGH.NativeOwner.WordNode.dualWord ((nodeValue K r tR).tgt.take k)
    | _ => True

/-- **Appended nodes typecheck** when each of them does on the record with all of them. -/
theorem exprTypedFrom_pushExprs (s : Record) (es : List ENode)
    (h : ∀ k (hk : k < es.length), exprNodeTyped K (s.pushExprs es) es[k]) :
    (s.pushExprs es).ExprTypedFrom K s.exprs.length := by
  intro i hi hni
  obtain ⟨k, rfl⟩ : ∃ k, i = s.exprs.length + k := ⟨i - s.exprs.length, by omega⟩
  have hk : k < es.length := by rw [Record.pushExprs_length] at hi; omega
  have hg : (s.pushExprs es).exprs[s.exprs.length + k] = es[k] := by
    simp only [Record.pushExprs_exprs]
    rw [List.getElem_append_right (by omega)]
    simp
  have := h k hk
  rw [← hg] at this
  exact this

/-- Appended nodes after which the record refers backwards. -/
theorem exprsBackward_of_stepRefs {s x : Record} {es : List ENode} {fi fo : BVForm} (hB : s.ExprsBackward)
    (he : x.exprs = s.exprs ++ es) (h : StepRefs es s.exprs.length fi fo) : x.ExprsBackward := by
  intro i hi c hc
  have hi' : i < s.exprs.length + es.length := by rw [he, List.length_append] at hi; exact hi
  by_cases hold : i < s.exprs.length
  · have e : x.exprs[i] = s.exprs[i] := by simp only [he]; rw [List.getElem_append_left hold]
    rw [e] at hc
    exact hB i hold c hc
  · have e : x.exprs[i] = es[i - s.exprs.length]'(by omega) := by
      simp only [he]; rw [List.getElem_append_right (by omega)]
    rw [e] at hc
    have := h.back (i - s.exprs.length) (by omega) c hc
    omega

/-! ## The emission -/

section Emit

/-- **The composites of the emission at a hub of the left side, with a right wire, typecheck.** -/
theorem emitStep_typedFrom_left_some (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    {s : Record} (hP : VacProg s) {f : BVForm} (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some a)
    (haB : bank true a) (hL : f.left = some m) (hmB : bank false m) :
    (emitStep ops cT false s f).1.ExprTypedFrom K s.exprs.length := by
  have hm : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = some a := hR
  have hx : emitStep ops cT false s f = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm false s.exprs.length (some a)) := by
    rw [emitStep_unfold ops cT _ s f hm, ho]
  rw [hx]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag true a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf [K.wire m] := by
    rw [v 1 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m]) := by
    rw [v 2 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor n (n + 1)) = _
    simp only [ENode.value]
    rw [pre 2 (by simp [es, emitNodes]) _ (by omega), pre 2 (by simp [es, emitNodes]) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 4 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor f.map (n + 3)) = _
    simp only [ENode.value]
    rw [old, pre 4 (by simp [es, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])) (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
    rw [v 5 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5))) (ENode.mcomp (n + 2) (n + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by simp [es, emitNodes]) _ (by omega), pre 5 (by simp [es, emitNodes]) _ (by omega), v2, v4]
  have v6 : nodeValue K (r₁.pushExprs es) (n + 6) = NVal.smul (K.const (cT m)) (NVal.comp K.A.dim ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])) (J.tensor (identVal (WordNode.dualWord [K.wire m])))) := by
    rw [v 6 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 6))) (ENode.scalar (cT m) (n + 5)) = _
    simp only [ENode.value]
    rw [pre 6 (by simp [es, emitNodes]) _ (by omega), v5]
  have v7 : nodeValue K (r₁.pushExprs es) (n + 7) = K.fixedVal (ops.baseTag a) [] [K.wire a] := by
    rw [v 7 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed (ops.baseTag a) [] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have hJs : J.src = [K.wire a, K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact haB) (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have hAB : ((K.fixedVal (ops.holdTag true a) [K.wire a] [K.wire a]).tensor (NVal.cupOf [K.wire m])).tgt = (J.tensor (identVal (WordNode.dualWord [K.wire m]))).src := by
    simp [NVal.cupOf, identVal, RecordKit.fixedVal, NVal.tensor, hJs, WordNode.dualWord]
  refine exprTypedFrom_pushExprs r₁ es fun k hk => ?_
  have hk9 : k < 9 := hk
  interval_cases k
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 2)).tgt = (nodeValue K (r₁.pushExprs es) (n + 4)).src
    rw [v2, v4]; exact hAB
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 7)).tgt = (nodeValue K (r₁.pushExprs es) (n + 6)).src
    rw [v7, v6]; rfl

/-- **The composites of the emission at a hub of the right side, with a left wire, typecheck.** -/
theorem emitStep_typedFrom_right_some (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    {s : Record} (hP : VacProg s) {f : BVForm} (hf : s.FormSoundAt K Kt f) {a m : ℕ} (hR : f.right = some m)
    (hmB : bank true m) (hL : f.left = some a) (haB : bank false a) :
    (emitStep ops cT true s f).1.ExprTypedFrom K s.exprs.length := by
  have hm : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = some a := hL
  have hx : emitStep ops cT true s f = ((s.vacPushWords (emitWords K s.program.length m (some a))).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) (some a)), emitForm true s.exprs.length (some a)) := by
    rw [emitStep_unfold ops cT _ s f hm, ho]
  rw [hx]
  set r₁ := s.vacPushWords (emitWords K s.program.length m (some a)) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) (some a) with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixedMap (ops.holdTag false a) [b + 2] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp [ENode.value, wD]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a]) := by
    rw [v 2 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) n) = _
    simp only [ENode.value]
    rw [pre 2 (by simp [es, emitNodes]) _ (by omega), pre 2 (by simp [es, emitNodes]) _ (by omega), v0, v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 3 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 4 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.mtensor (n + 3) f.map) = _
    simp only [ENode.value]
    rw [old, pre 4 (by simp [es, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = NVal.comp K.A.dim ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])) ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 5 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 5))) (ENode.mcomp (n + 2) (n + 4)) = _
    simp only [ENode.value]
    rw [pre 5 (by simp [es, emitNodes]) _ (by omega), pre 5 (by simp [es, emitNodes]) _ (by omega), v2, v4]
  have v6 : nodeValue K (r₁.pushExprs es) (n + 6) = NVal.smul (K.const (cT m)) (NVal.comp K.A.dim ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])) ((identVal (WordNode.dualWord [K.wire m])).tensor J)) := by
    rw [v 6 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 6))) (ENode.scalar (cT m) (n + 5)) = _
    simp only [ENode.value]
    rw [pre 6 (by simp [es, emitNodes]) _ (by omega), v5]
  have v7 : nodeValue K (r₁.pushExprs es) (n + 7) = K.fixedVal (ops.baseTag a) [] [K.wire a] := by
    rw [v 7 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed (ops.baseTag a) [] [b + 2]) = _
    simp [ENode.value, legWord, wA, RecordKit.fixedVal]
  have hJs : J.src = [K.wire m, K.wire a] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left)
      (by rw [hR]; intro y hy; cases hy; exact hmB) (by rw [hL]; intro y hy; cases hy; exact haB)).2, hR, hL]; rfl
  have hAB : ((NVal.cupOf (WordNode.dualWord [K.wire m])).tensor (K.fixedVal (ops.holdTag false a) [K.wire a] [K.wire a])).tgt = ((identVal (WordNode.dualWord [K.wire m])).tensor J).src := by
    simp [NVal.cupOf, identVal, RecordKit.fixedVal, NVal.tensor, hJs, WordNode.dualWord]
  refine exprTypedFrom_pushExprs r₁ es fun k hk => ?_
  have hk9 : k < 9 := hk
  interval_cases k
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 2)).tgt = (nodeValue K (r₁.pushExprs es) (n + 4)).src
    rw [v2, v4]; exact hAB
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 7)).tgt = (nodeValue K (r₁.pushExprs es) (n + 6)).src
    rw [v7, v6]; rfl

/-- **The composites of the emission at a hub of the left side, without a right wire, typecheck.** -/
theorem emitStep_typedFrom_left_none (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    {s : Record} (hP : VacProg s) {f : BVForm} (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = none)
    (hL : f.left = some m) (hmB : bank false m) :
    (emitStep ops cT false s f).1.ExprTypedFrom K s.exprs.length := by
  have hm : f.sideWire false = some m := hL
  have ho : f.sideWire (!false) = none := hR
  have hx : emitStep ops cT false s f = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops false (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm false s.exprs.length none) := by
    rw [emitStep_unfold ops cT _ s f hm, ho]
  rw [hx]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops false (cT m) n f.map b (b + 1) (b + 2) none with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf [K.wire m] := by
    rw [show n = n + 0 from rfl, v 0 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup b) = _
    simp [ENode.value, wM]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = J.tensor (identVal (WordNode.dualWord [K.wire m])) := by
    rw [v 2 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor f.map (n + 1)) = _
    simp only [ENode.value]
    rw [old, pre 2 (by simp [es, emitNodes]) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf [K.wire m]) (J.tensor (identVal (WordNode.dualWord [K.wire m]))) := by
    rw [v 3 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.mcomp n (n + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by simp [es, emitNodes]) _ (by omega), pre 3 (by simp [es, emitNodes]) _ (by omega), v0, v2]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = NVal.smul (K.const (cT m))
      (NVal.comp K.A.dim (NVal.cupOf [K.wire m]) (J.tensor (identVal (WordNode.dualWord [K.wire m])))) := by
    rw [v 4 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.scalar (cT m) (n + 3)) = _
    simp only [ENode.value]
    rw [pre 4 (by simp [es, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = K.fixedVal ops.unitTag [] [] := by
    rw [v 5 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed ops.unitTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left) (by rw [hR]; intro y hy; cases hy) (by rw [hL]; intro y hy; cases hy; exact hmB)).2, hR, hL]; rfl
  have hAB : (NVal.cupOf [K.wire m]).tgt = (J.tensor (identVal (WordNode.dualWord [K.wire m]))).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJs, WordNode.dualWord]
  refine exprTypedFrom_pushExprs r₁ es fun k hk => ?_
  have hk7 : k < 7 := hk
  interval_cases k
  · exact trivial
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) n).tgt = (nodeValue K (r₁.pushExprs es) (n + 2)).src
    rw [v0, v2]; exact hAB
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 5)).tgt = (nodeValue K (r₁.pushExprs es) (n + 4)).src
    rw [v5, v4]; rfl

/-- **The composites of the emission at a hub of the right side, without a left wire, typecheck.** -/
theorem emitStep_typedFrom_right_none (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ)
    {s : Record} (hP : VacProg s) {f : BVForm} (hf : s.FormSoundAt K Kt f) {m : ℕ} (hR : f.right = some m)
    (hL : f.left = none) (hmB : bank true m) :
    (emitStep ops cT true s f).1.ExprTypedFrom K s.exprs.length := by
  have hm : f.sideWire true = some m := hR
  have ho : f.sideWire (!true) = none := hL
  have hx : emitStep ops cT true s f = ((s.vacPushWords (emitWords K s.program.length m none)).pushExprs
      (emitNodes ops true (cT m) s.exprs.length f.map s.program.length (s.program.length + 1)
        (s.program.length + 2) none), emitForm true s.exprs.length none) := by
    rw [emitStep_unfold ops cT _ s f hm, ho]
  rw [hx]
  set r₁ := s.vacPushWords (emitWords K s.program.length m none) with hr₁
  set n := s.exprs.length with hn
  set b := s.program.length with hb
  set J := nodeValue K s f.map with hJdef
  set es := emitNodes ops true (cT m) n f.map b (b + 1) (b + 2) none with hes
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
  have v0 : nodeValue K (r₁.pushExprs es) n = NVal.cupOf (WordNode.dualWord [K.wire m]) := by
    rw [show n = n + 0 from rfl, v 0 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.cup (b + 1)) = _
    simp [ENode.value, wD]
  have v1 : nodeValue K (r₁.pushExprs es) (n + 1) = identVal (WordNode.dualWord [K.wire m]) := by
    rw [v 1 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.ident (b + 1)) = _
    simp [ENode.value, wD, identVal]
  have v2 : nodeValue K (r₁.pushExprs es) (n + 2) = (identVal (WordNode.dualWord [K.wire m])).tensor J := by
    rw [v 2 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 2))) (ENode.mtensor (n + 1) f.map) = _
    simp only [ENode.value]
    rw [old, pre 2 (by simp [es, emitNodes]) _ (by omega), v1]
  have v3 : nodeValue K (r₁.pushExprs es) (n + 3) = NVal.comp K.A.dim (NVal.cupOf (WordNode.dualWord [K.wire m])) ((identVal (WordNode.dualWord [K.wire m])).tensor J) := by
    rw [v 3 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 3))) (ENode.mcomp n (n + 2)) = _
    simp only [ENode.value]
    rw [pre 3 (by simp [es, emitNodes]) _ (by omega), pre 3 (by simp [es, emitNodes]) _ (by omega), v0, v2]
  have v4 : nodeValue K (r₁.pushExprs es) (n + 4) = NVal.smul (K.const (cT m))
      (NVal.comp K.A.dim (NVal.cupOf (WordNode.dualWord [K.wire m])) ((identVal (WordNode.dualWord [K.wire m])).tensor J)) := by
    rw [v 4 (by simp [es, emitNodes])]
    show ENode.value K r₁.program (nodeValue K (r₁.pushExprs (es.take 4))) (ENode.scalar (cT m) (n + 3)) = _
    simp only [ENode.value]
    rw [pre 4 (by simp [es, emitNodes]) _ (by omega), v3]
  have v5 : nodeValue K (r₁.pushExprs es) (n + 5) = K.fixedVal ops.unitTag [] [] := by
    rw [v 5 (by simp [es, emitNodes])]
    show ENode.value K r₁.program _ (ENode.fixed ops.unitTag [] []) = _
    simp [ENode.value, legWord, RecordKit.fixedVal]
  have hJs : J.src = [K.wire m] := by
    rw [hJdef, hf.2.2.1, (vacBaseOf_shape ops (R := f.right) (L := f.left) (by rw [hR]; intro y hy; cases hy; exact hmB) (by rw [hL]; intro y hy; cases hy)).2, hR, hL]; rfl
  have hAB : (NVal.cupOf (WordNode.dualWord [K.wire m])).tgt = ((identVal (WordNode.dualWord [K.wire m])).tensor J).src := by
    simp [NVal.cupOf, identVal, NVal.tensor, hJs, WordNode.dualWord]
  refine exprTypedFrom_pushExprs r₁ es fun k hk => ?_
  have hk7 : k < 7 := hk
  interval_cases k
  · exact trivial
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) n).tgt = (nodeValue K (r₁.pushExprs es) (n + 2)).src
    rw [v0, v2]; exact hAB
  · exact trivial
  · exact trivial
  · show (nodeValue K (r₁.pushExprs es) (n + 5)).tgt = (nodeValue K (r₁.pushExprs es) (n + 4)).src
    rw [v5, v4]; rfl

/-- **The emission keeps the record typechecked at its composites**, and referring backwards. -/
theorem emitStep_exprTyped (hK : K.DetachedLocal) (ops : KitFormOps K Kt letters bank Gen) (cT : ℕ → ℕ) (side : Bool)
    {s : Record} (hO : OldExprs K s) (hT : s.ExprTyped K) (hBk : s.ExprsBackward) {f : BVForm}
    (hf : s.FormSoundAt K Kt f) (hR : OptBank bank true f.right) (hL : OptBank bank false f.left)
    (hne : f.node ≠ f.map) :
    (emitStep ops cT side s f).1.ExprTyped K ∧ (emitStep ops cT side s f).1.ExprsBackward := by
  have hP : VacProg s := ⟨hO.backward, hO.below⟩
  obtain ⟨es, hes, hsr⟩ := emitStep_stepRefs ops cT side s f hf.2.1 hne
  refine ⟨?_, exprsBackward_of_stepRefs hBk hes hsr⟩
  cases hw : f.sideWire side with
  | none =>
    have : emitStep ops cT side s f = (s, f) := by unfold emitStep; rw [hw]
    rw [this]; exact hT
  | some m =>
    obtain ⟨⟨mm, pp, -⟩, ⟨ee, qq, -, -⟩⟩ := emitStep_grow ops cT side s f
    refine exprTyped_extend_of hO ⟨⟨mm, pp⟩, ⟨ee, qq⟩⟩ hT hBk ?_
    cases side
    · have hLm : f.left = some m := hw
      cases hRo : f.right with
      | some a => exact emitStep_typedFrom_left_some hK ops cT hP hf hRo (hR a hRo) hLm (hL m hLm)
      | none => exact emitStep_typedFrom_left_none hK ops cT hP hf hRo hLm (hL m hLm)
    · have hRm : f.right = some m := hw
      cases hLo : f.left with
      | some a => exact emitStep_typedFrom_right_some hK ops cT hP hf hRm (hR m hRm) hLo (hL a hLo)
      | none => exact emitStep_typedFrom_right_none hK ops cT hP hf hRm hLo (hR m hRm)

end Emit

/-! ## The run -/

/-- **The run of the emission typechecks at its composites.** -/
theorem leafRun_exprTyped (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) {r : Record} {d : ℕ} (hO : OldExprs K r)
    (hT : r.ExprTyped K) (hBk : r.ExprsBackward) (hfne : (r.bigonForm d).node ≠ (r.bigonForm d).map)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [])
    (hlUne : ∀ x ∈ r.leafUPairs d, crossWord r.program x.1 x.2 ≠ [])
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d))
    (hneU : ∀ it ∈ TU, it.word r.program ≠ []) :
    (r.leafRun ops cT d).1.ExprTyped K := by
  -- the words of the bigon
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed _ hf.1
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed _ hf.2.1
  rw [hm] at hme; cases hme
  have hTU_in : ∀ it ∈ TU ++ Ns.flatten, it.InProgram r.program := by
    rw [← hTT]; intro it h
    rcases List.mem_append.mp h with h | h
    · exact hcon it (List.mem_append_right _ (List.mem_append_right _ h))
    · exact hcon it (List.mem_append_right _ (List.mem_append_left _ h))
  have hv : (nodeValue K r (r.bigonForm d).node).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hct, itemsWord_app, hw₁]
  have hJ : (nodeValue K r (r.bigonForm d).map).tgt =
      itemsString r.program ((r.bigonPre d).map r.wlpItemPair) ++ itemsWord r.program T₂ := by
    rw [← hmt, itemsWord_app, hw₁]
  have hRY : itemsWord r.program T₂ ++ itemsString r.program ((r.bigonPre d).map r.wlpItemPair) =
      itemsString r.program (r.leafUPairs d) ++ itemsWord r.program Ns.flatten := by
    rw [← hw₁, ← itemsWord_app, hTT, itemsWord_app, hwU]
  have hQ := onWord_itemsString hon _ hl₁
  obtain ⟨aS, aR, aL, aG, aJt, aNt, aW, aE⟩ :=
    leafAligned_spec hK hdim PL ops MC hbl ⟨hO.backward, hO.below⟩ hf hR hL hgen hl₁ hv hJ hQ hRY
  obtain ⟨tT, tO, tN, S₁, tM⟩ := wlpRotStep_exprTyped ops hrot MC hO hT hBk hf hR hL _ hl₁ hon hl₁ne hc hm hw₁ hne₁
  obtain ⟨e₁, q₁, h₁⟩ := wlpRotStep_stepRefs ops r (r.bigonForm d) ((r.bigonPre d).map r.wlpItemPair) hf.1 hf.2.1 hfne
  rw [hTT] at tN tM
  obtain ⟨b₁, o₁, -, -⟩ := wlpRotStep_progOn ops r (r.bigonForm d) _ hO.backward hon hl₁ hR hL
  set s₁ := (r.leafAligned ops d).1 with hs₁
  set f₁ := (r.leafAligned ops d).2 with hf₁
  have tO' : OldExprs K s₁ := tO
  have tT' : s₁.ExprTyped K := tT
  have tB' : s₁.ExprsBackward := exprsBackward_of_stepRefs hBk q₁ h₁
  have f₁ne : f₁.node ≠ f₁.map := h₁.formNe
  have tN' : s₁.exprLegs K f₁.node = some ([], TU ++ Ns.flatten) := tN
  have tM' : s₁.exprLegs K f₁.map = some (S₁, TU ++ Ns.flatten) := tM
  have o₁' : ProgAll (MagicBlocks.OnWord letters) s₁.program := o₁
  obtain ⟨⟨more₁, hmore₁⟩, -⟩ := aE
  have hlU₁ : ∀ x ∈ r.leafUPairs d, x.1 < s₁.program.length := fun x hx => by
    have := hlU x hx; rw [hmore₁, List.length_append]; omega
  have hTUw₁ : itemsWord s₁.program TU = itemsString s₁.program (r.leafUPairs d) := by
    rw [hmore₁, itemsWord_append_prog _ _ _ (fun it h => hTU_in it (List.mem_append_left _ h)),
      itemsString_progExt _ _ _ hlU, hwU]
  have hneU₁ : ∀ it ∈ TU, it.word s₁.program ≠ [] := fun it h => by
    rw [hmore₁, Item.word_append _ _ _ (hTU_in it (List.mem_append_left _ h))]; exact hneU it h
  have hlUne₁ : ∀ x ∈ r.leafUPairs d, crossWord s₁.program x.1 x.2 ≠ [] := fun x hx => by
    have e : crossWord s₁.program x.1 x.2 = crossWord r.program x.1 x.2 := by
      simp only [crossWord, hmore₁, WordProgram.word_append _ _ (hlU x hx)]
    rw [e]; exact hlUne x hx
  -- the emission and the last rotation
  set x₂ := emitStep ops cT (r.hubSide d) s₁ f₁ with hx₂
  obtain ⟨xT, xB⟩ := emitStep_exprTyped hK ops cT (r.hubSide d) tO' tT' tB' aS aR aL f₁ne
  have hrun : r.leafRun ops cT d = wlpRotStep ops x₂.1 x₂.2
      (r.emitMoved d (r.hubSide d) (f₁.sideWire (r.hubSide d)) (s₁.program.length + 1)) := rfl
  obtain ⟨b₂, o₂, R₂, L₂⟩ := emitStep_progOn ops cT hbl (r.hubSide d) b₁ o₁' aR aL
  rw [hrun]
  cases hw : f₁.sideWire (r.hubSide d) with
  | none =>
    have hx : x₂ = (s₁, f₁) := by show emitStep ops cT (r.hubSide d) s₁ f₁ = _; unfold emitStep; rw [hw]
    have hmv : r.emitMoved d (r.hubSide d) none (s₁.program.length + 1) = r.leafUPairs d := by
      unfold Record.emitMoved; simp
    rw [hmv, hx]
    exact (wlpRotStep_exprTyped ops hrot MC tO' tT' tB' aS aR aL (r.leafUPairs d) hlU₁ o₁' hlUne₁ tN' tM'
      hTUw₁ hneU₁).1
  | some m =>
    have hmv : r.emitMoved d (r.hubSide d) (some m) (s₁.program.length + 1) =
        (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d := by
      unfold Record.emitMoved; cases r.hubSide d <;> simp
    rw [hmv]
    have hpD : x₂.1.program.length = s₁.program.length + 2 + (f₁.sideWire (!(r.hubSide d))).toList.length := by
      show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program.length = _
      rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]
      show (s₁.program ++ _).length = _
      rw [List.length_append, emitWords_length]; omega
    have hprog₂ : x₂.1.program = s₁.program ++ emitWords K s₁.program.length m (f₁.sideWire (!(r.hubSide d))) := by
      show (emitStep ops cT (r.hubSide d) s₁ f₁).1.program = _
      rw [emitStep_unfold ops cT _ s₁ f₁ hw, Record.pushExprs_program]; rfl
    have hDw : x₂.1.program.word (s₁.program.length + 1) = WordNode.dualWord [K.wire m] := by
      rw [hprog₂]; exact emitWords_word₁ K s₁.program m _
    have hTU_in₁ : ∀ it ∈ TU ++ Ns.flatten, it.InProgram s₁.program := fun it h => by
      rw [hmore₁]; exact (hTU_in it h).append _
    have hlU₂ : ∀ x ∈ r.leafUPairs d, x.1 < x₂.1.program.length := fun x hx => by
      have := hlU₁ x hx; omega
    have hTUw₂ : itemsWord x₂.1.program TU = itemsString x₂.1.program (r.leafUPairs d) := by
      rw [hprog₂, itemsWord_append_prog _ _ _ (fun it h => hTU_in₁ it (List.mem_append_left _ h)),
        itemsString_progExt _ _ _ hlU₁, hTUw₁]
    have hneU₂ : ∀ it ∈ TU, it.word x₂.1.program ≠ [] := fun it h => by
      rw [hprog₂, Item.word_append _ _ _ (hTU_in₁ it (List.mem_append_left _ h))]; exact hneU₁ it h
    have hlUne₂ : ∀ x ∈ r.leafUPairs d, crossWord x₂.1.program x.1 x.2 ≠ [] := fun x hx => by
      have e : crossWord x₂.1.program x.1 x.2 = crossWord s₁.program x.1 x.2 := by
        simp only [crossWord, hprog₂, WordProgram.word_append _ _ (hlU₁ x hx)]
      rw [e]; exact hlUne₁ x hx
    have hDne : WordNode.dualWord [K.wire m] ≠ [] := by simp [WordNode.dualWord]
    -- the four emissions
    have key : ∀ (T₁' T₂' : List Item), OldExprs K x₂.1 → x₂.1.FormSoundAt K Kt x₂.2 →
        x₂.1.exprLegs K x₂.2.node = some ([], T₁' ++ T₂') → (∃ S', x₂.1.exprLegs K x₂.2.map = some (S', T₁' ++ T₂')) →
        itemsWord x₂.1.program T₁' = itemsString x₂.1.program
          ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d) →
        (∀ it ∈ T₁', it.word x₂.1.program ≠ []) →
        (wlpRotStep ops x₂.1 x₂.2
          ((if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d)).1.ExprTyped K := by
      intro T₁' T₂' hO₂ hS₂ hN₂ ⟨S', hM₂⟩ hw' hne'
      have hl₃ : ∀ x ∈ (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d,
          x.1 < x₂.1.program.length := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx; show s₁.program.length + 1 < _; omega
          · simp at hx
        · exact hlU₂ x hx
      have hl₃ne : ∀ x ∈ (if r.hubSide d then [(s₁.program.length + 1, false)] else []) ++ r.leafUPairs d,
          crossWord x₂.1.program x.1 x.2 ≠ [] := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · split at hx
          · simp only [List.mem_singleton] at hx; subst hx
            simp only [crossWord, Bool.false_eq_true, ite_false, hDw]; exact hDne
          · simp at hx
        · exact hlUne₂ x hx
      exact (wlpRotStep_exprTyped ops hrot MC hO₂ xT xB hS₂ R₂ L₂ _ hl₃ o₂ hl₃ne hN₂ hM₂ hw' hne').1
    have hDit : (Item.node (s₁.program.length + 1) false).word x₂.1.program = WordNode.dualWord [K.wire m] := hDw
    have hcrossD : crossWord x₂.1.program (s₁.program.length + 1) false = WordNode.dualWord [K.wire m] := by
      simp only [crossWord, Bool.false_eq_true, ite_false, hDw]
    cases hs : r.hubSide d
    · -- the left side
      rw [hs] at hw R₂ L₂ key
      have ex : x₂ = emitStep ops cT false s₁ f₁ := by rw [hx₂, hs]
      rw [ex] at key ⊢
      have hLm : f₁.left = some m := hw
      simp only [Bool.false_eq_true, ite_false, List.nil_append] at key ⊢
      cases hRo : f₁.right with
      | some a =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_left_some_typed hK hdim PL ops MC hbl cT tO' aS hRo (aR a hRo) hLm
          (aL m hLm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_left_some hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRo (aR a hRo)
          hLm (aL m hLm) aG
        rw [List.append_assoc] at e₂ e₃
        have := key TU (Ns.flatten ++ [Item.node (s₁.program.length + 1) false]) e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hTUw₂) (by rw [← ex]; exact hneU₂)
        exact this
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_left_none_typed hK hdim PL ops MC hbl cT tO' aS hRo hLm
          (aL m hLm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_left_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRo
          hLm (aL m hLm) aG
        rw [List.append_assoc] at e₂ e₃
        have := key TU (Ns.flatten ++ [Item.node (s₁.program.length + 1) false]) e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hTUw₂) (by rw [← ex]; exact hneU₂)
        exact this
    · -- the right side
      rw [hs] at hw R₂ L₂ key
      have ex : x₂ = emitStep ops cT true s₁ f₁ := by rw [hx₂, hs]
      rw [ex] at key ⊢
      have hRm : f₁.right = some m := hw
      simp only [ite_true] at key ⊢
      have hw' : itemsWord x₂.1.program ([Item.node (s₁.program.length + 1) false] ++ TU) =
          itemsString x₂.1.program ([(s₁.program.length + 1, false)] ++ r.leafUPairs d) := by
        rw [itemsWord_app, hTUw₂]
        simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, itemsString, List.cons_append,
          List.nil_append, hDit, hcrossD]
      have hne' : ∀ it ∈ [Item.node (s₁.program.length + 1) false] ++ TU, it.word x₂.1.program ≠ [] := by
        intro it h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_singleton] at h; subst h; rw [hDit]; exact hDne
        · exact hneU₂ it h
      cases hLo : f₁.left with
      | some a =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_right_some_typed hK hdim PL ops MC hbl cT tO' aS hRm (aR m hRm) hLo
          (aL a hLo) aG tM'
        obtain ⟨xS, -⟩ := emitStep_right_some hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRm (aR m hRm)
          hLo (aL a hLo) aG
        rw [← List.append_assoc] at e₂ e₃
        have := key ([Item.node (s₁.program.length + 1) false] ++ TU) Ns.flatten e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hw') (by rw [← ex]; exact hne')
        exact this
      | none =>
        obtain ⟨e₁, e₂, S', e₃⟩ := emitStep_right_none_typed hK hdim PL ops MC hbl cT tO' aS hRm hLo
          (aR m hRm) aG tM'
        obtain ⟨xS, -⟩ := emitStep_right_none hK hdim PL ops MC hbl cT ⟨tO'.backward, tO'.below⟩ aS hRm hLo
          (aR m hRm) aG
        rw [← List.append_assoc] at e₂ e₃
        have := key ([Item.node (s₁.program.length + 1) false] ++ TU) Ns.flatten e₁ xS e₂ ⟨S', e₃⟩
          (by rw [← ex]; exact hw') (by rw [← ex]; exact hne')
        exact this


/-- **The composites of the emitted vector typecheck** on the record with the emitted vector (`LeafTypedLaw`). -/
theorem leafEmission_typedLaw (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true) (MC : MapClosure K.A.dim letters Gen)
    (hbl : ∀ s b, bank s b → (K.wire b).1 ∈ letters) (cT : ℕ → ℕ) (dT : Bool → ℕ → ℕ) {r : Record} {d : ℕ} (hO : OldExprs K r)
    (hT : r.ExprTyped K) (hBk : r.ExprsBackward) (hfne : (r.bigonForm d).node ≠ (r.bigonForm d).map)
    (hf : r.FormSoundAt K Kt (r.bigonForm d)) (hR : OptBank bank true (r.bigonForm d).right)
    (hL : OptBank bank false (r.bigonForm d).left) (hgen : Gen (nodeValue K r (r.bigonForm d).map))
    (hon : ProgAll (MagicBlocks.OnWord letters) r.program)
    (hl₁ : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, x.1 < r.program.length)
    (hlU : ∀ x ∈ r.leafUPairs d, x.1 < r.program.length)
    (hl₁ne : ∀ x ∈ (r.bigonPre d).map r.wlpItemPair, crossWord r.program x.1 x.2 ≠ [])
    (hlUne : ∀ x ∈ r.leafUPairs d, crossWord r.program x.1 x.2 ≠ [])
    {S T₁ T₂ TU : List Item} {Ns : List (List Item)}
    (hc : r.exprLegs K (r.bigonForm d).node = some ([], T₁ ++ T₂))
    (hm : r.exprLegs K (r.bigonForm d).map = some (S, T₁ ++ T₂)) (hTT : T₂ ++ T₁ = TU ++ Ns.flatten)
    (hw₁ : itemsWord r.program T₁ = itemsString r.program ((r.bigonPre d).map r.wlpItemPair))
    (hne₁ : ∀ it ∈ T₁, it.word r.program ≠ [])
    (hwU : itemsWord r.program TU = itemsString r.program (r.leafUPairs d))
    (hneU : ∀ it ∈ TU, it.word r.program ≠ []) :
    LeafTypedLaw K (leafEmission ops cT dT) r d := by
  have hE := leafRun_exprTyped hK hdim PL ops hrot MC hbl cT hO hT hBk hfne hf hR hL hgen hon hl₁ hlU hl₁ne hlUne hc hm
    hTT hw₁ hne₁ hwU hneU
  obtain ⟨⟨more, hmore, -⟩, ⟨es, hes, -⟩⟩ := leafRun_grow ops cT r d
  obtain ⟨hp, he⟩ := leafEmission_with ops cT dT r d ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩
  have hT' : (r.wlpS₀ (leafEmission ops cT dT) d).ExprTyped K := exprTyped_congr_wlp (nodeValue_congr_wlp hp he) he hE
  exact ⟨fun i hi _ => hT' i hi⟩

end SymPlGH.Paper.Section14Record
