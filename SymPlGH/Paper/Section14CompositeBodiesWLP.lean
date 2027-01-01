module

public import SymPlGH.Paper.Section14CompositeBodiesJuxt
public import SymPlGH.Paper.Section14RecordMoveWLPEmission
public import SymPlGH.Paper.Section14RecordEntranceFacesWords
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceNodes

/-!
# The constructions (C1) along the steps of the unshaded doubled leaf (Lemma 14.11; Section 14.10, Lemma 14.43)

The content of the face beyond an unshaded doubled leaf is written by rotations of the content with its form
(`wlpRotStep`), the emitted vector (`leafRun`), the juxtaposition with the gathering map (`wlpJuxtStep`) and the
closing along `U` (`wlpCloseStep`). The emission (`emitStep`) writes two critical nodes: the composite of the placed
cup with the tensor product of the identity of the dual of the exposed wire and the map of the aligned form, whose
construction (C1) has at most one disc and two strings of legs, those of the map and of the wire, each of at most `c`
letters when every wire of the kit spells at most `c` letters (`pBGrow_emitStep`); and the bent map applied to the
base vector, whose construction is the one disc of the bent map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Decision.Even.Open (OpenKit)

variable {P : PlusData} {Cat : PlusCatalogue P} {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {K : RecordKit}
  {Dc Bc Lc c : ℕ}
variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

private theorem pushNodeS_grows (ws : WordProgram) (acc : Option ℕ) (p : ℕ) (inv : Bool) :
    ∃ more, (pushNodeS ws acc p inv).2 = ws ++ more := by
  cases acc <;> cases inv <;> simp [pushNodeS]

private theorem pushAll_grows (ws : WordProgram) : ∀ l : List (ℕ × Bool), ∃ more, (pushAll ws l).2 = ws ++ more
  | [] => ⟨[], by simp [pushAll]⟩
  | x :: xs => by
      obtain ⟨m, hm⟩ := pushAll_grows ws xs
      obtain ⟨m', hm'⟩ := pushNodeS_grows (pushAll ws xs).2 (pushAll ws xs).1 x.1 x.2
      exact ⟨m ++ m', by simp only [pushAll]; rw [hm', hm, List.append_assoc]⟩

theorem pBGrow_wlpRotStep (s : Record) (fm : BVForm) :
    ∀ l : List (ℕ × Bool), PBGrow Cat leg K Dc Bc Lc c (s, fm) (wlpRotStep ops s fm l)
  | [] => PBGrow.refl _
  | x :: l => (pBGrow_program (s, fm) _ (pushAll_grows _ _)).trans (pBGrow_rotStep ops _ _ _)

theorem pBGrow_wlpCloseStep (s : Record) (fm : BVForm) (pos : ℕ) :
    ∀ o : Option (ℕ × ℕ × Bool), PBGrow Cat leg K Dc Bc Lc c (s, fm) (wlpCloseStep s fm pos o)
  | none => PBGrow.refl _
  | some (_, p, inv) => by
      have h₀ : PBGrow Cat leg K Dc Bc Lc c (s, fm)
          ((if inv then s else ({ s with program := s.program ++ [.dual p] } : Record)), fm) := by
        split
        · exact PBGrow.refl _
        · exact pBGrow_program (s, fm) _ ⟨_, rfl⟩
      exact h₀.trans (pBGrow_closeStep pos _ _)

theorem pBGrow_wlpJuxtStep (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) (s : Record)
    (f₁ f₂ : BVForm) (hf₂ : Record.MapShape Cat c s f₂.map) :
    PBGrow Cat leg K Dc Bc Lc c (s, f₁) (wlpJuxtStep ops s f₁ f₂) :=
  pBGrow_slJuxtStep ops hD hB hL f₂ (s, f₁) hf₂

/-- The construction of an identity: one string of the letters of its node. -/
theorem envAt_ident_size {R : Record} {k i p : ℕ} (he : R.exprs[i]? = some (.ident p))
    (hc : (Cat.flatW (R.program.word p)).length ≤ c) {b : Body Letter (Piece P)}
    (h : (env_at Cat leg K R k i).body = some b) : Body.Size 0 1 c b := by
  by_cases hi : i < k
  · rw [env_at, if_pos hi, partsAt_eq Cat leg K R i (lt_of_getElem?_some he)] at h
    simp only [getElem_of_getElem?_some he, nodeParts, Option.some.injEq] at h
    subst h
    exact (Body.size_leg _).mono le_rfl le_rfl hc
  · rw [env_at, if_neg hi] at h; cases h

/-- **A composite with a tensor product of an identity of at most `c` letters and a map of the shape is checked.** -/
theorem bodyOK_mcomp_ident (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) {R : Record}
    {j a k i f p : ℕ} (side : Bool) (he : R.exprs[j]? = some (.mcomp a k))
    (hk : R.exprs[k]? = some (if side then .mtensor i f else .mtensor f i)) (hi : R.exprs[i]? = some (.ident p))
    (hc : (Cat.flatW (R.program.word p)).length ≤ c) (hf : Record.MapShape Cat c R f)
    (hlt : ∀ i, i < j → Record.BodyOK Cat leg K Dc Bc Lc R i) : Record.BodyOK Cat leg K Dc Bc Lc R j := by
  refine bodyOK_mcomp he hlt fun bb e => ?_
  by_cases hkj : k < j
  · rw [env_at, if_pos hkj] at e
    cases side
    · obtain ⟨ba, bb', e1, e2, rfl⟩ := body_mtensor hk e
      have s := (envAt_size hf e1).append (envAt_ident_size hi hc e2)
      exact s.fine.mono (by omega) (by omega) (by omega)
    · obtain ⟨ba, bb', e1, e2, rfl⟩ := body_mtensor hk e
      have s := (envAt_ident_size hi hc e1).append (envAt_size hf e2)
      exact s.fine.mono (by omega) (by omega) (by omega)
  · rw [env_at, if_neg hkj] at e; cases e

/-- **A map of the shape applied to a node is checked.** -/
theorem bodyOK_apply_shape (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc) {R : Record} {j m a : ℕ}
    (he : R.exprs[j]? = some (.apply m a)) (hm : Record.MapShape Cat c R m) : Record.BodyOK Cat leg K Dc Bc Lc R j :=
  bodyOK_apply he fun bb e => ((envAt_size hm e).fine).mono (by omega) (by omega) (by omega)

/-- **The emission grows the node with its form**, when every wire of the kit spells at most `c` letters. -/
theorem pBGrow_emitStep (hD : 2 + 2 * c ≤ Dc) (hB : 2 + 2 * c ≤ Bc) (hL : 2 * c ≤ Lc)
    (hw : ∀ w, (Cat.wl (K.wire w)).length ≤ c) (cT : ℕ → ℕ) (side : Bool) (s : Record) (f : BVForm) :
    PBGrow Cat leg K Dc Bc Lc c (s, f) (emitStep ops cT side s f) := by
  unfold emitStep
  split
  · exact PBGrow.refl _
  next m hm =>
  generalize ho : f.sideWire (!side) = o
  set n := s.exprs.length
  set b := s.program.length
  set s' := (({ s with program := s.program ++ emitWords K b m o } : Record).pushExprs
      (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) o))
  have hn : s'.exprs = s.exprs ++ emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) o := Record.pushExprs_exprs _ _
  have hp : s'.program = s.program ++ emitWords K b m o := by simp [s', Record.pushExprs_program]
  have hx : s.Extends s' := ⟨⟨_, hp⟩, ⟨_, hn⟩⟩
  have hD' : ∀ Rf, s'.Extends Rf → (Cat.flatW (Rf.program.word (b + 1))).length ≤ c := by
    intro Rf hR
    have hlt1 : b + 1 < (s.program ++ emitWords K b m o).length := by simp [emitWords, b]
    have hlt0 : b < (s.program ++ emitWords K b m o).length := by simp [emitWords, b]
    rw [extends_word hR (by rw [hp]; exact hlt1), hp,
      efWord_dual _ _ hlt1 b (by omega) (by simp [emitWords, b, List.getElem_append_right]),
      efWord_letter _ _ hlt0 (K.wire m).1 (K.wire m).2 (by simp [emitWords, b, List.getElem_append_right]), length_flatW_dualWord]
    simpa [PlusCatalogue.flatW] using hw m
  refine ⟨hx, formShape_of_forms hx fun h hh => Or.inl (by simpa [s', Record.pushExprs_forms] using hh),
    fun _ => ?_, fun Rf hR _ hmf => ?_⟩
  · cases o with
    | some a =>
      have a5 : s'.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)) := by
        have := at_new hn (extends_refl _) (i := 5) (by cases side <;> simp [emitNodes])
        cases side <;> simpa [emitNodes] using this
      have a6 : s'.exprs[n + 6]? = some (.scalar (cT m) (n + 5)) := by
        have := at_new hn (extends_refl _) (i := 6) (by cases side <;> simp [emitNodes])
        cases side <;> simpa [emitNodes] using this
      have h6 : Record.MapShape Cat c s' (n + 6) := .scalar a6 (by omega) (.one a5 trivial)
      cases side <;> exact h6
    | none =>
      have a3 : s'.exprs[n + 3]? = some (.mcomp n (n + 2)) := by
        have := at_new hn (extends_refl _) (i := 3) (by cases side <;> simp [emitNodes])
        cases side <;> simpa [emitNodes] using this
      have a4 : s'.exprs[n + 4]? = some (.scalar (cT m) (n + 3)) := by
        have := at_new hn (extends_refl _) (i := 4) (by cases side <;> simp [emitNodes])
        cases side <;> simpa [emitNodes] using this
      exact (.scalar a4 (by omega) (.one a3 trivial) : Record.MapShape Cat c s' (n + 4))
  · have hR' := extends_trans hx hR
    have hmR := hmf.extend hR'
    have hpD := hD' Rf hR
    cases o with
    | some a =>
      have hat := fun i (hi : i < 9) => at_new hn hR (i := i) (by cases side <;> simp [emitNodes] <;> omega)
      have a3 : Rf.exprs[n + 3]? = some (.ident (b + 1)) := by cases side <;> simpa [emitNodes] using hat 3 (by omega)
      have a4 : Rf.exprs[n + 4]? = some (if side then .mtensor (n + 3) f.map else .mtensor f.map (n + 3)) := by
        cases side <;> simpa [emitNodes] using hat 4 (by omega)
      have a5 : Rf.exprs[n + 5]? = some (.mcomp (n + 2) (n + 4)) := by
        cases side <;> simpa [emitNodes] using hat 5 (by omega)
      have a6 : Rf.exprs[n + 6]? = some (.scalar (cT m) (n + 5)) := by
        cases side <;> simpa [emitNodes] using hat 6 (by omega)
      have a8 : Rf.exprs[n + 8]? = some (.apply (n + 6) (n + 7)) := by
        cases side <;> simpa [emitNodes] using hat 8 (by omega)
      intro j hj1 hj2 hlt e he hce
      rw [hn] at hj2
      have hl : (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) (some a)).length = 9 := by
        cases side <;> simp [emitNodes]
      simp only [List.length_append, hl] at hj2
      have hj1' : n ≤ j := hj1
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 ∨ j = n + 7 ∨
          j = n + 8 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact bodyOK_mcomp_ident hD hB hL side a5 a4 a3 hpD hmR hlt
        | exact bodyOK_apply_shape hD hB hL a8 (.scalar a6 (by omega) (.one a5 trivial))
        | (have h' := hat 0 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 1 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 2 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 3 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 4 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 5 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 6 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 7 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 8 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
    | none =>
      have hat := fun i (hi : i < 7) => at_new hn hR (i := i) (by cases side <;> simp [emitNodes] <;> omega)
      have a1 : Rf.exprs[n + 1]? = some (.ident (b + 1)) := by cases side <;> simpa [emitNodes] using hat 1 (by omega)
      have a2 : Rf.exprs[n + 2]? = some (if side then .mtensor (n + 1) f.map else .mtensor f.map (n + 1)) := by
        cases side <;> simpa [emitNodes] using hat 2 (by omega)
      have a3 : Rf.exprs[n + 3]? = some (.mcomp n (n + 2)) := by
        cases side <;> simpa [emitNodes] using hat 3 (by omega)
      have a4 : Rf.exprs[n + 4]? = some (.scalar (cT m) (n + 3)) := by
        cases side <;> simpa [emitNodes] using hat 4 (by omega)
      have a6 : Rf.exprs[n + 6]? = some (.apply (n + 4) (n + 5)) := by
        cases side <;> simpa [emitNodes] using hat 6 (by omega)
      intro j hj1 hj2 hlt e he hce
      rw [hn] at hj2
      have hl : (emitNodes ops side (cT m) n f.map b (b + 1) (b + 2) none).length = 7 := by
        cases side <;> simp [emitNodes]
      simp only [List.length_append, hl] at hj2
      have hj1' : n ≤ j := hj1
      have : j = n ∨ j = n + 1 ∨ j = n + 2 ∨ j = n + 3 ∨ j = n + 4 ∨ j = n + 5 ∨ j = n + 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact bodyOK_mcomp_ident hD hB hL side a3 a2 a1 hpD hmR hlt
        | exact bodyOK_apply_shape hD hB hL a6 (.scalar a4 (by omega) (.one a3 trivial))
        | (have h' := hat 0 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 1 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 2 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 3 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 4 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 5 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)
        | (have h' := hat 6 (by omega)
           try simp only [Nat.add_zero] at h'
           rw [he, Option.some.injEq] at h'
           subst h'
           cases side <;> simp [emitNodes, ENode.BCritical] at hce)

end SymPlGH.Paper.Section14Composite
