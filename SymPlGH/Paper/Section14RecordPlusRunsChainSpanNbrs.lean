module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpanIndex
public import SymPlGH.Paper.Section14RecordPlusRunsChainLetterPaths
public import SymPlGH.Paper.Section14RecordPlusRunsChainDeg
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables
public import SymPlGH.Paper.Section14RecordPlusRunsStarts

/-!
# The neighbours of a letter of a compressed expression (Section 14.10, Lemma 14.47; Lemma 14.37)

The joins of a letter `x` are found without listing the letters of the expression (`spanNbrs`): at every composite
the places of `x` at the target of its first arm and at the source of its second (`spanTgtIdx`, `spanSrcIdx`), with
the letter at the same place of the other side, a band step forwards or backwards whose index is the place of the
composite in `compPairs` (`bandNbrs`); in its own leaf, the continuation of a crossing where it passes (`plusPasses`)
and the passage of a reader from its target to its source (`leafNbrs`).

Every listed neighbour is a step of a chain, forwards or backwards, or the passage of a reader (`spanNbrs_sound`),
and so a join (`spanNbrs_join`); every join is listed, except the continuations of crossings that do not pass and the
passage of a reader from its source (`spanNbrs_complete`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bands

variable {n : ℕ} {S : CouponSignature n} (ws : WordProgram)

/-- The number of composites of an expression. -/
def nComp : CExpr S → ℕ
  | .comp f g => 1 + nComp f + nComp g
  | .tensor f g => nComp f + nComp g
  | _ => 0

theorem length_compPairs : ∀ (c : CExpr S) (o : ℕ), (compPairs ws c o).length = nComp c
  | .comp f g, o => by simp [compPairs, nComp, length_compPairs f, length_compPairs g]; omega
  | .tensor f g, o => by simp [compPairs, nComp, length_compPairs f, length_compPairs g]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => rfl

/-- **The band neighbours of a letter**: `(y, i, k, true)` when the composite `base + i` reads `x` at the place `k` of
the target of its first arm and `y` at the same place of the source of its second, `(y, i, k, false)` the other way
round. -/
def bandNbrs : CExpr S → ℕ → ℕ → ℕ × ℕ → List ((ℕ × ℕ) × ℕ × ℕ × Bool)
  | .comp f g, o, base, x =>
      ((spanTgtIdx ws f o x).filterMap fun kb =>
          (spanSrcAt ws g (o + leafCount f) kb.1).map fun y => (y.1, base, kb.1, true)) ++
        ((spanSrcIdx ws g (o + leafCount f) x).filterMap fun kb =>
          (spanTgtAt ws f o kb.1).map fun y => (y.1, base, kb.1, false)) ++
        bandNbrs f o (base + 1) x ++ bandNbrs g (o + leafCount f) (base + 1 + nComp f) x
  | .tensor f g, o, base, x => bandNbrs f o base x ++ bandNbrs g (o + leafCount f) (base + nComp f) x
  | _, _, _, _ => []

theorem getElem?_map_fst_eq {l : List ((ℕ × ℕ) × Bool)} {k : ℕ} {x : ℕ × ℕ} :
    (l.map Prod.fst)[k]? = some x ↔ ∃ b, l[k]? = some (x, b) := by
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨⟨x', b⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    simp only at h2; subst h2
    exact ⟨b, h1⟩
  · rintro ⟨b, h⟩
    rw [h]; rfl

theorem tgt_at_iff (f : CExpr S) (o k : ℕ) (x : ℕ × ℕ) :
    ((runTgt ws f o).map Prod.fst)[k]? = some x ↔ ∃ b, spanTgtAt ws f o k = some (x, b) := by
  rw [getElem?_map_fst_eq]; simp only [spanTgtAt_eq]

theorem src_at_iff (g : CExpr S) (o k : ℕ) (x : ℕ × ℕ) :
    ((runSrc ws g o).map Prod.fst)[k]? = some x ↔ ∃ b, spanSrcAt ws g o k = some (x, b) := by
  rw [getElem?_map_fst_eq]; simp only [spanSrcAt_eq]

/-- **The band neighbours are bands.** -/
theorem bandNbrs_sound : ∀ (c : CExpr S) (o base : ℕ) (x y : ℕ × ℕ) (i k : ℕ) (d : Bool),
    (y, i, k, d) ∈ bandNbrs ws c o base x → base ≤ i ∧ ∃ Tl Sr, (compPairs ws c o)[i - base]? = some (Tl, Sr) ∧
      (if d then Tl[k]? = some x ∧ Sr[k]? = some y else Tl[k]? = some y ∧ Sr[k]? = some x)
  | .comp f g, o, base, x, y, i, k, d, h => by
      simp only [bandNbrs, List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ((⟨kb, hkb, z, hz, rfl, rfl, rfl, rfl⟩ | ⟨kb, hkb, z, hz, rfl, rfl, rfl, rfl⟩) | h) | h
      · refine ⟨le_rfl, (runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst,
          by simp [compPairs], ?_⟩
        simp only [↓reduceIte]
        refine ⟨(tgt_at_iff ws f o _ x).mpr ⟨kb.2, (mem_spanTgtIdx ws f o x kb.1 kb.2).mp hkb⟩,
          (src_at_iff ws g _ _ _).mpr ⟨z.2, hz⟩⟩
      · refine ⟨le_rfl, (runTgt ws f o).map Prod.fst, (runSrc ws g (o + leafCount f)).map Prod.fst,
          by simp [compPairs], ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨(tgt_at_iff ws f o _ _).mpr ⟨z.2, hz⟩,
          (src_at_iff ws g _ _ x).mpr ⟨kb.2, (mem_spanSrcIdx ws g _ x kb.1 kb.2).mp hkb⟩⟩
      · obtain ⟨hb, Tl, Sr, hi, hd⟩ := bandNbrs_sound f o (base + 1) x y i k d h
        refine ⟨by omega, Tl, Sr, ?_, hd⟩
        rw [show i - base = (i - (base + 1)) + 1 by omega]
        simp only [compPairs, List.getElem?_cons_succ]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
        exact hi
      · obtain ⟨hb, Tl, Sr, hi, hd⟩ := bandNbrs_sound g _ (base + 1 + nComp f) x y i k d h
        refine ⟨by omega, Tl, Sr, ?_, hd⟩
        rw [show i - base = ((compPairs ws f o).length + (i - (base + 1 + nComp f))) + 1 by
          rw [length_compPairs]; omega]
        simp only [compPairs, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hi
  | .tensor f g, o, base, x, y, i, k, d, h => by
      simp only [bandNbrs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨hb, Tl, Sr, hi, hd⟩ := bandNbrs_sound f o base x y i k d h
        refine ⟨hb, Tl, Sr, ?_, hd⟩
        simp only [compPairs]
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
        exact hi
      · obtain ⟨hb, Tl, Sr, hi, hd⟩ := bandNbrs_sound g _ (base + nComp f) x y i k d h
        refine ⟨by omega, Tl, Sr, ?_, hd⟩
        rw [show i - base = (compPairs ws f o).length + (i - (base + nComp f)) by rw [length_compPairs]; omega]
        simp only [compPairs]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hi
  | .occ _, _, _, _, _, _, _, _, h | .read _, _, _, _, _, _, _, _, h | .select _, _, _, _, _, _, _, _, h
  | .table _ _ _, _, _, _, _, _, _, _, h | .identity _, _, _, _, _, _, _, _, h | .cup _, _, _, _, _, _, _, _, h
  | .cap _, _, _, _, _, _, _, _, h => by simp [bandNbrs] at h

/-- **Every band is listed**, from either of its letters. -/
theorem bandNbrs_complete : ∀ (c : CExpr S) (o base : ℕ) (i : ℕ) (Tl Sr : List (ℕ × ℕ)),
    (compPairs ws c o)[i]? = some (Tl, Sr) → ∀ (k : ℕ) (x y : ℕ × ℕ), Tl[k]? = some x → Sr[k]? = some y →
      (y, base + i, k, true) ∈ bandNbrs ws c o base x ∧ (x, base + i, k, false) ∈ bandNbrs ws c o base y
  | .comp f g, o, base, i, Tl, Sr, h, k, x, y, hx, hy => by
      simp only [bandNbrs, List.mem_append, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
      rcases i with _ | i
      · simp only [compPairs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨b, hb⟩ := (tgt_at_iff ws f o k x).mp hx
        obtain ⟨b', hb'⟩ := (src_at_iff ws g _ k y).mp hy
        refine ⟨Or.inl (Or.inl (Or.inl ⟨(k, b), (mem_spanTgtIdx ws f o x k b).mpr hb, (y, b'), hb', by simp⟩)),
          Or.inl (Or.inl (Or.inr ⟨(k, b'), (mem_spanSrcIdx ws g _ y k b').mpr hb', (x, b), hb, by simp⟩))⟩
      · simp only [compPairs, List.getElem?_cons_succ] at h
        rcases Nat.lt_or_ge i (compPairs ws f o).length with hi | hi
        · rw [List.getElem?_append_left hi] at h
          obtain ⟨h1, h2⟩ := bandNbrs_complete f o (base + 1) i Tl Sr h k x y hx hy
          rw [show base + (i + 1) = base + 1 + i by omega]
          exact ⟨Or.inl (Or.inr h1), Or.inl (Or.inr h2)⟩
        · rw [List.getElem?_append_right hi] at h
          obtain ⟨h1, h2⟩ := bandNbrs_complete g _ (base + 1 + nComp f) _ Tl Sr h k x y hx hy
          rw [length_compPairs] at h1 h2 hi
          rw [show base + (i + 1) = base + 1 + nComp f + (i - nComp f) by omega]
          exact ⟨Or.inr h1, Or.inr h2⟩
  | .tensor f g, o, base, i, Tl, Sr, h, k, x, y, hx, hy => by
      simp only [bandNbrs, List.mem_append]
      simp only [compPairs] at h
      rcases Nat.lt_or_ge i (compPairs ws f o).length with hi | hi
      · rw [List.getElem?_append_left hi] at h
        obtain ⟨h1, h2⟩ := bandNbrs_complete f o base i Tl Sr h k x y hx hy
        exact ⟨Or.inl h1, Or.inl h2⟩
      · rw [List.getElem?_append_right hi] at h
        obtain ⟨h1, h2⟩ := bandNbrs_complete g _ (base + nComp f) _ Tl Sr h k x y hx hy
        rw [length_compPairs] at h1 h2 hi
        rw [show base + i = base + nComp f + (i - nComp f) by omega]
        exact ⟨Or.inr h1, Or.inr h2⟩
  | .occ _, _, _, _, _, _, h, _, _, _, _, _ | .read _, _, _, _, _, _, h, _, _, _, _, _
  | .select _, _, _, _, _, _, h, _, _, _, _, _ | .table _ _ _, _, _, _, _, _, h, _, _, _, _, _
  | .identity _, _, _, _, _, _, h, _, _, _, _, _ | .cup _, _, _, _, _, _, h, _, _, _, _, _
  | .cap _, _, _, _, _, _, h, _, _, _, _, _ => by simp [compPairs] at h

end Bands

section Nbrs

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (ws : WordProgram)

instance (l : ℕ) (s t : ℕ × Bool) (j : ℕ) : Decidable (plusPasses ws l s t j) := by
  unfold plusPasses; infer_instance

/-- **The neighbours of a letter inside its leaf**: at a crossing, the letter of the other side that it continues or
that continues it, where the crossing passes the letter (`plusPasses`); at a reader, its source from its target
(`none`). -/
def leafNbrs (x : ℕ × ℕ) : CExpr R₀.signature → List ((ℕ × ℕ) × Option (FlowStep × Bool))
  | .table l s t =>
      (if (portWordAt ws s).length ≤ x.2 ∧ x.2 < (portWordAt ws s).length + (portWordAt ws t).length ∧
          plusPasses ws l s t (x.2 - (portWordAt ws s).length) then
        [((x.1, tableCont ws s (portWordAt ws s).length (x.2 - (portWordAt ws s).length)),
          some (FlowStep.cross x.1 (x.2 - (portWordAt ws s).length), false))] else []) ++
      (if x.2 + 1 < (portWordAt ws t).length ∧ plusPasses ws l s t (x.2 + 1) then
        [((x.1, (portWordAt ws s).length + (x.2 + 1)), some (FlowStep.cross x.1 (x.2 + 1), true))] else [])
  | .read _ => if x.2 = 1 then [((x.1, 0), none)] else []
  | _ => []

/-- **The neighbours of a letter** of the expression `c`, with their steps (`none`: the passage of a reader). -/
def spanNbrs (c : CExpr R₀.signature) (x : ℕ × ℕ) : List ((ℕ × ℕ) × Option (FlowStep × Bool)) :=
  ((bandNbrs ws c 0 0 x).map fun e => (e.1, some (FlowStep.band e.2.1 e.2.2.1, e.2.2.2))) ++
    (((leavesFrom c 0).find? fun e => e.1 == x.1).map fun e => leafNbrs ws x e.2).getD []

/-- **A step to a listed neighbour**: a step of a chain forwards or backwards, or the passage of a reader. -/
def NbrStep (c : CExpr R₀.signature) (x y : ℕ × ℕ) : Option (FlowStep × Bool) → Prop
  | some (st, true) => StepJoins ws (plusPasses ws) c st x y
  | some (st, false) => StepJoins ws (plusPasses ws) c st y x
  | none => (∃ a, (x.1, CExpr.read a) ∈ leavesFrom c 0) ∧ x.2 = 1 ∧ y = (x.1, 0)

theorem find?_leaf {c : CExpr R₀.signature} {x : ℕ × ℕ} {e : ℕ × CExpr R₀.signature}
    (h : (leavesFrom c 0).find? (fun e => e.1 == x.1) = some e) : e ∈ leavesFrom c 0 ∧ e.1 = x.1 := by
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

/-- **Every listed neighbour is a step.** -/
theorem spanNbrs_sound {c : CExpr R₀.signature} {x y : ℕ × ℕ} {st : Option (FlowStep × Bool)}
    (h : (y, st) ∈ spanNbrs ws c x) : NbrStep ws c x y st := by
  simp only [spanNbrs, List.mem_append, List.mem_map] at h
  rcases h with ⟨⟨y', i, k, d⟩, he, hst⟩ | h
  · simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨-, Tl, Sr, hi, hd⟩ := bandNbrs_sound ws c 0 0 x y' i k d he
    rw [Nat.sub_zero] at hi
    cases d with
    | true => exact ⟨Tl, Sr, hi, hd.1, hd.2⟩
    | false => exact ⟨Tl, Sr, hi, hd.1, hd.2⟩
  · cases hf : (leavesFrom c 0).find? (fun e => e.1 == x.1) with
    | none => rw [hf] at h; simp at h
    | some e =>
        rw [hf] at h
        simp only [Option.map_some, Option.getD_some] at h
        obtain ⟨he, hex⟩ := find?_leaf hf
        obtain ⟨o, d⟩ := e
        simp only at hex
        subst hex
        cases d with
        | table l s t =>
            simp only [leafNbrs, List.mem_append] at h
            rcases h with h | h
            · split at h
              · rename_i hc
                simp only [List.mem_singleton, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨h1, h2, h3⟩ := hc
                exact ⟨l, s, t, he, by omega, h3, rfl, by obtain ⟨x1, x2⟩ := x; simp; omega⟩
              · simp at h
            · split at h
              · rename_i hc
                simp only [List.mem_singleton, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨h2, h3⟩ := hc
                refine ⟨l, s, t, he, h2, h3, ?_, rfl⟩
                obtain ⟨hj, hcont⟩ := h3
                rw [hcont]; obtain ⟨x1, x2⟩ := x; simp
              · simp at h
        | read a =>
            simp only [leafNbrs] at h
            split at h
            · simp only [List.mem_singleton, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨⟨a, he⟩, by assumption, rfl⟩
            · simp at h
        | _ => simp [leafNbrs] at h

theorem find?_of_mem {c : CExpr R₀.signature} {e : ℕ × CExpr R₀.signature} (he : e ∈ leavesFrom c 0) :
    (leavesFrom c 0).find? (fun e' => e'.1 == e.1) = some e := by
  cases hf : (leavesFrom c 0).find? (fun e' => e'.1 == e.1) with
  | none =>
      have := List.find?_eq_none.mp hf e he
      simp at this
  | some e' =>
      obtain ⟨he', h1⟩ := find?_leaf (x := (e.1, 0)) hf
      rw [leavesFrom_eq_of_fst he' he h1]

/-- **Every band is listed** among the neighbours of both its letters. -/
theorem spanNbrs_band {c : CExpr R₀.signature} {i k : ℕ} {x y : ℕ × ℕ}
    (h : StepJoins ws (plusPasses ws) c (.band i k) x y) :
    (y, some (FlowStep.band i k, true)) ∈ spanNbrs ws c x ∧ (x, some (FlowStep.band i k, false)) ∈ spanNbrs ws c y := by
  obtain ⟨Tl, Sr, hi, hx, hy⟩ := h
  obtain ⟨h1, h2⟩ := bandNbrs_complete ws c 0 0 i Tl Sr hi k x y hx hy
  rw [Nat.zero_add] at h1 h2
  simp only [spanNbrs, List.mem_append, List.mem_map]
  exact ⟨Or.inl ⟨_, h1, rfl⟩, Or.inl ⟨_, h2, rfl⟩⟩

/-- **Every passing continuation of a crossing is listed** among the neighbours of both its letters. -/
theorem spanNbrs_cross {c : CExpr R₀.signature} {o j : ℕ} {x y : ℕ × ℕ}
    (h : StepJoins ws (plusPasses ws) c (.cross o j) x y) :
    (y, some (FlowStep.cross o j, true)) ∈ spanNbrs ws c x ∧ (x, some (FlowStep.cross o j, false)) ∈ spanNbrs ws c y := by
  obtain ⟨l, s, t, he, hj, hp, rfl, rfl⟩ := h
  have hp' := hp
  obtain ⟨hj0, hcont⟩ := hp'
  constructor
  · simp only [spanNbrs, List.mem_append]
    right
    rw [find?_of_mem he]
    simp only [Option.map_some, Option.getD_some, leafNbrs, List.mem_append]
    right
    rw [hcont, if_pos ⟨by omega, by rw [show j - 1 + 1 = j by omega]; exact hp⟩]
    rw [show j - 1 + 1 = j by omega]
    simp
  · simp only [spanNbrs, List.mem_append]
    right
    rw [find?_of_mem he]
    simp only [Option.map_some, Option.getD_some, leafNbrs, List.mem_append]
    left
    rw [if_pos ⟨by simp, by simp; omega, by simpa using hp⟩]
    simp

/-- **The passage of a reader from its target is listed.** -/
theorem spanNbrs_read {c : CExpr R₀.signature} {o : ℕ} {a : Fin R₀.letters} (h : (o, CExpr.read a) ∈ leavesFrom c 0) :
    ((o, 0), none) ∈ spanNbrs ws c (o, 1) := by
  simp only [spanNbrs, List.mem_append]
  right
  have hf := find?_of_mem h
  simp only at hf
  rw [hf]
  simp [leafNbrs]

end Nbrs

end SymPlGH.Paper.Section14Record
