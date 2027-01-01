module

public import SymPlGH.Even.Direct.RegionStepLabels

/-!
# The joins of a step in region form: representatives, continuations, strips and junctions

Lemmas 14.23 and 14.34 (the strands run through the gates, the host passages,
the genuine cups and caps and the owners; a continuation writes the letters of its input on its output, in order).
A new region joins what the old one joined as soon as every letter of the new region is joined to a representative of
its origin and every passage of the old region joins the representatives of its two letters (`localJoins_of_rep`).
The tools for the writer steps:

* a prefix of a well-formed record is well formed (`wiringWellFormed_of_append_left`);
* a continuation of a word onto another ribbon carries the `i`-th letter of its input to the `i`-th letter of its
  output and nothing else, so the origin of a letter of its output is the letter of its input at the same place
  (`step_continuation`, `transGen_continuation`, `moveOrigin_continuation`), and it writes every letter once
  (`writesOnce_continuation`);
* a strip joins the letters of its two `Y` ribbons at the same place (`passesAt_strip`), and starts no strand
  (`nodeStartsAt_strip`);
* the grouping junction of one crossing on the wire `y` and the bundle `yo` joins the letters of `yo` and `y` at the
  same place (`passesAt_bundleOne`), and a junction whose places are its concatenated word and its dual starts no
  strand (`nodeStartsAt_junction`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- **A prefix of a well-formed record is well formed.** -/
theorem wiringWellFormed_of_append_left {A B : List WiringEvent} (h : WiringWellFormed (A ++ B)) :
    WiringWellFormed A := by
  obtain ⟨sh, cr, rd⟩ := h
  refine ⟨fun ev hev => sh ev (List.mem_append_left _ hev), fun i j hi hj hc out hout iv hiv => ?_,
    fun i j hi hj out hout iv hiv => ?_⟩
  · have hi' : i < (A ++ B).length := by rw [List.length_append]; omega
    have e₁ : (A ++ B)[i] = A[i] := List.getElem_append_left hi
    have e₂ : (A ++ B)[j]'(by omega) = A[j]'(by omega) := List.getElem_append_left (by omega)
    have := cr i j hi' hj (e₁ ▸ hc) out (e₁ ▸ hout) iv (e₂ ▸ hiv)
    exact this
  · have hi' : i < (A ++ B).length := by rw [List.length_append]; omega
    have e₁ : (A ++ B)[i] = A[i] := List.getElem_append_left hi
    have e₂ : (A ++ B)[j]'(by omega) = A[j]'(by omega) := List.getElem_append_left (by omega)
    intro heq
    have := rd i j hi' hj out (e₁ ▸ hout) iv (e₂ ▸ hiv) heq
    rwa [e₁] at this

section Joins

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **A new region joins what the old one joined** when every letter of the new region is joined, through old letters
and its nodes, to a representative of its origin, and every passage of the old region between old letters joins the
representatives of its letters. -/
theorem localJoins_of_rep {s s' : MacroState} {E : List WiringEvent} {R R' : List MacroVertex}
    {fresh : List (ℕ × ℕ)} (rep : ℕ × ℕ → ℕ × ℕ)
    (hx : ∀ x, RegionLetter T s' R' fresh x → ∀ z, MoveOrigin E x z →
      Relation.EqvGen (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧ ∃ v ∈ R', PassesAt T listOne tsrc s' v a b) x
        (rep z))
    (hgen : ∀ a b, OldPlace T s a → OldPlace T s b → (∃ v ∈ R, PassesAt T listOne tsrc s v a b) →
      Relation.EqvGen (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧ ∃ v ∈ R', PassesAt T listOne tsrc s' v a b)
        (rep a) (rep b)) :
    LocalJoins T listOne tsrc s s' E R R' fresh := by
  have mapRep : ∀ a b, Relation.EqvGen (fun a b => OldPlace T s a ∧ OldPlace T s b ∧
      ∃ v ∈ R, PassesAt T listOne tsrc s v a b) a b →
      Relation.EqvGen (fun a b => OldPlace T s' a ∧ OldPlace T s' b ∧ ∃ v ∈ R', PassesAt T listOne tsrc s' v a b)
        (rep a) (rep b) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hgen a b hab.1 hab.2.1 hab.2.2
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  intro x y hxR hyR zx zy ox oy hz
  exact Relation.EqvGen.trans _ _ _ (hx x hxR zx ox)
    (Relation.EqvGen.trans _ _ _ (mapRep zx zy hz) (Relation.EqvGen.symm _ _ (hx y hyR zy oy)))

/-- A strip joins the letters of its two `Y` ribbons at the same place. -/
theorem passesAt_strip (p : MacroState) (s : Bool) (legIn yIn yOut legOut : ℕ) {k : ℕ}
    (hk : k < (macroWord p.1 yIn).length) :
    PassesAt T listOne tsrc p (stripNode (T.strip s) legIn yIn yOut legOut) (yIn, k) (yOut, k) :=
  Or.inr ⟨yIn, yOut, k, Or.inl ⟨s, legIn, legOut, rfl⟩, rfl, rfl, hk⟩

/-- A strip or a host passage starts no strand. -/
theorem nodeStartsAt_passage (p : MacroState) {v : MacroVertex} {l : ℕ} (hl : v.1 = .inl l)
    (hp : l = T.hostPass ∨ l = T.strip false ∨ l = T.strip true) : nodeStartsAt T listOne tsrc p v = [] := by
  obtain ⟨v₁, ports⟩ := v
  simp only at hl
  subst hl
  simp only [nodeStartsAt, hp, ↓reduceIte]

/-- A strip starts no strand. -/
theorem nodeStartsAt_strip (p : MacroState) (s : Bool) (legIn yIn yOut legOut : ℕ) :
    nodeStartsAt T listOne tsrc p (stripNode (T.strip s) legIn yIn yOut legOut) = [] := by
  unfold nodeStartsAt stripNode
  have : T.strip s = T.hostPass ∨ T.strip s = T.strip false ∨ T.strip s = T.strip true := by
    cases s
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  simp only [this, ↓reduceIte]

/-- The places of the ports of the grouping junction of one crossing on `y` with the bundle `yo`: the letters of `yo`,
then the letters of `y` from the last. -/
theorem bundleOne_places (p : MacroState) (e₀ w yo y : ℕ) :
    (bundleNode e₀ w yo [(y,false)]).2.flatMap (portPlaces p) =
      (List.range (macroWord p.1 yo).length).map (fun j => (yo, j)) ++
        ((List.range (macroWord p.1 y).length).map (fun j => (y, j))).reverse := by
  simp [bundleNode, portPlaces]

/-- **The grouping junction of one crossing joins the letters of the bundle and of the wire at the same place.** -/
theorem passesAt_bundleOne (p : MacroState) (e₀ w yo y : ℕ) {i : ℕ}
    (hyo : (macroWord p.1 yo).length = (p.1.1.word w).length) (hy : (macroWord p.1 y).length = (p.1.1.word w).length)
    (hi : i < (p.1.1.word w).length) :
    PassesAt T listOne tsrc p (bundleNode e₀ w yo [(y,false)]) (yo, i) (y, i) := by
  have hp := bundleOne_places p e₀ w yo y
  rw [hyo, hy] at hp
  refine Or.inl ⟨junctionRecipe e₀ w, rfl, i, 2 * (p.1.1.word w).length - 1 - i, ?_, ?_, ?_⟩
  · rw [hp, List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hi), List.getElem?_map,
      List.getElem?_range hi]
    rfl
  · rw [hp, List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega),
      List.getElem?_reverse (by simp only [List.length_map, List.length_range]; omega), List.getElem?_map,
      List.length_map, List.length_range, List.length_map, List.length_range,
      List.getElem?_range (by omega)]
    have e : (p.1.1.word w).length - 1 - (2 * (p.1.1.word w).length - 1 - i - (p.1.1.word w).length) = i := by
      omega
    rw [e]
    rfl
  · exact (Expr.conn_junctionRecipe e₀ w i _).mpr (Or.inr (by omega))

/-- **A grouping junction whose places are its concatenated word and its dual starts no strand**: every letter of its
target is joined to its mirror letter. -/
theorem nodeStartsAt_junction (p : MacroState) (e₀ w : ℕ) (ports : List (ℕ × Bool))
    (hl : (ports.flatMap (portPlaces p)).length = 2 * (p.1.1.word w).length) :
    nodeStartsAt T listOne tsrc p (.inr (junctionRecipe e₀ w), ports) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
  simp only [nodeStartsAt] at hx
  obtain ⟨j, hj, -⟩ := List.mem_filterMap.mp hx
  obtain ⟨hjr, hpred⟩ := List.mem_filter.mp hj
  have hjl : j < 2 * (p.1.1.word w).length := by rw [← hl]; exact List.mem_range.mp hjr
  simp only [decide_eq_true_eq] at hpred
  exact hpred.2 (2 * (p.1.1.word w).length - 1 - j) (by omega) (by omega)
    ((Expr.conn_junctionRecipe e₀ w j _).mpr (Or.inr (by omega)))

/-- **A node whose ports carry no old letter starts no strand at an old letter.** -/
theorem not_oldPlace_of_ports {p : MacroState} {v : MacroVertex}
    (hv : ∀ q ∈ v.2, ∀ a ∈ macroWord p.1 q.1, a.1 ∉ T.oldLetters) {x : ℕ × ℕ}
    (hx : x ∈ nodeStartsAt T listOne tsrc p v) : ¬ OldPlace T p x := by
  rintro ⟨a, ha, hold⟩
  obtain ⟨q, hq, hxq⟩ := mem_nodeStartsAt T listOne tsrc hx
  rw [(mem_portPlaces hxq).1] at ha
  exact hv q hq a (List.mem_of_getElem? ha) hold

/-- **A coupon node with unflagged ports joins no letters**: strips and host passages read one flagged port. -/
theorem not_passesAt_of_unflagged {p : MacroState} {v : MacroVertex} {l : ℕ} (hl : v.1 = .inl l)
    (hv : ∀ q ∈ v.2, q.2 = false) (a b : ℕ × ℕ) : ¬ PassesAt T listOne tsrc p v a b := by
  rintro (⟨recipe, hrec, -⟩ | ⟨yIn, yOut, k, hvk, -, -, -⟩)
  · rw [hl] at hrec
    cases hrec
  · rcases hvk with ⟨sh, legIn, legOut, rfl⟩ | ⟨g, -, -, rfl⟩
    · exact absurd (hv (yOut, true) (by simp [stripNode])) (by simp)
    · exact absurd (hv (g.yOut, true) (by simp [hostPassNode])) (by simp)

end Joins

/-! ## One continuation -/

/-- The input letters of a continuation of a word, in order. -/
theorem inPositions_continuation (src dst n : ℕ) :
    WiringEvent.inPositions (WiringEvent.continuation, [(src, 0, n), (dst, 0, n)]) =
      (List.range n).map fun i => (src, i) := by
  simp [WiringEvent.inPositions, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.turn,
    WiringEvent.join, WiringInterval.positions]

/-- The output letters of a continuation of a word, in order. -/
theorem outPositions_continuation (src dst n : ℕ) :
    WiringEvent.outPositions (WiringEvent.continuation, [(src, 0, n), (dst, 0, n)]) =
      (List.range n).map fun i => (dst, i) := by
  simp [WiringEvent.outPositions, WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation,
    WiringEvent.join, WiringInterval.positions]

/-- **One step through a continuation of a word**: the `i`-th letter of the input goes to the `i`-th letter of the
output. -/
theorem step_continuation {src dst n : ℕ} {a b : ℕ × ℕ} :
    WiringEvent.Step (WiringEvent.continuation, [(src, 0, n), (dst, 0, n)]) a b ↔
      ∃ i < n, a = (src, i) ∧ b = (dst, i) := by
  unfold WiringEvent.Step
  rw [inPositions_continuation, outPositions_continuation]
  constructor
  · rintro ⟨i, h₁, h₂⟩
    rw [List.getElem?_map] at h₁ h₂
    by_cases hi : i < n
    · rw [List.getElem?_range hi] at h₁ h₂
      exact ⟨i, hi, (Option.some.inj h₁).symm, (Option.some.inj h₂).symm⟩
    · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h₁
      exact absurd h₁ (by simp)
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨i, by rw [List.getElem?_map, List.getElem?_range hi]; rfl,
      by rw [List.getElem?_map, List.getElem?_range hi]; rfl⟩

/-- **The strands through a continuation onto another ribbon**: one step, from a letter of the input to the letter of
the output at the same place. -/
theorem transGen_continuation {src dst n : ℕ} (hne : src ≠ dst) {a b : ℕ × ℕ} :
    Relation.TransGen (StrandStep [(WiringEvent.continuation, [(src, 0, n), (dst, 0, n)])]) a b ↔
      ∃ i < n, a = (src, i) ∧ b = (dst, i) := by
  have one : ∀ c d, StrandStep [(WiringEvent.continuation, [(src, 0, n), (dst, 0, n)])] c d ↔
      ∃ i < n, c = (src, i) ∧ d = (dst, i) := fun c d => by
    unfold StrandStep
    simp only [List.mem_singleton, exists_eq_left]
    exact step_continuation
  constructor
  · intro h
    induction h with
    | single hab => exact (one _ _).mp hab
    | tail _ hbc ih =>
        obtain ⟨i, -, -, rfl⟩ := ih
        obtain ⟨j, -, e, -⟩ := (one _ _).mp hbc
        exact absurd (congrArg Prod.fst e).symm hne
  · intro h
    exact Relation.TransGen.single ((one _ _).mpr h)

/-- **The origin of a letter after a continuation onto another ribbon**: itself off the output, the letter of the input
at the same place on the output. -/
theorem moveOrigin_continuation {src dst n : ℕ} (hne : src ≠ dst) {x z : ℕ × ℕ} :
    MoveOrigin [(WiringEvent.continuation, [(src, 0, n), (dst, 0, n)])] x z ↔
      (x.1 ≠ dst ∧ z = x) ∨ (x.1 = dst ∧ x.2 < n ∧ z = (src, x.2)) := by
  have outs : ∀ e, (∀ ev ∈ ([(WiringEvent.continuation, [(src, 0, n), (dst, 0, n)])] : List WiringEvent),
      ∀ iv ∈ ev.outputs, iv.1 ≠ e) ↔ dst ≠ e := fun e => by
    simp only [WiringEvent.outputs, WiringEvent.inputCount, WiringEvent.continuation, WiringEvent.join,
      List.mem_singleton, forall_eq]
    simp only [show (4 : ℕ) = 1 ↔ False by decide, ↓reduceIte, List.drop_succ_cons, List.drop_zero,
      List.mem_singleton, forall_eq]
  unfold MoveOrigin
  rw [outs, outs, transGen_continuation hne]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨⟨i, hi, rfl, rfl⟩, -⟩)
    · exact Or.inl ⟨fun e => h e.symm, rfl⟩
    · exact Or.inr ⟨rfl, hi, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h₁, h₂, rfl⟩)
    · exact Or.inl ⟨fun e => h e.symm, rfl⟩
    · obtain ⟨x₁, x₂⟩ := x
      simp only at h₁ h₂
      subst h₁
      exact Or.inr ⟨⟨x₂, h₂, rfl, rfl⟩, fun h => hne h.symm⟩

/-- **A continuation onto another ribbon writes every letter once.** -/
theorem writesOnce_continuation (src dst n : ℕ) :
    WritesOnce [(WiringEvent.continuation, [(src, 0, n), (dst, 0, n)])] := by
  unfold WritesOnce
  rw [List.filter_cons, List.filter_nil]
  split
  · rw [List.flatMap_singleton, outPositions_continuation]
    exact List.nodup_range.map fun a b h => by simpa using h
  · exact List.nodup_nil

end SymPlGH.Record.Direct
