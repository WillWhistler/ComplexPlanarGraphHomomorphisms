module

public import SymPlGH.Even.Direct.Replay.ReplayOwnerLabels
public import SymPlGH.Even.Direct.RouteCore.RouteCoreKinds

/-!
# The strand of a recipe from a place of its boundary

Lemma 14.34 (the strands are the maximal paths of one letter through the
identities, the genuine cups and caps and the continued segments of the tables). From a place of the source or the
target of a recipe, the strand through it reaches another place of the boundary, or ends inside, at an occurrence or a
leg of a table that no segment continues (`Expr.traceStrand`). Through a composite the strand alternates between the
two arms along the middle word: a walk alternating between two partner maps (`pairRun`), the strands of the arms
(`Expr.compPartner`).

* `Expr.conn_of_traceStrand`, `Expr.inPlace_of_traceStrand`: the place reached lies on the strand and on the boundary.
* `Expr.traceStrand_of_conn`: when every table continues every letter at most once (`Expr.TablesOnce`), every other
  place on the strand is the place reached; `Expr.traceStrand_eq_none`: a strand that ends inside joins no other place.
* `letterSrcAt`: the table sources of the route on letters, those of the segments (`tableSrcAt`), at the enlarged strip
  the letters of the far word and of its dual joined by the cup of the travelling word (`letterSrcAt_sl`); every table
  of the route continues every letter at most once at its arity (`tableOnce_letterSrcAt_sl` and the lemmas after it).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## Walks alternating between two partner maps -/

section PairWalk

variable {α : Type} (P : Bool → α → Option α)

/-- **One step of a walk alternating between two partner maps**: from the state `(x, u)` to the partner of kind `u` of
`x`, which the walk leaves through its partner of the other kind. -/
def pairStep (s : α × Bool) : Option (α × Bool) := (P s.2 s.1).map fun y => (y, !s.2)

/-- The state of the walk from `s` after `k` steps. -/
def pairSeq : ℕ → α × Bool → Option (α × Bool)
  | 0, s => some s
  | k + 1, s => (pairStep P s).bind (pairSeq k)

/-- **The walk from `s` with `fuel` steps**: its last state, none when the fuel runs out first. -/
def pairRun : ℕ → α × Bool → Option (α × Bool)
  | 0, _ => none
  | n + 1, s =>
      match pairStep P s with
      | some t => pairRun n t
      | none => some s

/-- One more pair step after `k` steps binds the next step. -/
theorem pairSeq_succ' (k : ℕ) : ∀ s : α × Bool, pairSeq P (k + 1) s = (pairSeq P k s).bind (pairStep P) := by
  induction k with
  | zero =>
      intro s
      show (pairStep P s).bind (pairSeq P 0) = pairStep P s
      cases pairStep P s <;> rfl
  | succ k ih =>
      intro s
      show (pairStep P s).bind (pairSeq P (k + 1)) = ((pairStep P s).bind (pairSeq P k)).bind (pairStep P)
      rw [Option.bind_assoc]
      exact congrArg _ (funext ih)

/-- A defined step after `k + 1` steps comes from a defined step after `k`. -/
theorem pairSeq_pred {k : ℕ} {s t : α × Bool} (h : pairSeq P (k + 1) s = some t) :
    ∃ t', pairSeq P k s = some t' ∧ pairStep P t' = some t := by
  rw [pairSeq_succ'] at h
  exact Option.bind_eq_some_iff.mp h

/-- A defined step after `k` steps followed by a step gives the step after `k + 1`. -/
theorem pairSeq_succ_of {k : ℕ} {s t t' : α × Bool} (h : pairSeq P k s = some t) (h' : pairStep P t = some t') :
    pairSeq P (k + 1) s = some t' := by
  rw [pairSeq_succ', h]
  exact h'

/-- Every state before a state of the walk is a state of the walk. -/
theorem pairSeq_some_of_le {s : α × Bool} {k : ℕ} {t : α × Bool} (h : pairSeq P k s = some t) :
    ∀ j ≤ k, ∃ t', pairSeq P j s = some t' := by
  induction k generalizing t with
  | zero =>
      intro j hj
      obtain rfl : j = 0 := by omega
      exact ⟨t, h⟩
  | succ k ih =>
      intro j hj
      obtain ⟨t', ht', -⟩ := pairSeq_pred P h
      rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
      · exact ih ht' j (by omega)
      · obtain rfl : j = k + 1 := by omega
        exact ⟨t, h⟩

/-- **The walk reaches its last state with enough fuel.** -/
theorem pairRun_of_seq : ∀ (L n : ℕ) (s t : α × Bool), L < n → pairSeq P L s = some t → pairStep P t = none →
    pairRun P n s = some t
  | _, 0, _, _, hL, _, _ => absurd hL (Nat.not_lt_zero _)
  | 0, n + 1, s, t, _, h, hn => by
      simp only [pairSeq, Option.some.injEq] at h
      subst h
      simp only [pairRun, hn]
  | L + 1, n + 1, s, t, hL, h, hn => by
      simp only [pairSeq] at h
      obtain ⟨s', hs', h'⟩ := Option.bind_eq_some_iff.mp h
      simp only [pairRun, hs']
      exact pairRun_of_seq L n s' t (by omega) h' hn

/-- The last state of a run is its first state or the end of a step. -/
theorem pairRun_last : ∀ (n : ℕ) (s t : α × Bool), pairRun P n s = some t → t = s ∨ ∃ t', pairStep P t' = some t
  | 0, _, _, h => by simp [pairRun] at h
  | n + 1, s, t, h => by
      simp only [pairRun] at h
      split at h
      · rename_i s' hs'
        rcases pairRun_last n s' t h with rfl | h'
        · exact Or.inr ⟨s, hs'⟩
        · exact Or.inr h'
      · exact Or.inl (Option.some.inj h).symm

/-- **A run stays in one class** of every relation containing the partner maps. -/
theorem pairRun_sound {Q : α → α → Prop} (hP : ∀ u x y, P u x = some y → Q x y) :
    ∀ (n : ℕ) (s t : α × Bool), pairRun P n s = some t → Relation.EqvGen Q s.1 t.1
  | 0, _, _, h => by simp [pairRun] at h
  | n + 1, s, t, h => by
      simp only [pairRun] at h
      split at h
      · rename_i s' hs'
        simp only [pairStep, Option.map_eq_some_iff] at hs'
        obtain ⟨y, hy, rfl⟩ := hs'
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hP _ _ _ hy)) (pairRun_sound hP n _ t h)
      · obtain rfl := Option.some.inj h
        exact Relation.EqvGen.refl _

variable {P}

/-- With involutive partner maps, two steps to one state start at one state. -/
theorem pairStep_inj (hinv : ∀ u x y, P u x = some y → P u y = some x) {a b t : α × Bool}
    (ha : pairStep P a = some t) (hb : pairStep P b = some t) : a = b := by
  obtain ⟨x, u⟩ := a
  obtain ⟨y, w⟩ := b
  simp only [pairStep, Option.map_eq_some_iff] at ha hb
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨z', hz', he⟩ := hb
  simp only [Prod.mk.injEq, Bool.not_inj_iff] at he
  obtain ⟨rfl, rfl⟩ := he
  have h1 := hinv _ _ _ hz
  have h2 := hinv _ _ _ hz'
  rw [h1, Option.some.injEq] at h2
  rw [h2]

/-- With involutive partner maps, no step reaches a first state without a partner of the kind it does not leave
through. -/
theorem pairStep_ne_start (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) (a : α × Bool) : pairStep P a ≠ some s := by
  intro ha
  obtain ⟨x, u⟩ := a
  obtain ⟨y, w⟩ := s
  simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at ha
  obtain ⟨z, hz, rfl, rfl⟩ := ha
  have := hinv _ _ _ hz
  simp only [Bool.not_not] at hstart
  rw [hstart] at this
  simp at this

/-- **The states of a walk are distinct** when the partner maps are involutions and the first state has no partner of
the kind it does not leave through. -/
theorem pairSeq_inj (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) : ∀ (i j : ℕ) {t : α × Bool}, pairSeq P i s = some t → pairSeq P j s = some t →
    i = j
  | 0, 0, _, _, _ => rfl
  | 0, j + 1, t, hi, hj => by
      obtain ⟨t', -, ht'⟩ := pairSeq_pred P hj
      simp only [pairSeq, Option.some.injEq] at hi
      subst hi
      exact absurd ht' (pairStep_ne_start hinv hstart t')
  | i + 1, 0, t, hi, hj => by
      obtain ⟨t', -, ht'⟩ := pairSeq_pred P hi
      simp only [pairSeq, Option.some.injEq] at hj
      subst hj
      exact absurd ht' (pairStep_ne_start hinv hstart t')
  | i + 1, j + 1, t, hi, hj => by
      obtain ⟨a, ha, hat⟩ := pairSeq_pred P hi
      obtain ⟨b, hb, hbt⟩ := pairSeq_pred P hj
      obtain rfl := pairStep_inj hinv hat hbt
      exact congrArg (· + 1) (pairSeq_inj hinv hstart i j ha hb)

/-- **A walk inside a finite set of states has fewer steps than the set has states.** -/
theorem pairSeq_lt_card (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) (F : Finset (α × Bool)) (hF : ∀ j t, pairSeq P j s = some t → t ∈ F) {k : ℕ}
    {t : α × Bool} (hk : pairSeq P k s = some t) : k < F.card := by
  have hsome := pairSeq_some_of_le P hk
  have hle : (Finset.range (k + 1)).card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun j => (pairSeq P j s).getD s) ?_ ?_
    · intro j hj
      obtain ⟨t', ht'⟩ := hsome j (by simpa [Nat.lt_succ_iff] using hj)
      simp only [ht', Option.getD_some]
      exact hF j t' ht'
    · intro i hi j hj hij
      obtain ⟨ti, hti⟩ := hsome i (by simpa [Nat.lt_succ_iff] using hi)
      obtain ⟨tj, htj⟩ := hsome j (by simpa [Nat.lt_succ_iff] using hj)
      simp only [hti, htj, Option.getD_some] at hij
      subst hij
      exact pairSeq_inj hinv hstart i j hti htj
  rw [Finset.card_range] at hle
  omega

/-- **The places of a walk are closed under the partner maps** when they are involutions and the first state has no
partner of the kind it does not leave through. -/
theorem pairSeq_closed (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) {k : ℕ} {t : α × Bool} (hk : pairSeq P k s = some t) {u : Bool} {y : α}
    (hy : P u t.1 = some y) : ∃ k' t', pairSeq P k' s = some t' ∧ t'.1 = y := by
  obtain ⟨x, w⟩ := t
  by_cases hw : w = u
  · subst hw
    exact ⟨k + 1, (y, !w), pairSeq_succ_of P hk (by simp [pairStep, hy]), rfl⟩
  · cases k with
    | zero =>
        simp only [pairSeq, Option.some.injEq] at hk
        subst hk
        have hu : u = !w := by cases u <;> cases w <;> simp at hw ⊢
        subst hu
        rw [hstart] at hy
        simp at hy
    | succ k =>
        obtain ⟨⟨x', w'⟩, hk', hst⟩ := pairSeq_pred P hk
        simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hst
        obtain ⟨z, hz, rfl, rfl⟩ := hst
        have hu : u = w' := by cases u <;> cases w' <;> simp at hw ⊢
        subst hu
        have hback := hinv _ _ _ hz
        rw [hy, Option.some.injEq] at hback
        exact ⟨k, (x', u), hk', hback.symm⟩

/-- **The places of a walk contain the class of its first place** under every symmetric relation whose steps are
partners. -/
theorem pairSeq_eqvGen (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) {Q : α → α → Prop} (hQ : ∀ x y, Q x y → y = x ∨ ∃ u, P u x = some y)
    (hsymm : ∀ x y, Q x y → Q y x) {z : α} (hz : Relation.EqvGen Q s.1 z) :
    ∃ k t, pairSeq P k s = some t ∧ t.1 = z := by
  have step : ∀ x y, Q x y → (∃ k t, pairSeq P k s = some t ∧ t.1 = x) →
      ∃ k t, pairSeq P k s = some t ∧ t.1 = y := by
    rintro x y hxy ⟨k, t, hk, rfl⟩
    rcases hQ _ y hxy with rfl | ⟨u, hu⟩
    · exact ⟨k, t, hk, rfl⟩
    · exact pairSeq_closed hinv hstart hk hu
  have key : ∀ x y, Relation.EqvGen Q x y → ((∃ k t, pairSeq P k s = some t ∧ t.1 = x) ↔
      ∃ k t, pairSeq P k s = some t ∧ t.1 = y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨step x y h, step y x (hsymm x y h)⟩
    | refl => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ hz).mp ⟨0, s, rfl, rfl⟩

end PairWalk

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-! ## The strand from a place -/

/-- **One step of a strand inside a table** of list `1` with `n` input and `m` output letters, from a place of its
boundary: an output to its source (an input, or an output across a bend), or to the output it is the bent source of;
an input to the output that continues it. -/
def tableStep (l n m : ℕ) (a : Bool × ℕ) : Option (Bool × ℕ) :=
  if a.1 then
    if a.2 < m then
      match tsrc l n m a.2 with
      | some i => if i < n + m then some (if i < n then (false, i) else (true, i - n)) else none
      | none => ((List.range m).find? fun j => tsrc l n m j = some (n + a.2)).map fun j => (true, j)
    else none
  else if a.2 < n then ((List.range m).find? fun j => tsrc l n m j = some a.2).map fun j => (true, j) else none

/-- The place of the first arm of a composite at a place of its source (`(0, i)`) or of its middle word (`(1, j)`). -/
def firstPlace (x : ℕ × ℕ) : Bool × ℕ := (decide (x.1 = 1), x.2)

/-- The place of the second arm of a composite at a place of its middle word (`(1, j)`) or of its target (`(2, k)`). -/
def secondPlace (x : ℕ × ℕ) : Bool × ℕ := (decide (x.1 = 2), x.2)

/-- **The partners of a place of a composite** (`(0, i)` its source, `(1, j)` its middle word, `(2, k)` its target):
through the strands `tf` of the first arm (kind `true`) and `tg` of the second (kind `false`). -/
def compPartner (tf tg : Bool × ℕ → Option (Bool × ℕ)) : Bool → ℕ × ℕ → Option (ℕ × ℕ)
  | true, x => if x.1 ≤ 1 then (tf (firstPlace x)).map compFirst else none
  | false, x => if x.1 = 1 ∨ x.1 = 2 then (tg (secondPlace x)).map compSecond else none

/-- The place of the boundary at which a walk through a composite ends: its source, reached through the first arm, or
its target, reached through the second. -/
def compExit (s : (ℕ × ℕ) × Bool) : Option (Bool × ℕ) :=
  if s.1.1 = 0 ∧ s.2 = false then some (false, s.1.2)
  else if s.1.1 = 2 ∧ s.2 = true then some (true, s.1.2) else none

/-- **The strand of a recipe from a place of its boundary** (Section 14): the other place of its source (`false`) or
target (`true`) on the strand, none when the strand ends inside, at an occurrence or a leg of a table that no segment
continues. Through a composite it alternates between the arms, with one step for every state of the walk. -/
def traceStrand : SymPlGH.Record.Direct.Expr → Bool × ℕ → Option (Bool × ℕ)
  | .coupon l s t, a =>
      if listOne l = true then tableStep tsrc l (ws.word s).length (ws.word t).length a else none
  | .identity w, a => if a.2 < (ws.word w).length then some (!a.1, a.2) else none
  | .cup w, a =>
      if a.1 = true ∧ a.2 < 2 * (ws.word w).length then some (true, 2 * (ws.word w).length - 1 - a.2) else none
  | .cap w, a =>
      if a.1 = false ∧ a.2 < 2 * (ws.word w).length then some (false, 2 * (ws.word w).length - 1 - a.2) else none
  | .comp f g, a =>
      (pairRun (compPartner (traceStrand f) (traceStrand g))
        (6 * (srcLen ws f + tgtLen ws f + srcLen ws g + tgtLen ws g) + 1) (compOuter a, !a.1)).bind compExit
  | .tensor f g, a =>
      if a.2 < (if a.1 then tgtLen ws f else srcLen ws f) then traceStrand f a
      else (traceStrand g (a.1, a.2 - if a.1 then tgtLen ws f else srcLen ws f)).map
        (shiftPlace (srcLen ws f) (tgtLen ws f))

/-- The steps of a strand through a composite: through a strand of the first arm or of the second. -/
def CompRel (f g : SymPlGH.Record.Direct.Expr) (x y : ℕ × ℕ) : Prop :=
  (∃ c d, Conn ws listOne tsrc f c d ∧ x = compFirst c ∧ y = compFirst d) ∨
    (∃ c d, Conn ws listOne tsrc g c d ∧ x = compSecond c ∧ y = compSecond d)

/-- Composing the first place of a place in the first two layers gives the place back. -/
theorem compFirst_firstPlace {x : ℕ × ℕ} (h : x.1 ≤ 1) : compFirst (firstPlace x) = x := by
  obtain ⟨_ | _ | x1, x2⟩ := x
  · rfl
  · rfl
  · simp at h

/-- Taking the first place of a composed first place gives it back. -/
theorem firstPlace_compFirst (c : Bool × ℕ) : firstPlace (compFirst c) = c := by
  obtain ⟨_ | _, c2⟩ := c <;> rfl

/-- Composing the second place of a place in layer one or two gives the place back. -/
theorem compSecond_secondPlace {x : ℕ × ℕ} (h : x.1 = 1 ∨ x.1 = 2) : compSecond (secondPlace x) = x := by
  obtain ⟨x1, x2⟩ := x
  simp only at h
  rcases h with rfl | rfl <;> rfl

/-- Taking the second place of a composed second place gives it back. -/
theorem secondPlace_compSecond (c : Bool × ℕ) : secondPlace (compSecond c) = c := by
  obtain ⟨_ | _, c2⟩ := c <;> rfl

/-- Composed first places are in the first two layers. -/
theorem compFirst_le (c : Bool × ℕ) : (compFirst c).1 ≤ 1 := by
  obtain ⟨_ | _, c2⟩ := c <;> simp [compFirst]

/-- Composed second places are in the last two layers. -/
theorem compSecond_ge (c : Bool × ℕ) : (compSecond c).1 = 1 ∨ (compSecond c).1 = 2 := by
  obtain ⟨_ | _, c2⟩ := c <;> simp [compSecond]

/-- Outer places are injective. -/
theorem compOuter_inj {a b : Bool × ℕ} (h : compOuter a = compOuter b) : a = b := by
  obtain ⟨_ | _, a2⟩ := a <;> obtain ⟨_ | _, b2⟩ := b <;> simp_all [compOuter]

/-- The place at which a walk through a composite ends is a place of its boundary. -/
theorem compExit_outer {s : (ℕ × ℕ) × Bool} {b : Bool × ℕ} (h : compExit s = some b) : s.1 = compOuter b := by
  obtain ⟨⟨x1, x2⟩, u⟩ := s
  unfold compExit at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    simp only at h1
    simp [compOuter, h1.1]
  · obtain rfl := Option.some.inj h
    simp only at h2
    simp [compOuter, h2.1]

/-- A partner of a place of a composite is joined to it by a strand of an arm. -/
theorem compPartner_sound {f g : SymPlGH.Record.Direct.Expr}
    (hf : ∀ a b, traceStrand ws listOne tsrc f a = some b → Conn ws listOne tsrc f a b)
    (hg : ∀ a b, traceStrand ws listOne tsrc g a = some b → Conn ws listOne tsrc g a b) :
    ∀ u x y, compPartner (traceStrand ws listOne tsrc f) (traceStrand ws listOne tsrc g) u x = some y →
      CompRel ws listOne tsrc f g x y
  | true, x, y, h => by
      simp only [compPartner] at h
      split_ifs at h with hx
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inl ⟨_, d, hf _ _ hd, (compFirst_firstPlace hx).symm, rfl⟩
  | false, x, y, h => by
      simp only [compPartner] at h
      split_ifs at h with hx
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨_, d, hg _ _ hd, (compSecond_secondPlace hx).symm, rfl⟩

/-- The place a step inside a table reaches is joined to its start. -/
theorem tableJoin_of_tableStep {l n m : ℕ} {a b : Bool × ℕ} (h : tableStep tsrc l n m a = some b) :
    TableJoin tsrc l n m a b ∨ TableJoin tsrc l n m b a := by
  unfold tableStep at h
  rcases a with ⟨a1, a2⟩
  cases a1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with ha
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    have hj' := List.find?_some hj
    refine Or.inr ⟨rfl, hjm, a2, by omega, of_decide_eq_true hj', ?_⟩
    simp [ha]
  · simp only [↓reduceIte] at h
    split_ifs at h with ham
    split at h
    · rename_i i hi
      by_cases hin : i < n + m
      · simp only [hin, ↓reduceIte] at h
        exact Or.inl ⟨rfl, ham, i, hin, hi, (Option.some.inj h).symm⟩
      · simp [hin] at h
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      have hjm := List.mem_range.mp (List.mem_of_find?_eq_some hj)
      have hj' := List.find?_some hj
      refine Or.inr ⟨rfl, hjm, n + a2, by omega, of_decide_eq_true hj', ?_⟩
      simp

/-- **The place the strand reaches lies on it.** -/
theorem conn_of_traceStrand : ∀ (r : SymPlGH.Record.Direct.Expr) (a b : Bool × ℕ),
    traceStrand ws listOne tsrc r a = some b → Conn ws listOne tsrc r a b
  | .coupon l s t, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with hl
      exact ⟨hl, tableJoin_of_tableStep tsrc h⟩
  | .identity w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      exact ⟨rfl, ha⟩
  | .cup w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      exact ⟨ha.1, rfl, by omega⟩
  | .cap w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      exact ⟨ha.1, rfl, by omega⟩
  | .comp f g, a, b, h => by
      simp only [traceStrand] at h
      obtain ⟨t, ht, hb⟩ := Option.bind_eq_some_iff.mp h
      have hrun := pairRun_sound _ (compPartner_sound ws listOne tsrc (conn_of_traceStrand f)
        (conn_of_traceStrand g)) _ _ _ ht
      rw [compExit_outer hb] at hrun
      exact hrun
  | .tensor f g, a, b, h => by
      rcases a with ⟨a1, a2⟩
      have key : ∀ n : ℕ, n = (if a1 then tgtLen ws f else srcLen ws f) →
          (if a2 < n then traceStrand ws listOne tsrc f (a1, a2) else
            (traceStrand ws listOne tsrc g (a1, a2 - n)).map (shiftPlace (srcLen ws f) (tgtLen ws f))) = some b →
          Conn ws listOne tsrc (.tensor f g) (a1, a2) b := by
        intro n hnv hn
        split_ifs at hn with hlt
        · exact Or.inl (conn_of_traceStrand f _ b hn)
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hn
          refine Or.inr ⟨(a1, a2 - n), c, conn_of_traceStrand g _ c hc, ?_, rfl⟩
          subst hnv
          cases a1 <;> simp [shiftPlace] at hlt ⊢ <;> omega
      simp only [traceStrand] at h
      exact key _ rfl h

/-- A place of the boundary of a recipe. -/
def InPlace (r : SymPlGH.Record.Direct.Expr) (a : Bool × ℕ) : Prop :=
  a.2 < if a.1 then tgtLen ws r else srcLen ws r

/-- **The place the strand reaches lies on the boundary.** -/
theorem inPlace_of_traceStrand : ∀ (r : SymPlGH.Record.Direct.Expr) {a b : Bool × ℕ},
    traceStrand ws listOne tsrc r a = some b → InPlace ws r b
  | .coupon l s t, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with hl
      rcases tableJoin_of_tableStep tsrc h with ⟨-, -, i, hi, -, rfl⟩ | ⟨hb1, hbm, -⟩
      · split_ifs with hin
        · simpa [InPlace, srcLen] using hin
        · simp only [InPlace, tgtLen, ↓reduceIte]
          omega
      · simp [InPlace, tgtLen, hb1, hbm]
  | .identity w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      rcases a with ⟨_ | _, a2⟩ <;> simpa [InPlace, srcLen, tgtLen] using ha
  | .cup w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      simp only [InPlace, tgtLen, ↓reduceIte]
      omega
  | .cap w, a, b, h => by
      simp only [traceStrand] at h
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      simp only [InPlace, srcLen, Bool.false_eq_true, ↓reduceIte]
      omega
  | .comp f g, a, b, h => by
      simp only [traceStrand] at h
      obtain ⟨t, ht, hb⟩ := Option.bind_eq_some_iff.mp h
      have hout := compExit_outer hb
      rcases pairRun_last _ _ _ _ ht with rfl | ⟨⟨x', u'⟩, hst⟩
      · exfalso
        unfold compExit at hb
        rcases a with ⟨_ | _, a2⟩ <;> simp [compOuter] at hb
      · simp only [pairStep, Option.map_eq_some_iff] at hst
        obtain ⟨z, hz, he⟩ := hst
        rw [← he] at hout hb
        unfold compExit at hb
        cases u'
        · simp only [compPartner] at hz
          split_ifs at hz with hx
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hz
          have hdin := inPlace_of_traceStrand g hd
          obtain ⟨_ | _, d2⟩ := d
          · simp [compSecond] at hb
          · simp [compSecond] at hb
            obtain rfl := hb
            simpa [InPlace, tgtLen] using hdin
        · simp only [compPartner] at hz
          split_ifs at hz with hx
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hz
          have hdin := inPlace_of_traceStrand f hd
          obtain ⟨_ | _, d2⟩ := d
          · simp [compFirst] at hb
            obtain rfl := hb
            simpa [InPlace, srcLen] using hdin
          · simp [compFirst] at hb
  | .tensor f g, a, b, h => by
      rcases a with ⟨a1, a2⟩
      have key : ∀ n : ℕ, n = (if a1 then tgtLen ws f else srcLen ws f) →
          (if a2 < n then traceStrand ws listOne tsrc f (a1, a2) else
            (traceStrand ws listOne tsrc g (a1, a2 - n)).map (shiftPlace (srcLen ws f) (tgtLen ws f))) = some b →
          InPlace ws (.tensor f g) b := by
        intro n _ hn
        split_ifs at hn with hlt
        · have := inPlace_of_traceStrand f hn
          rcases b with ⟨_ | _, b2⟩ <;> simp_all [InPlace, srcLen, tgtLen] <;> omega
        · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hn
          have := inPlace_of_traceStrand g hc
          rcases c with ⟨_ | _, c2⟩ <;> simp_all [InPlace, srcLen, tgtLen, shiftPlace] <;> omega
      simp only [traceStrand] at h
      exact key _ rfl h

/-! ## Every place on the strand is reached -/

/-- **A table continues every letter at most once** (Lemma 14.34: the strands are paths), with `n` input and `m` output
letters: distinct outputs have distinct sources, and a bend joins two outputs both ways. -/
def TableOnce (l n m : ℕ) : Prop :=
  (∀ j < m, ∀ j' < m, ∀ i, tsrc l n m j = some i → tsrc l n m j' = some i → j = j') ∧
    ∀ j < m, ∀ j' < m, tsrc l n m j' = some (n + j) → tsrc l n m j = some (n + j')

/-- **Every table of list `1` of a recipe continues every letter at most once.** -/
def TablesOnce : SymPlGH.Record.Direct.Expr → Prop
  | .coupon l s t => listOne l = true → TableOnce tsrc l (ws.word s).length (ws.word t).length
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => TablesOnce f ∧ TablesOnce g
  | .tensor f g => TablesOnce f ∧ TablesOnce g

/-- **The strands of a recipe are symmetric.** -/
theorem conn_symm : ∀ (r : SymPlGH.Record.Direct.Expr) {a b : Bool × ℕ},
    Conn ws listOne tsrc r a b → Conn ws listOne tsrc r b a
  | .coupon _ _ _, _, _, h => ⟨h.1, h.2.symm⟩
  | .identity _, _, _, h => ⟨h.1.symm, h.1 ▸ h.2⟩
  | .cup _, _, _, h => ⟨h.2.1, h.1, by have := h.2.2; omega⟩
  | .cap _, _, _, h => ⟨h.2.1, h.1, by have := h.2.2; omega⟩
  | .comp _ _, _, _, h => Relation.EqvGen.symm _ _ h
  | .tensor f g, _, _, h => by
      rcases h with h | ⟨c, d, hcd, rfl, rfl⟩
      · exact Or.inl (conn_symm f h)
      · exact Or.inr ⟨d, c, conn_symm g hcd, rfl, rfl⟩

/-- The places of a composite with its middle word: the source of the first arm, the middle word, the target of the
second arm. -/
def CompIn (f g : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ) : Prop :=
  (x.1 = 0 ∧ x.2 < srcLen ws f) ∨ x.1 = 1 ∨ (x.1 = 2 ∧ x.2 < tgtLen ws g)

/-- **Two distinct places on one strand lie on the boundary.** -/
theorem conn_inPlace : ∀ (r : SymPlGH.Record.Direct.Expr) {a b : Bool × ℕ},
    Conn ws listOne tsrc r a b → a = b ∨ (InPlace ws r a ∧ InPlace ws r b)
  | .coupon l s t, a, b, h => by
      right
      rcases h.2 with ⟨ha1, ham, i, hi, -, rfl⟩ | ⟨hb1, hbm, i, hi, -, rfl⟩
      · refine ⟨by simp [InPlace, tgtLen, ha1, ham], ?_⟩
        split_ifs with hin
        · simpa [InPlace, srcLen] using hin
        · simp only [InPlace, tgtLen, ↓reduceIte]
          omega
      · refine ⟨?_, by simp [InPlace, tgtLen, hb1, hbm]⟩
        split_ifs with hin
        · simpa [InPlace, srcLen] using hin
        · simp only [InPlace, tgtLen, ↓reduceIte]
          omega
  | .identity w, a, b, h => by
      right
      obtain ⟨h1, h2⟩ := h
      constructor <;> simp only [InPlace, srcLen, tgtLen] <;> split_ifs <;> omega
  | .cup w, a, b, h => by
      right
      obtain ⟨h1, h2, h3⟩ := h
      simp only [InPlace, tgtLen, h1, h2, ↓reduceIte]
      omega
  | .cap w, a, b, h => by
      right
      obtain ⟨h1, h2, h3⟩ := h
      simp only [InPlace, srcLen, h1, h2, Bool.false_eq_true, ↓reduceIte]
      omega
  | .comp f g, a, b, h => by
      have key : ∀ x y, Relation.EqvGen (CompRel ws listOne tsrc f g) x y →
          x = y ∨ (CompIn ws f g x ∧ CompIn ws f g y) := by
        intro x y hxy
        induction hxy with
        | rel x y hr =>
            rcases hr with ⟨c, d, hcd, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩
            · rcases conn_inPlace f hcd with rfl | ⟨hc, hd⟩
              · exact Or.inl rfl
              · right
                constructor
                · rcases c with ⟨_ | _, c2⟩ <;> simp_all [CompIn, compFirst, InPlace]
                · rcases d with ⟨_ | _, d2⟩ <;> simp_all [CompIn, compFirst, InPlace]
            · rcases conn_inPlace g hcd with rfl | ⟨hc, hd⟩
              · exact Or.inl rfl
              · right
                constructor
                · rcases c with ⟨_ | _, c2⟩ <;> simp_all [CompIn, compSecond, InPlace]
                · rcases d with ⟨_ | _, d2⟩ <;> simp_all [CompIn, compSecond, InPlace]
        | refl => exact Or.inl rfl
        | symm x y _ ih =>
            rcases ih with rfl | ⟨h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h2, h1⟩
        | trans x y z _ _ ih1 ih2 =>
            rcases ih1 with rfl | ⟨h1, h2⟩
            · exact ih2
            · rcases ih2 with rfl | ⟨h3, h4⟩
              · exact Or.inr ⟨h1, h2⟩
              · exact Or.inr ⟨h1, h4⟩
      rcases key _ _ h with he | ⟨h1, h2⟩
      · left
        rcases a with ⟨_ | _, a2⟩ <;> rcases b with ⟨_ | _, b2⟩ <;> simp_all [compOuter]
      · right
        constructor
        · rcases a with ⟨_ | _, a2⟩ <;> simp_all [CompIn, compOuter, InPlace, srcLen, tgtLen]
        · rcases b with ⟨_ | _, b2⟩ <;> simp_all [CompIn, compOuter, InPlace, srcLen, tgtLen]
  | .tensor f g, a, b, h => by
      rcases h with h | ⟨c, d, hcd, rfl, rfl⟩
      · rcases conn_inPlace f h with rfl | ⟨ha, hb⟩
        · exact Or.inl rfl
        · right
          constructor
          · rcases a with ⟨_ | _, a2⟩ <;> simp_all [InPlace, srcLen, tgtLen] <;> omega
          · rcases b with ⟨_ | _, b2⟩ <;> simp_all [InPlace, srcLen, tgtLen] <;> omega
      · rcases conn_inPlace g hcd with rfl | ⟨hc, hd⟩
        · exact Or.inl rfl
        · right
          constructor
          · rcases c with ⟨_ | _, c2⟩ <;> simp_all [InPlace, srcLen, tgtLen, shiftPlace] <;> omega
          · rcases d with ⟨_ | _, d2⟩ <;> simp_all [InPlace, srcLen, tgtLen, shiftPlace] <;> omega

/-- The first element of `List.range m` with a property that only `j` has is `j`. -/
theorem find?_range_eq_of_unique {m j : ℕ} {p : ℕ → Bool} (hj : j < m) (hp : p j = true)
    (huniq : ∀ j' < m, p j' = true → j' = j) : (List.range m).find? p = some j := by
  cases h : (List.range m).find? p with
  | none =>
      exact absurd hp (by simpa using List.find?_eq_none.mp h j (List.mem_range.mpr hj))
  | some x =>
      rw [huniq x (List.mem_range.mp (List.mem_of_find?_eq_some h)) (List.find?_some h)]

/-- **A step inside a table reaches every other place its strand joins.** -/
theorem tableStep_of_join {l n m : ℕ} (hT : TableOnce tsrc l n m) {a b : Bool × ℕ}
    (h : TableJoin tsrc l n m a b ∨ TableJoin tsrc l n m b a) : tableStep tsrc l n m a = some b := by
  rcases h with ⟨ha1, ham, i, hi, hsrc, rfl⟩ | ⟨hb1, hbm, i, hi, hsrc, rfl⟩
  · rcases a with ⟨a1, a2⟩
    simp only at ha1 ham hsrc
    subst ha1
    simp [tableStep, ham, hsrc, hi]
  · rcases b with ⟨b1, b2⟩
    simp only at hb1 hbm hsrc
    subst hb1
    by_cases hin : i < n
    · simp only [hin, ↓reduceIte]
      have hfind := find?_range_eq_of_unique (p := fun j => decide (tsrc l n m j = some i)) hbm (by simpa using hsrc)
        fun j' hj' hp => hT.1 j' hj' b2 hbm i (by simpa using hp) hsrc
      simp [tableStep, hin, hfind]
    · simp only [hin, ↓reduceIte]
      have hj : i - n < m := by omega
      have hback := hT.2 (i - n) hj b2 hbm (by rw [Nat.add_sub_of_le (by omega)]; exact hsrc)
      simp [tableStep, hj, hback, hbm]

/-- **Every other place on a strand is the place reached** when every table continues every letter at most once. -/
theorem traceStrand_of_conn : ∀ (r : SymPlGH.Record.Direct.Expr), TablesOnce ws listOne tsrc r →
    ∀ {a b : Bool × ℕ}, Conn ws listOne tsrc r a b → b ≠ a → traceStrand ws listOne tsrc r a = some b
  | .coupon l s t, hT, a, b, h, _ => by
      simp only [traceStrand, h.1, ↓reduceIte]
      exact tableStep_of_join tsrc (hT h.1) h.2
  | .identity w, _, a, b, h, hne => by
      obtain ⟨h1, h2⟩ := h
      simp only [traceStrand, h2, ↓reduceIte, Option.some.injEq]
      rcases a with ⟨a1, a2⟩
      rcases b with ⟨b1, b2⟩
      simp only at h1
      subst h1
      cases a1 <;> cases b1 <;> simp_all
  | .cup w, _, a, b, h, _ => by
      obtain ⟨h1, h2, h3⟩ := h
      have hlt : a.2 < 2 * (ws.word w).length := by omega
      simp only [traceStrand, h1, true_and, hlt, ↓reduceIte]
      rcases b with ⟨b1, b2⟩
      simp only at h2 h3
      subst h2
      congr 2
      omega
  | .cap w, _, a, b, h, _ => by
      obtain ⟨h1, h2, h3⟩ := h
      have hlt : a.2 < 2 * (ws.word w).length := by omega
      simp only [traceStrand, h1, true_and, hlt, ↓reduceIte]
      rcases b with ⟨b1, b2⟩
      simp only at h2 h3
      subst h2
      congr 2
      omega
  | .comp f g, hT, a, b, h, hne => by
      have hf : ∀ {c d : Bool × ℕ}, Conn ws listOne tsrc f c d → d ≠ c →
          traceStrand ws listOne tsrc f c = some d := fun hcd e => traceStrand_of_conn f hT.1 hcd e
      have hg : ∀ {c d : Bool × ℕ}, Conn ws listOne tsrc g c d → d ≠ c →
          traceStrand ws listOne tsrc g c = some d := fun hcd e => traceStrand_of_conn g hT.2 hcd e
      -- the strands of the arms are involutions
      have invF : ∀ c d, traceStrand ws listOne tsrc f c = some d → traceStrand ws listOne tsrc f d = some c := by
        intro c d hcd
        by_cases e : c = d
        · subst e
          exact hcd
        · exact hf (conn_symm ws listOne tsrc f (conn_of_traceStrand ws listOne tsrc f c d hcd)) e
      have invG : ∀ c d, traceStrand ws listOne tsrc g c = some d → traceStrand ws listOne tsrc g d = some c := by
        intro c d hcd
        by_cases e : c = d
        · subst e
          exact hcd
        · exact hg (conn_symm ws listOne tsrc g (conn_of_traceStrand ws listOne tsrc g c d hcd)) e
      set P := compPartner (traceStrand ws listOne tsrc f) (traceStrand ws listOne tsrc g) with hP
      have hinv : ∀ u x y, P u x = some y → P u y = some x := by
        intro u x y hxy
        cases u
        · simp only [hP, compPartner] at hxy ⊢
          split_ifs at hxy with hx
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hxy
          simp only [compSecond_ge d, ↓reduceIte, secondPlace_compSecond, invG _ _ hd, Option.map_some,
            compSecond_secondPlace hx]
        · simp only [hP, compPartner] at hxy ⊢
          split_ifs at hxy with hx
          obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hxy
          simp only [compFirst_le d, ↓reduceIte, firstPlace_compFirst, invF _ _ hd, Option.map_some,
            compFirst_firstPlace hx]
      have hstart : P (!(compOuter a, !a.1).2) (compOuter a, !a.1).1 = none := by
        rcases a with ⟨_ | _, a2⟩ <;> simp [hP, compPartner, compOuter]
      have hQ : ∀ x y, CompRel ws listOne tsrc f g x y → y = x ∨ ∃ u, P u x = some y := by
        rintro x y (⟨c, d, hcd, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩)
        · by_cases e : d = c
          · exact Or.inl (by rw [e])
          · refine Or.inr ⟨true, ?_⟩
            simp only [hP, compPartner, compFirst_le c, ↓reduceIte, firstPlace_compFirst, hf hcd e, Option.map_some]
        · by_cases e : d = c
          · exact Or.inl (by rw [e])
          · refine Or.inr ⟨false, ?_⟩
            simp only [hP, compPartner, compSecond_ge c, ↓reduceIte, secondPlace_compSecond, hg hcd e,
              Option.map_some]
      have hsymm : ∀ x y, CompRel ws listOne tsrc f g x y → CompRel ws listOne tsrc f g y x := by
        rintro x y (⟨c, d, hcd, rfl, rfl⟩ | ⟨c, d, hcd, rfl, rfl⟩)
        · exact Or.inl ⟨d, c, conn_symm ws listOne tsrc f hcd, rfl, rfl⟩
        · exact Or.inr ⟨d, c, conn_symm ws listOne tsrc g hcd, rfl, rfl⟩
      have h' : Relation.EqvGen (CompRel ws listOne tsrc f g) (compOuter a) (compOuter b) := h
      obtain ⟨k, t, hk, htb⟩ := pairSeq_eqvGen hinv hstart hQ hsymm h'
      -- the state reaching `b` is the last one, through the arm of `b`
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
        cases k with
        | zero =>
            simp only [pairSeq, Option.some.injEq] at hk
            subst hk
            exact absurd (compOuter_inj htb).symm hne
        | succ k' => exact ⟨k', rfl⟩
      obtain ⟨⟨x', u'⟩, -, hst⟩ := pairSeq_pred P hk
      simp only [pairStep, Option.map_eq_some_iff] at hst
      obtain ⟨z, hz, rfl⟩ := hst
      simp only at htb
      subst htb
      have hlast : compExit (compOuter b, !u') = some b ∧ pairStep P (compOuter b, !u') = none := by
        cases u'
        · simp only [hP, compPartner] at hz
          split_ifs at hz with hx
          obtain ⟨d, -, hd⟩ := Option.map_eq_some_iff.mp hz
          rcases b with ⟨_ | _, b2⟩
          · rcases d with ⟨_ | _, d2⟩ <;> simp [compSecond, compOuter] at hd
          · simp [compExit, compOuter, pairStep, hP, compPartner]
        · simp only [hP, compPartner] at hz
          split_ifs at hz with hx
          obtain ⟨d, -, hd⟩ := Option.map_eq_some_iff.mp hz
          rcases b with ⟨_ | _, b2⟩
          · simp [compExit, compOuter, pairStep, hP, compPartner]
          · rcases d with ⟨_ | _, d2⟩ <;> simp [compFirst, compOuter] at hd
      -- every state of the walk lies among the places of the composite
      have ha : InPlace ws (.comp f g) a := by
        rcases conn_inPlace ws listOne tsrc (.comp f g) h with e | ⟨ha, -⟩
        · exact absurd e.symm hne
        · exact ha
      have hF : ∀ j t, pairSeq P j (compOuter a, !a.1) = some t →
          t ∈ ((Finset.range 3 ×ˢ Finset.range (srcLen ws f + tgtLen ws f + srcLen ws g + tgtLen ws g)) ×ˢ
            (Finset.univ : Finset Bool)) := by
        intro j
        cases j with
        | zero =>
            intro t ht
            simp only [pairSeq, Option.some.injEq] at ht
            subst ht
            rcases a with ⟨_ | _, a2⟩ <;> simp_all [compOuter, InPlace, srcLen, tgtLen] <;> omega
        | succ j =>
            intro t ht
            obtain ⟨⟨x, u⟩, -, hst⟩ := pairSeq_pred P ht
            simp only [pairStep, Option.map_eq_some_iff] at hst
            obtain ⟨y, hy, rfl⟩ := hst
            cases u
            · simp only [hP, compPartner] at hy
              split_ifs at hy with hx
              obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hy
              have hdin := inPlace_of_traceStrand ws listOne tsrc g hd
              rcases d with ⟨_ | _, d2⟩ <;> simp_all [compSecond, InPlace] <;> omega
            · simp only [hP, compPartner] at hy
              split_ifs at hy with hx
              obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hy
              have hdin := inPlace_of_traceStrand ws listOne tsrc f hd
              rcases d with ⟨_ | _, d2⟩ <;> simp_all [compFirst, InPlace] <;> omega
      have hlt := pairSeq_lt_card hinv hstart _ hF hk
      simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_bool] at hlt
      simp only [traceStrand]
      rw [← hP, pairRun_of_seq P (k' + 1) (6 * (srcLen ws f + tgtLen ws f + srcLen ws g + tgtLen ws g) + 1) _ _
        (by omega) hk hlast.2]
      exact hlast.1
  | .tensor f g, hT, a, b, h, hne => by
      rcases h with h | ⟨c, d, hcd, rfl, rfl⟩
      · rcases conn_inPlace ws listOne tsrc f h with e | ⟨ha, -⟩
        · exact absurd e.symm hne
        · have hlt : a.2 < if a.1 then tgtLen ws f else srcLen ws f := ha
          simp only [traceStrand, hlt, ↓reduceIte]
          exact traceStrand_of_conn f hT.1 h hne
      · have hdc : d ≠ c := fun e => hne (by rw [e])
        have hge : ¬ (shiftPlace (srcLen ws f) (tgtLen ws f) c).2 <
            if (shiftPlace (srcLen ws f) (tgtLen ws f) c).1 then tgtLen ws f else srcLen ws f := by
          rcases c with ⟨_ | _, c2⟩ <;> simp [shiftPlace]
        have hc : ((shiftPlace (srcLen ws f) (tgtLen ws f) c).1,
            (shiftPlace (srcLen ws f) (tgtLen ws f) c).2 -
              if (shiftPlace (srcLen ws f) (tgtLen ws f) c).1 then tgtLen ws f else srcLen ws f) = c := by
          rcases c with ⟨_ | _, c2⟩ <;> simp [shiftPlace]
        simp only [traceStrand, hge, ↓reduceIte, hc, traceStrand_of_conn g hT.2 hcd hdc, Option.map_some]

end Expr

/-! ## The table sources of the route on letters -/

/-- **The table sources of the route on letters** (for Lemma 14.13): with `n` input and `m` output letters,
those of the segments (`tableSrcAt`); at the enlarged strips the letter rule (`slLetterSrc`). -/
def letterSrcAt (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (l n m j : ℕ) : Option ℕ :=
  if l = transportLabel then tableSrcAt transportLabel coreOf l n m j else
    match coreOf l with
    | some (.sl _) => slLetterSrc n m j
    | _ => tableSrcAt transportLabel coreOf l n m j

section LetterSrc

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

/-- **The letter rule of an enlarged strip**: the letters of the far word and of its dual are joined by the cup of the
travelling word, and the letters of the leg continue. -/
theorem letterSrcAt_sl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.sl s)) (n m j : ℕ) :
    letterSrcAt transportLabel coreOf l n m j = slLetterSrc n m j := by
  simp [letterSrcAt, hl, hc]

/-- Off the enlarged strips the letter sources are those of the segments. -/
theorem letterSrcAt_of_ne_sl {l : ℕ} (h : ∀ s, coreOf l ≠ some (.sl s)) (n m j : ℕ) :
    letterSrcAt transportLabel coreOf l n m j = tableSrcAt transportLabel coreOf l n m j := by
  unfold letterSrcAt
  split_ifs with hl
  · rfl
  · split
    · rename_i s hs
      exact absurd hs (h s)
    · rfl

/-- **An enlarged strip continues every letter at most once** at its arity: `n` input letters, the far word of `k`
letters, `n + 2 * k` output letters. -/
theorem tableOnce_letterSrcAt_sl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.sl s))
    (n k : ℕ) : Expr.TableOnce (letterSrcAt transportLabel coreOf) l n (n + 2 * k) := by
  have hk : (n + 2 * k - n) / 2 = k := by omega
  simp only [Expr.TableOnce, letterSrcAt_sl hl hc, slLetterSrc, hk]
  refine ⟨fun j hj j' hj' i h h' => ?_, fun j hj j' hj' h => ?_⟩
  · split_ifs at h h' <;> simp only [Option.some.injEq] at h h' <;> omega
  · split_ifs at h with h1 h2 <;> simp only [Option.some.injEq] at h
    · simp only [show ¬ j < k from by omega, show ¬ j < k + n from by omega, show j < n + 2 * k from by omega,
        ↓reduceIte, Option.some.injEq]
      omega
    · omega
    · simp only [show j < k from by omega, ↓reduceIte, Option.some.injEq]
      omega

/-- **A transport continues every letter at most once** at its arity: as many output letters as input letters. -/
theorem tableOnce_letterSrcAt_transport (n : ℕ) :
    Expr.TableOnce (letterSrcAt transportLabel coreOf) transportLabel n n := by
  have he : ∀ n m j, letterSrcAt transportLabel coreOf transportLabel n m j = if j = 0 then none else some (j - 1) := by
    intro n m j
    simp [letterSrcAt, tableSrcAt]
  simp only [Expr.TableOnce, he]
  refine ⟨fun j hj j' hj' i h h' => ?_, fun j hj j' hj' h => ?_⟩
  · split_ifs at h h'
    simp only [Option.some.injEq] at h h'
    omega
  · split_ifs at h
    simp only [Option.some.injEq] at h
    omega

/-- **The unit of the enlarged COPY continues every letter at most once**: two input letters. -/
theorem tableOnce_letterSrcAt_cu {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.cu s))
    (m : ℕ) : Expr.TableOnce (letterSrcAt transportLabel coreOf) l 2 m := by
  have he : ∀ n m j, letterSrcAt transportLabel coreOf l n m j = cuSrc j := by
    intro n m j
    rw [letterSrcAt_of_ne_sl (l := l) (by simp [hc])]
    simp [tableSrcAt, hl, hc]
  simp only [Expr.TableOnce, he]
  refine ⟨fun j hj j' hj' i h h' => ?_, fun j hj j' hj' h => ?_⟩
  · unfold cuSrc at h h'
    split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h' <;> omega
  · unfold cuSrc at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> omega

/-- **The split of an enlarged leg continues every letter at most once**: three input letters. -/
theorem tableOnce_letterSrcAt_dp {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dp s))
    (m : ℕ) : Expr.TableOnce (letterSrcAt transportLabel coreOf) l 3 m := by
  have he : ∀ m j, letterSrcAt transportLabel coreOf l 3 m j = dpSrc 3 j := by
    intro m j
    rw [letterSrcAt_of_ne_sl (l := l) (by simp [hc])]
    simp [tableSrcAt, hl, hc]
  simp only [Expr.TableOnce, he]
  refine ⟨fun j hj j' hj' i h h' => ?_, fun j hj j' hj' h => ?_⟩
  · unfold dpSrc at h h'
    split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h' <;> omega
  · unfold dpSrc at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;>
      first
      | omega
      | (obtain rfl : j = 3 := by omega
         rfl)
      | (obtain rfl : j = 2 := by omega
         rfl)

/-- **An enlarged leaf continues every letter at most once** at its arity: two more input letters than output
letters. -/
theorem tableOnce_letterSrcAt_dl {l : ℕ} {s : Bool} (hl : l ≠ transportLabel) (hc : coreOf l = some (.dl s))
    (m : ℕ) : Expr.TableOnce (letterSrcAt transportLabel coreOf) l (m + 2) m := by
  have he : ∀ n m j, letterSrcAt transportLabel coreOf l n m j = some (j + 1) := by
    intro n m j
    rw [letterSrcAt_of_ne_sl (l := l) (by simp [hc])]
    simp [tableSrcAt, hl, hc]
  simp only [Expr.TableOnce, he, Option.some.injEq]
  exact ⟨fun j _ j' _ i h h' => by omega, fun j _ j' hj' h => by omega⟩

/-- **A table that starts the strands of all its output letters continues none**: the closures of the charts and
every table that is no transport and no island core coupon. -/
theorem tableOnce_letterSrcAt_fresh {l : ℕ} (hl : l ≠ transportLabel)
    (hc : coreOf l = none ∨ ∃ s ch, coreOf l = some (.cl s ch)) (n m : ℕ) :
    Expr.TableOnce (letterSrcAt transportLabel coreOf) l n m := by
  have he : ∀ n m j, letterSrcAt transportLabel coreOf l n m j = none := by
    intro n m j
    rcases hc with hc | ⟨s, ch, hc⟩
    · rw [letterSrcAt_of_ne_sl (l := l) (by simp [hc])]
      simp [tableSrcAt, hl, hc]
    · rw [letterSrcAt_of_ne_sl (l := l) (by simp [hc])]
      simp [tableSrcAt, hl, hc]
  simp [Expr.TableOnce, he]

end LetterSrc

end SymPlGH.Record.Direct
