module

public import SymPlGH.Even.Direct.TerminalFlow

/-!
# Values along the strands of a recipe

Lemmas 14.23 and 14.34 (the position of a strand at a piece is its start variable carried along the
strand: unchanged through the continuations of Lemma 14.23, and moved by `h_c` across a branch of the reference with
the list `h`; a start reader is applied after the stored state, directly on its letter).

A walk alternating between two involutive partner maps without fixed points visits every element at most once
(`pairSeq_elem_unique`), so a partner of an element of the walk is its neighbour in the walk (`pairSeq_partner`). A
value given at the first element and multiplied by a factor at every step (`walkVal`) is then carried from every element
of the walk to each of its partners by the factor of the step (`walkVal_partner`), when the factor of a step back is the
inverse of the factor of the step forth.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Walk

variable {α : Type} {P : Bool → α → Option α}

/-- **Every element is visited at most once** by a walk alternating between involutive partner maps without fixed points
from a first element without a partner of the kind it does not leave through. -/
theorem pairSeq_elem_unique (hinv : ∀ u x y, P u x = some y → P u y = some x) (hfix : ∀ u x, P u x ≠ some x)
    {s : α × Bool} (hstart : P (!s.2) s.1 = none) :
    ∀ (d : ℕ) {i : ℕ} {e : α} {w w' : Bool}, pairSeq P i s = some (e, w) → pairSeq P (i + d) s = some (e, w') →
      d = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i e w w' hi hj
  by_cases hww : w' = w
  · subst hww
    have := pairSeq_inj hinv hstart i (i + d) hi hj
    omega
  · have hw' : w' = !w := by cases w <;> cases w' <;> simp_all
    subst hw'
    rcases Nat.lt_or_ge d 2 with hd | hd
    · rcases Nat.lt_or_ge d 1 with hd1 | hd1
      · omega
      · obtain rfl : d = 1 := by omega
        rw [pairSeq_succ', hi] at hj
        simp only [Option.bind_some, pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hj
        obtain ⟨y, hy, rfl, -⟩ := hj
        exact absurd hy (hfix _ _)
    · -- the neighbours of the two visits are one element visited twice, nearer
      have hn1 : ∃ e₁, P w e = some e₁ := by
        rw [show i + d = (i + 1) + (d - 1) by omega] at hj
        obtain ⟨t, ht⟩ := pairSeq_some_of_le P hj (i + 1) (by omega)
        rw [pairSeq_succ', hi] at ht
        simp only [Option.bind_some, pairStep, Option.map_eq_some_iff] at ht
        obtain ⟨y, hy, -⟩ := ht
        exact ⟨y, hy⟩
      obtain ⟨e₁, he₁⟩ := hn1
      have h1 : pairSeq P (i + 1) s = some (e₁, !w) := pairSeq_succ_of P hi (by simp [pairStep, he₁])
      obtain ⟨t, ht, hst⟩ := pairSeq_pred P (show pairSeq P (i + (d - 1) + 1) s = some (e, !w) by
        rw [show i + (d - 1) + 1 = i + d by omega]; exact hj)
      obtain ⟨x, u⟩ := t
      simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hst
      obtain ⟨y, hy, rfl, hu⟩ := hst
      have hu' : u = w := by cases u <;> cases w <;> simp_all
      subst hu'
      have hx : x = e₁ := by
        have := hinv _ _ _ hy
        rw [he₁] at this
        exact (Option.some.inj this).symm
      subst hx
      have h2 : pairSeq P ((i + 1) + (d - 2)) s = some (x, u) := by
        rw [show i + 1 + (d - 2) = i + (d - 1) by omega]
        exact ht
      have := ih (d - 2) (by omega) h1 h2
      have hd2 : d = 2 := by omega
      subst hd2
      simp only [show i + 1 + (2 - 2) = i + 1 by omega] at h2
      rw [h1] at h2
      simp at h2

/-- **A partner of an element of a walk is its neighbour in the walk**: the next element when the walk leaves through
the partner, the previous one otherwise. -/
theorem pairSeq_partner (hinv : ∀ u x y, P u x = some y → P u y = some x) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) {k : ℕ} {e e' : α} {w u : Bool} (hk : pairSeq P k s = some (e, w))
    (he : P u e = some e') :
    (u = w ∧ pairSeq P (k + 1) s = some (e', !w)) ∨ (u ≠ w ∧ ∃ k', k = k' + 1 ∧ pairSeq P k' s = some (e', u)) := by
  by_cases huw : u = w
  · subst huw
    exact Or.inl ⟨rfl, pairSeq_succ_of P hk (by simp [pairStep, he])⟩
  · right
    refine ⟨huw, ?_⟩
    cases k with
    | zero =>
        simp only [pairSeq, Option.some.injEq] at hk
        subst hk
        have hu : u = !w := by cases u <;> cases w <;> simp_all
        simp only [hu] at he
        rw [hstart] at he
        simp at he
    | succ k =>
        obtain ⟨⟨x, v⟩, hx, hst⟩ := pairSeq_pred P hk
        simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hst
        obtain ⟨y, hy, rfl, hv⟩ := hst
        have hv' : v = u := by cases u <;> cases v <;> cases w <;> simp_all
        subst hv'
        have := hinv _ _ _ hy
        rw [he] at this
        obtain rfl := Option.some.inj this
        exact ⟨k, rfl, hx⟩

variable {L : ExactFieldPresentation} {R : RecordDatum L} (fac : Bool → α → AccTerm)

/-- **The values along a walk**: the value at the first element, multiplied at every step by the factor of the step. -/
def walkVal (P : Bool → α → Option α) (s : α × Bool) (v₀ : AccTerm) : ℕ → AccTerm
  | 0 => v₀
  | k + 1 =>
      match pairSeq P k s with
      | some t => .mul (fac t.2 t.1) (walkVal P s v₀ k)
      | none => walkVal P s v₀ k

/-- The walk value after one more step multiplies by the factor of that step. -/
theorem walkVal_succ {s : α × Bool} {v₀ : AccTerm} {k : ℕ} {t : α × Bool} (h : pairSeq P k s = some t) :
    walkVal fac P s v₀ (k + 1) = .mul (fac t.2 t.1) (walkVal fac P s v₀ k) := by
  simp [walkVal, h]

/-- **A value along a walk is carried to every partner by the factor of the step**, when the factor of a step back is
the inverse of the factor of the step forth. -/
theorem walkVal_partner (hinv : ∀ u x y, P u x = some y → P u y = some x)
    (hfac : ∀ u x y, P u x = some y → AccSame (fac u y) (.inv (fac u x))) {s : α × Bool}
    (hstart : P (!s.2) s.1 = none) (v₀ : AccTerm) {k : ℕ} {e e' : α} {w u : Bool}
    (hk : pairSeq P k s = some (e, w)) (he : P u e = some e') :
    ∃ k' w', pairSeq P k' s = some (e', w') ∧
      AccSame (walkVal fac P s v₀ k') (.mul (fac u e) (walkVal fac P s v₀ k)) := by
  rcases pairSeq_partner hinv hstart hk he with ⟨rfl, h⟩ | ⟨-, k', rfl, h⟩
  · exact ⟨k + 1, !u, h, fun _ _ leaf fr => by rw [walkVal_succ fac hk]⟩
  · refine ⟨k', u, h, fun _ _ leaf fr => ?_⟩
    rw [walkVal_succ fac h]
    have h1 := hfac u e' e (hinv _ _ _ he) _ leaf fr
    simp only [AccTerm.eval] at h1 ⊢
    rw [h1, ← mul_assoc, inv_mul_cancel, one_mul]

end Walk

/-! ## The cut strands of a recipe -/

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)

open Classical in
/-- **The partners of the ends of a recipe cut at the letters `Cut`** (Lemma 14.34: a circle is cut at its
read): of kind `true` the other end of a letter that is not cut, of kind `false` the partner through a join. -/
def cutPartner (r : SymPlGH.Record.Direct.Expr) (u : Bool) (e : (ℕ × ℕ) × Bool) : Option ((ℕ × ℕ) × Bool) :=
  if u then (if Cut e.1 then none else some (e.1, !e.2)) else joinPartner ws listOne tsrc r e

/-- An end of a cut strand without a partner of one of the two kinds. -/
def CutFree (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  cutPartner ws listOne tsrc Cut r false e = none ∨ cutPartner ws listOne tsrc Cut r true e = none

/-- Two ends of one cut strand. -/
def CutLinked (r : SymPlGH.Record.Direct.Expr) : (ℕ × ℕ) × Bool → (ℕ × ℕ) × Bool → Prop :=
  Relation.EqvGen fun x y => ∃ u, cutPartner ws listOne tsrc Cut r u x = some y

open Classical in
/-- The kind of partner the walk from a free end leaves through: the other end of its letter, unless it is cut. -/
def startKind (e : (ℕ × ℕ) × Bool) : Bool := decide (¬ Cut e.1)

variable (lab : ℕ → List LabelSeg)

/-- **An end at which a strand starts** (Lemma 14.34): an end of a letter that is not cut, at which
the strand enters its
letter. -/
def StartEnd (e : (ℕ × ℕ) × Bool) : Prop := ¬ Cut e.1 ∧ endOut lab e = false

/-- **The anchor of a cut strand** (Lemmas 14.34 and 14.36: a circle starts at its cut): an end without a partner at
which the strand starts, when there is one; else an end without a partner that is the first end of its letter, when
there is one (on a circle, the first end of its cut letter); and else any end without a partner. -/
def anchorOf (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  Classical.epsilon fun a => CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a ∧
    (StartEnd Cut lab a ∨ (¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧
      StartEnd Cut lab b) ∧
      (a.2 = false ∨ ¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ b.2 = false))

variable {L : ExactFieldPresentation} {R : RecordDatum L} (fac : Bool → (ℕ × ℕ) × Bool → AccTerm)
  (anchorVal : (ℕ × ℕ) × Bool → AccTerm)

open Classical in
/-- **The value of an end** (Lemma 14.34): the value at the anchor of its cut strand, carried along the walk
from the anchor by the factors of the steps. -/
def endVal (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : AccTerm :=
  walkVal fac (cutPartner ws listOne tsrc Cut r)
    (anchorOf ws listOne tsrc Cut lab r e, startKind Cut (anchorOf ws listOne tsrc Cut lab r e))
    (anchorVal (anchorOf ws listOne tsrc Cut lab r e))
    (if h : ∃ k w, pairSeq (cutPartner ws listOne tsrc Cut r) k
        (anchorOf ws listOne tsrc Cut lab r e, startKind Cut (anchorOf ws listOne tsrc Cut lab r e)) = some (e, w)
      then Nat.find h else 0)

variable {ws listOne tsrc Cut lab}

/-- The cut partner is an involution for recipes using each table once. -/
theorem cutPartner_inv {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) :
    ∀ u e e', cutPartner ws listOne tsrc Cut r u e = some e' → cutPartner ws listOne tsrc Cut r u e' = some e
  | true, e, e', h => by
      unfold cutPartner at h ⊢
      by_cases hc : Cut e.1
      · simp [hc] at h
      · simp only [↓reduceIte, hc, Option.some.injEq] at h
        subst h
        simp [hc]
  | false, e, e', h => by
      simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact joinPartner_inv ws listOne tsrc r hnd hT h

/-- For a typed recipe, the cut partner of an end has the opposite output flag under the labels. -/
theorem cutPartner_out {r : SymPlGH.Record.Direct.Expr} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) :
    ∀ u e e', cutPartner ws listOne tsrc Cut r u e = some e' → endOut lab e' = !endOut lab e
  | true, e, e', h => by
      unfold cutPartner at h
      by_cases hc : Cut e.1
      · simp [hc] at h
      · simp only [↓reduceIte, hc, Option.some.injEq] at h
        subst h
        dsimp only [endOut]
        cases (labOf lab e.1).2.2 <;> cases e.2 <;> rfl
  | false, e, e', h => by
      simp only [cutPartner, Bool.false_eq_true, ↓reduceIte] at h
      exact joinPartner_out ws listOne tsrc lab hL hT hC h

/-- A cut-free end has no cut partner of the opposite kind. -/
theorem startKind_none {r : SymPlGH.Record.Direct.Expr} {a : (ℕ × ℕ) × Bool}
    (ha : CutFree ws listOne tsrc Cut r a) : cutPartner ws listOne tsrc Cut r (!startKind Cut a) a = none := by
  unfold startKind
  by_cases hc : Cut a.1
  · simp [cutPartner, hc]
  · rcases ha with ha | ha
    · simpa [hc] using ha
    · simp [cutPartner, hc] at ha

/-- Cut-linked ends have the same anchor. -/
theorem anchorOf_congr {r : SymPlGH.Record.Direct.Expr} {e e' : (ℕ × ℕ) × Bool}
    (h : CutLinked ws listOne tsrc Cut r e e') :
    anchorOf ws listOne tsrc Cut lab r e = anchorOf ws listOne tsrc Cut lab r e' := by
  have key : ∀ z, CutLinked ws listOne tsrc Cut r e z ↔ CutLinked ws listOne tsrc Cut r e' z := fun z =>
    ⟨fun hz => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hz,
      fun hz => Relation.EqvGen.trans _ _ _ h hz⟩
  unfold anchorOf
  congr 1
  funext a
  simp only [key]

/-- **The anchor of a cut strand holds its choice**: an end without a partner of the strand, at which it starts when it
starts at one, and else the first end of its letter when one of the ends without a partner is. -/
theorem anchorOf_choice {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : ∃ a, CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a) :
    CutFree ws listOne tsrc Cut r (anchorOf ws listOne tsrc Cut lab r e) ∧
      CutLinked ws listOne tsrc Cut r e (anchorOf ws listOne tsrc Cut lab r e) ∧
        (StartEnd Cut lab (anchorOf ws listOne tsrc Cut lab r e) ∨
          (¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ StartEnd Cut lab b) ∧
          ((anchorOf ws listOne tsrc Cut lab r e).2 = false ∨
            ¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ b.2 = false)) := by
  refine Classical.epsilon_spec (p := fun a => CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a ∧
    (StartEnd Cut lab a ∨ (¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧
      StartEnd Cut lab b) ∧
      (a.2 = false ∨ ¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ b.2 = false))) ?_
  by_cases hs : ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ StartEnd Cut lab b
  · obtain ⟨b, h1, h2, h3⟩ := hs
    exact ⟨b, h1, h2, Or.inl h3⟩
  · by_cases hf : ∃ b, CutFree ws listOne tsrc Cut r b ∧ CutLinked ws listOne tsrc Cut r e b ∧ b.2 = false
    · obtain ⟨b, h1, h2, h3⟩ := hf
      exact ⟨b, h1, h2, Or.inr ⟨hs, Or.inl h3⟩⟩
    · obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, h1, h2, Or.inr ⟨hs, Or.inr hf⟩⟩

/-- The anchor of an end linked to a cut-free end is cut free and linked to the end. -/
theorem anchorOf_spec {r : SymPlGH.Record.Direct.Expr} {e : (ℕ × ℕ) × Bool}
    (h : ∃ a, CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a) :
    CutFree ws listOne tsrc Cut r (anchorOf ws listOne tsrc Cut lab r e) ∧
      CutLinked ws listOne tsrc Cut r e (anchorOf ws listOne tsrc Cut lab r e) ∧
        (StartEnd Cut lab (anchorOf ws listOne tsrc Cut lab r e) ∨ ¬ ∃ b, CutFree ws listOne tsrc Cut r b ∧
          CutLinked ws listOne tsrc Cut r e b ∧ StartEnd Cut lab b) := by
  obtain ⟨h1, h2, h3⟩ := anchorOf_choice (lab := lab) h
  exact ⟨h1, h2, h3.imp_right And.left⟩

/-- Every end of a cut strand is visited by the walk from an end of it without a partner. -/
theorem cut_visit {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    {a : (ℕ × ℕ) × Bool} (ha : CutFree ws listOne tsrc Cut r a) {z : (ℕ × ℕ) × Bool}
    (hz : CutLinked ws listOne tsrc Cut r a z) :
    ∃ k w, pairSeq (cutPartner ws listOne tsrc Cut r) k (a, startKind Cut a) = some (z, w) := by
  have hinv := cutPartner_inv (Cut := Cut) hnd hT
  obtain ⟨k, ⟨z', w⟩, hk, hz'⟩ := pairSeq_eqvGen (s := (a, startKind Cut a)) hinv (startKind_none ha)
    (Q := fun x y => ∃ u, cutPartner ws listOne tsrc Cut r u x = some y) (fun _ _ h => Or.inr h)
    (fun x y ⟨u, h⟩ => ⟨u, hinv u x y h⟩) hz
  simp only at hz'
  subst hz'
  exact ⟨k, w, hk⟩

open Classical in
/-- **The value of an end is carried to every partner by the factor of the step** (Lemma 14.34), when the
cut strand has an end without a partner, the factors of a step back are the inverses of the factors of the step forth,
and no partner is the end itself. -/
theorem endVal_partner {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) (hT : r.TablesOnce ws listOne tsrc)
    (hfix : ∀ u x, cutPartner ws listOne tsrc Cut r u x ≠ some x)
    (hfac : ∀ u x y, cutPartner ws listOne tsrc Cut r u x = some y → AccSame (fac u y) (.inv (fac u x)))
    {e e' : (ℕ × ℕ) × Bool}
    (hfree : ∃ a, CutFree ws listOne tsrc Cut r a ∧ CutLinked ws listOne tsrc Cut r e a)
    {u : Bool} (he : cutPartner ws listOne tsrc Cut r u e = some e') :
    AccSame (endVal ws listOne tsrc Cut lab fac anchorVal r e')
      (.mul (fac u e) (endVal ws listOne tsrc Cut lab fac anchorVal r e)) := by
  have hinv := cutPartner_inv (Cut := Cut) hnd hT
  have hlink : CutLinked ws listOne tsrc Cut r e e' := Relation.EqvGen.rel _ _ ⟨u, he⟩
  obtain ⟨hfa, hea, -⟩ := anchorOf_spec (lab := lab) hfree
  have hae : anchorOf ws listOne tsrc Cut lab r e' = anchorOf ws listOne tsrc Cut lab r e :=
    (anchorOf_congr hlink).symm
  have hstart := startKind_none hfa
  have h1 := cut_visit hnd hT hfa (Relation.EqvGen.symm _ _ hea)
  have h2 := cut_visit hnd hT hfa (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hea) hlink)
  unfold endVal
  rw [hae]
  rw [dite_eq_left h1, dite_eq_left h2]
  obtain ⟨w1, hw1⟩ := Nat.find_spec h1
  obtain ⟨k', w', hk', hval⟩ := walkVal_partner fac hinv hfac hstart
    (anchorVal (anchorOf ws listOne tsrc Cut lab r e)) hw1 he
  obtain ⟨w2, hw2⟩ := Nat.find_spec h2
  have hidx : Nat.find h2 = k' := by
    rcases le_total (Nat.find h2) k' with hle | hle
    · have := pairSeq_elem_unique hinv hfix hstart (k' - Nat.find h2) hw2
        (by rw [Nat.add_sub_cancel' hle]; exact hk')
      omega
    · have := pairSeq_elem_unique hinv hfix hstart (Nat.find h2 - k') hk'
        (by rw [Nat.add_sub_cancel' hle]; exact hw2)
      omega
  rw [hidx]
  exact hval

/-- **Two ends of one cut strand at which it starts are equal**: the walk from one meets the other only as its last
end, where the strand leaves its letter. -/
theorem startEnd_unique {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {a b : (ℕ × ℕ) × Bool} (ha : CutFree ws listOne tsrc Cut r a)
    (hsa : StartEnd Cut lab a) (hb : CutFree ws listOne tsrc Cut r b) (hsb : StartEnd Cut lab b)
    (hab : CutLinked ws listOne tsrc Cut r b a) : a = b := by
  have hinv := cutPartner_inv (Cut := Cut) hnd hT
  obtain ⟨k, w, hk⟩ := cut_visit hnd hT hb hab
  have hkind : startKind Cut b = true := by simp [startKind, hsb.1]
  cases k with
  | zero =>
      simp only [pairSeq, Option.some.injEq, Prod.mk.injEq] at hk
      exact hk.1.symm
  | succ k =>
      exfalso
      -- the end `a` was reached through a partner, so the missing partner is of the kind it leaves through
      obtain ⟨⟨x, v⟩, -, hst⟩ := pairSeq_pred _ hk
      simp only [pairStep, Option.map_eq_some_iff, Prod.mk.injEq] at hst
      obtain ⟨y, hy, hya, hv⟩ := hst
      rw [hya] at hy
      have hback := hinv _ _ _ hy
      have hlet : cutPartner ws listOne tsrc Cut r true a ≠ none := by simp [cutPartner, hsa.1]
      have hjoin : cutPartner ws listOne tsrc Cut r false a = none := by
        rcases ha with h | h
        · exact h
        · exact absurd h hlet
      have hv' : v = true := by
        cases v
        · rw [hjoin] at hback
          simp at hback
        · rfl
      subst hv'
      -- parity: the walk flips the direction at every step
      have hflip := pairSeq_flip (cutPartner_out (Cut := Cut) hL hTy hC) (k + 1) hk
      simp only [hsa.2, hsb.2, hkind] at hflip
      simp at hv
      subst hv
      simp at hflip

open Classical in
/-- **At the anchor of its cut strand the value is the anchor value.** -/
theorem endVal_of_anchor {r : SymPlGH.Record.Direct.Expr} {a : (ℕ × ℕ) × Bool}
    (ha : anchorOf ws listOne tsrc Cut lab r a = a) :
    endVal ws listOne tsrc Cut lab fac anchorVal r a = anchorVal a := by
  unfold endVal
  rw [ha]
  have h0 : ∃ k w, pairSeq (cutPartner ws listOne tsrc Cut r) k (a, startKind Cut a) = some (a, w) :=
    ⟨0, startKind Cut a, rfl⟩
  rw [dite_eq_left h0, (Nat.find_eq_zero h0).mpr ⟨startKind Cut a, rfl⟩]
  rfl

/-- **An end at which a cut strand starts is its own anchor.** -/
theorem anchorOf_startEnd {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup)
    (hT : r.TablesOnce ws listOne tsrc) (hL : r.LabelTyped lab ws listOne tsrc) (hTy : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) {a : (ℕ × ℕ) × Bool} (ha : CutFree ws listOne tsrc Cut r a)
    (hsa : StartEnd Cut lab a) : anchorOf ws listOne tsrc Cut lab r a = a := by
  obtain ⟨h1, h2, h3⟩ := anchorOf_spec (lab := lab) (e := a) ⟨a, ha, Relation.EqvGen.refl _⟩
  rcases h3 with h3 | h3
  · exact startEnd_unique hnd hT hL hTy hC h1 h3 ha hsa h2
  · exact absurd ⟨a, ha, Relation.EqvGen.refl _, hsa⟩ h3

end Expr

end SymPlGH.Record.Direct
