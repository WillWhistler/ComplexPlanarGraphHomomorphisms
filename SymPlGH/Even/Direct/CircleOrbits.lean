module

public import SymPlGH.Even.Direct.Replay.ReplayCircleCuts
public import SymPlGH.Even.Direct.TerminalCircles
public import SymPlGH.Even.Direct.CircleCutsRename

/-!
# The circles of a recipe as the unmarked orbits of its doubled ends

Lemma 14.34 (a strand is a maximal path of one letter through the continuations,
or a circle) and Lemma 14.23 (a circle inside an owner is cut at a read cap;
the positions are computed without expanding the words). The circles are found on the doubled ends: a state is an end
and the kind of partner to follow next, and it goes to the partner of that kind with the other kind, staying at a
missing partner.

Two partner maps of an end, the other end of its letter and its partner through a join, give the step of the doubled
ends (`endStep`). When the partner maps are involutions the step is injective, and on a finite set of ends closed under
the partners every state returns to itself, so the orbits of the step are classes (`StepOrbit.symm`). The kind swap
conjugates the step to its inverse, so the orbits of a state and of its kind swap cover the states over the strand of
its end (`stepOrbit_or_swap`). A missing partner on the strand joins the two (`stepOrbit_swap_of_missing`): the strand
is a path, with one orbit, and that orbit passes the missing partner (`orbitMarked_iff`). A colouring of the ends
reversed by every partner separates them when no partner on the strand is missing (`not_stepOrbit_swap`): the strand
is a circle, with two orbits, neither passing a missing partner.

For a recipe and the ends of its letters off the rails (`Expr.OffRailEnd`):

* the strands of the ends are the strands of the letters (`Expr.endClass_iff_linked`);
* a letter lies on a circle inside the recipe exactly when its orbits pass no missing partner
  (`Expr.innerLetter_iff_not_marked`), and then its two orbits are distinct (`Expr.not_stepOrbit_swap_of_inner`);
* the cuts of the circles are the read cap letters whose orbit passes no missing partner and meets no earlier read
  cap letter (`Expr.mem_circleCutsOf_iff_orbit`);
* every unmarked orbit of an end off the rails is the orbit of exactly one cut in one of its two kinds
  (`Expr.existsUnique_cut_of_unmarked`), so the unmarked orbits are twice as many as the cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-! ## The step of the doubled ends -/

section DoubledEnds

variable {α : Type} (P : Bool → α → Option α)

/-- **The step of the doubled ends** (Lemma 14.34): from an end and the kind of partner to follow
next, to the partner of
that kind, staying at a missing partner, with the other kind. -/
def endStep (s : α × Bool) : α × Bool := ((P s.2 s.1).getD s.1, !s.2)

/-- The state of the same end with the other kind. -/
def kindSwap (s : α × Bool) : α × Bool := (s.1, !s.2)

/-- Partner maps that are involutions. -/
def PartnersInvolutive : Prop := ∀ u x y, P u x = some y → P u y = some x

/-- **Two states on one orbit of the step.** -/
def StepOrbit (s t : α × Bool) : Prop := ∃ k, (endStep P)^[k] s = t

/-- **The strand of an end**: the classes of the partners of both kinds. -/
def EndClass : α → α → Prop := Relation.EqvGen fun e e' => ∃ u, P u e = some e'

/-- **An orbit passing a missing partner**: a state on the orbit has no partner of its kind. -/
def OrbitMarked (s : α × Bool) : Prop := ∃ t, StepOrbit P s t ∧ P t.2 t.1 = none

variable {P}

/-- Swapping the kind twice is the identity. -/
@[simp] theorem kindSwap_kindSwap (s : α × Bool) : kindSwap (kindSwap s) = s := by
  simp [kindSwap]

/-- For involutive partners, the partner of the partner is the original end. -/
theorem getD_partner_partner (hP : PartnersInvolutive P) (u : Bool) (x : α) :
    (P u ((P u x).getD x)).getD ((P u x).getD x) = x := by
  cases h : P u x with
  | none => simp [h]
  | some y => simp [hP u x y h]

/-- **The step is injective** when the partner maps are involutions. -/
theorem endStep_injective (hP : PartnersInvolutive P) : Function.Injective (endStep P) := by
  rintro ⟨x, u⟩ ⟨y, v⟩ h
  simp only [endStep, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have huv : u = v := by cases u <;> cases v <;> simp_all
  subst huv
  have e := congrArg (fun z => (P u z).getD z) h1
  simp only [getD_partner_partner hP] at e
  rw [e]

/-- **The kind swap conjugates the step to its inverse.** -/
theorem endStep_kindSwap_endStep (hP : PartnersInvolutive P) (s : α × Bool) :
    endStep P (kindSwap (endStep P s)) = kindSwap s := by
  obtain ⟨x, u⟩ := s
  simp only [endStep, kindSwap, Bool.not_not, getD_partner_partner hP]

/-- For involutive partners, the end step reverses along kind swaps. -/
theorem iterate_endStep_kindSwap (hP : PartnersInvolutive P) :
    ∀ (k : ℕ) (s : α × Bool), (endStep P)^[k] (kindSwap ((endStep P)^[k] s)) = kindSwap s
  | 0, _ => rfl
  | k + 1, s => by
      have h1 : (endStep P)^[k + 1] s = endStep P ((endStep P)^[k] s) := Function.iterate_succ_apply' _ _ _
      have h2 : ∀ z, (endStep P)^[k + 1] z = (endStep P)^[k] (endStep P z) := fun _ => rfl
      rw [h1, h2, endStep_kindSwap_endStep hP]
      exact iterate_endStep_kindSwap hP k s

/-- The end step stays in a set closed under partners. -/
theorem endStep_mem {S : Set α} (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool} (hs : s.1 ∈ S) :
    (endStep P s).1 ∈ S := by
  obtain ⟨x, u⟩ := s
  cases h : P u x with
  | none => simpa [endStep, h] using hs
  | some y => simpa [endStep, h] using hS x hs u y h

/-- Iterating the end step stays in a set closed under partners. -/
theorem iterate_endStep_mem {S : Set α} (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool}
    (hs : s.1 ∈ S) : ∀ k, ((endStep P)^[k] s).1 ∈ S
  | 0 => hs
  | k + 1 => by
      have h1 : (endStep P)^[k + 1] s = endStep P ((endStep P)^[k] s) := Function.iterate_succ_apply' _ _ _
      rw [h1]
      exact endStep_mem hS (iterate_endStep_mem hS hs k)

/-- **Every state over a finite set of ends closed under the partners returns to itself.** -/
theorem endStep_returns (hP : PartnersInvolutive P) {S : Set α} (hfin : S.Finite)
    (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool} (hs : s.1 ∈ S) :
    ∃ n, 0 < n ∧ (endStep P)^[n] s = s := by
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (t := S ×ˢ (Set.univ : Set Bool))
    (f := fun k => (endStep P)^[k] s) (fun k => ⟨iterate_endStep_mem hS hs k, Set.mem_univ _⟩)
    (hfin.prod Set.finite_univ)
  refine ⟨b - a, by omega, (endStep_injective hP).iterate a ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hab.le]
  exact he.symm

/-- Every end is in its own step orbit. -/
theorem StepOrbit.refl (s : α × Bool) : StepOrbit P s s := ⟨0, rfl⟩

/-- Step orbits are transitive. -/
theorem StepOrbit.trans {s t w : α × Bool} (h : StepOrbit P s t) (h' : StepOrbit P t w) : StepOrbit P s w := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨l, rfl⟩ := h'
  exact ⟨l + k, Function.iterate_add_apply _ _ _ _⟩

/-- Step orbits are closed under one more end step. -/
theorem StepOrbit.step {s t : α × Bool} (h : StepOrbit P s t) : StepOrbit P s (endStep P t) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩

/-- **On a state that returns to itself the orbit relation is symmetric.** -/
theorem StepOrbit.symm {s t : α × Bool} (hs : ∃ n, 0 < n ∧ (endStep P)^[n] s = s) (h : StepOrbit P s t) :
    StepOrbit P t s := by
  obtain ⟨n, hn, hper⟩ := hs
  obtain ⟨k, rfl⟩ := h
  refine ⟨(n - 1) * k, ?_⟩
  have hk : (n - 1) * k + k = n * k := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
  rw [← Function.iterate_add_apply, hk, Function.iterate_mul]
  exact Function.iterate_fixed hper k

/-- **The kind swap reverses the orbits.** -/
theorem StepOrbit.swap (hP : PartnersInvolutive P) {s t : α × Bool} (h : StepOrbit P s t) :
    StepOrbit P (kindSwap t) (kindSwap s) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, iterate_endStep_kindSwap hP k s⟩

/-- An end and its end step are in the same end class. -/
theorem endClass_endStep (s : α × Bool) : EndClass P s.1 (endStep P s).1 := by
  obtain ⟨x, u⟩ := s
  show EndClass P x ((P u x).getD x)
  cases h : P u x with
  | none => exact Relation.EqvGen.refl x
  | some y => exact Relation.EqvGen.rel x y ⟨u, h⟩

/-- **An orbit stays on the strand of its end.** -/
theorem StepOrbit.end_class {s t : α × Bool} (h : StepOrbit P s t) : EndClass P s.1 t.1 := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
      have h1 : (endStep P)^[k + 1] s = endStep P ((endStep P)^[k] s) := Function.iterate_succ_apply' _ _ _
      rw [h1]
      exact Relation.EqvGen.trans _ _ _ ih (endClass_endStep _)

/-- For involutive partners, membership in a closed set is constant on end classes. -/
theorem mem_iff_of_endClass (hP : PartnersInvolutive P) {S : Set α} (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S)
    {x y : α} (h : EndClass P x y) : x ∈ S ↔ y ∈ S := by
  induction h with
  | rel x y h =>
      obtain ⟨u, hu⟩ := h
      exact ⟨fun hx => hS x hx u y hu, fun hy => hS y hy u x (hP u x y hu)⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Step orbits stay in a set closed under partners. -/
theorem mem_of_stepOrbit {S : Set α} (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s t : α × Bool}
    (hs : s.1 ∈ S) (h : StepOrbit P s t) : t.1 ∈ S := by
  obtain ⟨k, rfl⟩ := h
  exact iterate_endStep_mem hS hs k

section Cover

variable {S : Set α}

/-- **The orbits of a state and of its kind swap cover the states over the strand of its end.** -/
theorem stepOrbit_or_swap (hP : PartnersInvolutive P) (hfin : S.Finite)
    (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool} (hs : s.1 ∈ S) {e : α} (he : EndClass P s.1 e)
    (u : Bool) : StepOrbit P s (e, u) ∨ StepOrbit P s (e, !u) := by
  have hτs : (kindSwap s).1 ∈ S := hs
  have ret : ∀ t : α × Bool, t.1 ∈ S → ∃ n, 0 < n ∧ (endStep P)^[n] t = t := fun t ht =>
    endStep_returns hP hfin hS ht
  -- the states on the orbits of `s` and of its kind swap
  let C : α × Bool → Prop := fun t => StepOrbit P s t ∨ StepOrbit P (kindSwap s) t
  have memC : ∀ t, C t → t.1 ∈ S := by
    rintro t (ht | ht)
    · exact mem_of_stepOrbit hS hs ht
    · exact mem_of_stepOrbit hS hτs ht
  have closedStep : ∀ t, C t → C (endStep P t) := fun t ht => ht.imp StepOrbit.step StepOrbit.step
  have closedSwap : ∀ t, C t → C (kindSwap t) := by
    intro t ht
    have hk : (kindSwap t).1 ∈ S := memC t ht
    rcases ht with ht | ht
    · exact Or.inr ((ht.swap hP).symm (ret _ hk))
    · have h' := ht.swap hP
      rw [kindSwap_kindSwap] at h'
      exact Or.inl (h'.symm (ret _ hk))
  have key : ∀ x y, EndClass P x y → ((∀ v, C (x, v)) ↔ (∀ v, C (y, v))) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
        obtain ⟨u0, hu0⟩ := hxy
        have fwd : ∀ x y, P u0 x = some y → (∀ v, C (x, v)) → ∀ v, C (y, v) := by
          intro x y hxy hx v
          have h1 : C (y, !u0) := by
            have := closedStep _ (hx u0)
            simpa [endStep, hxy] using this
          have h2 : C (y, u0) := by simpa [kindSwap] using closedSwap _ h1
          by_cases hv : v = u0
          · rw [hv]; exact h2
          · have hv' : v = !u0 := by cases v <;> cases u0 <;> simp_all
            rw [hv']; exact h1
        exact ⟨fwd x y hu0, fwd y x (hP u0 x y hu0)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have base : ∀ v, C (s.1, v) := by
    intro v
    by_cases hv : v = s.2
    · left
      rw [hv]
      exact StepOrbit.refl _
    · right
      have hv' : v = !s.2 := by cases v <;> cases h : s.2 <;> simp_all
      rw [hv']
      exact StepOrbit.refl _
  rcases (key _ _ he).mp base u with h | h
  · exact Or.inl h
  · have h' := h.swap hP
    rw [kindSwap_kindSwap] at h'
    have he' : e ∈ S := mem_of_stepOrbit hS hτs h
    exact Or.inr (h'.symm (ret (e, !u) he'))

/-- **A missing partner on the strand joins the orbits of a state and of its kind swap**: the strand is a path, with
one orbit, which reaches the state of the missing partner. -/
theorem stepOrbit_swap_of_missing (hP : PartnersInvolutive P) (hfin : S.Finite)
    (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool} (hs : s.1 ∈ S) {e : α} (he : EndClass P s.1 e)
    {u : Bool} (hu : P u e = none) : StepOrbit P s (kindSwap s) ∧ StepOrbit P s (e, u) := by
  have he' : e ∈ S := (mem_iff_of_endClass hP hS he).mp hs
  have hstep : StepOrbit P (e, u) (kindSwap (e, u)) := ⟨1, by simp [endStep, kindSwap, hu]⟩
  have h0 : StepOrbit P s (e, u) := by
    rcases stepOrbit_or_swap hP hfin hS hs he u with h | h
    · exact h
    · exact h.trans (hstep.symm (endStep_returns hP hfin hS he'))
  exact ⟨h0.trans (hstep.trans (h0.swap hP)), h0⟩

/-- **An orbit passes a missing partner exactly when its strand has one.** -/
theorem orbitMarked_iff (hP : PartnersInvolutive P) (hfin : S.Finite)
    (hS : ∀ x ∈ S, ∀ u y, P u x = some y → y ∈ S) {s : α × Bool} (hs : s.1 ∈ S) :
    OrbitMarked P s ↔ ∃ e, EndClass P s.1 e ∧ ∃ u, P u e = none := by
  constructor
  · rintro ⟨t, ht, hn⟩
    exact ⟨t.1, ht.end_class, t.2, hn⟩
  · rintro ⟨e, he, u, hu⟩
    exact ⟨(e, u), (stepOrbit_swap_of_missing hP hfin hS hs he hu).2, hu⟩

end Cover

/-- **A colouring of the ends reversed by every partner separates the orbits of a state and of its kind swap when no
partner on the strand is missing**: the strand is a circle, with two orbits. -/
theorem not_stepOrbit_swap {s : α × Bool} (c : α → Bool)
    (hc : ∀ x, EndClass P s.1 x → ∀ u y, P u x = some y → c y = !c x)
    (hfull : ∀ x, EndClass P s.1 x → ∀ u, P u x ≠ none) : ¬ StepOrbit P s (kindSwap s) := by
  rintro ⟨k, hk⟩
  have inv : ∀ j, EndClass P s.1 ((endStep P)^[j] s).1 ∧
      (c ((endStep P)^[j] s).1 != ((endStep P)^[j] s).2) = (c s.1 != s.2) := by
    intro j
    induction j with
    | zero => exact ⟨Relation.EqvGen.refl _, rfl⟩
    | succ j ih =>
        obtain ⟨hcl, hcol⟩ := ih
        have h1 : (endStep P)^[j + 1] s = endStep P ((endStep P)^[j] s) := Function.iterate_succ_apply' _ _ _
        rw [h1]
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (hfull _ hcl ((endStep P)^[j] s).2)
        have hst : endStep P ((endStep P)^[j] s) = (y, !((endStep P)^[j] s).2) := by
          simp [endStep, hy]
        rw [hst]
        refine ⟨Relation.EqvGen.trans _ _ _ hcl (Relation.EqvGen.rel _ _ ⟨_, hy⟩), ?_⟩
        rw [← hcol, hc _ hcl _ y hy]
        cases c ((endStep P)^[j] s).1 <;> cases ((endStep P)^[j] s).2 <;> rfl
  have h := (inv k).2
  rw [hk] at h
  obtain ⟨x, u⟩ := s
  revert h
  simp only [kindSwap]
  cases c x <;> cases u <;> simp

end DoubledEnds

/-! ## The doubled ends of a recipe off the rails -/

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (rail : Letter → Bool)

/-- **An end of a letter of a recipe off the rails.** -/
def OffRailEnd (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : Prop :=
  e.1 ∈ positions ws r ∧ rail (letterOf ws e.1) = false

/-- A recipe has finitely many off-rail ends. -/
theorem offRailEnd_finite (r : SymPlGH.Record.Direct.Expr) : {e | OffRailEnd ws rail r e}.Finite := by
  refine ((positions ws r).toFinset ×ˢ (Finset.univ : Finset Bool)).finite_toSet.subset ?_
  intro e he
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset, Finset.coe_univ, Set.mem_univ,
    and_true]
  exact he.1

variable {ws listOne tsrc rail} {r : SymPlGH.Record.Direct.Expr}

/-- **The letters of one strand are both on the rails or both off them**, when the rails are closed under the dual. -/
theorem rail_eq_of_linked {lab : ℕ → List LabelSeg} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) (hrail : ∀ a, rail (dualLetter a) = rail a) {x y : ℕ × ℕ}
    (h : Linked ws listOne tsrc r x y) : rail (letterOf ws x) = rail (letterOf ws y) := by
  obtain ⟨φ, -, hxy⟩ := labLetter_of_linked ws listOne tsrc lab hL hT hC h
  rw [hxy]
  cases φ <;> simp [letterFlip, hrail]

/-- The letters of the two ends of a partner through a join lie on one strand. -/
theorem linked_of_joinPartner {e e' : (ℕ × ℕ) × Bool} (h : joinPartner ws listOne tsrc r e = some e') :
    Linked ws listOne tsrc r e.1 e'.1 := by
  obtain ⟨φ, hJ, -⟩ := joinPartner_joins ws listOne tsrc r h
  rcases hJ with hJ | hJ
  · exact Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)

/-- **A join pairs two letters both on the rails or both off them**, when the rails are closed under the dual. -/
theorem rail_eq_of_joinPartner {lab : ℕ → List LabelSeg} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) (hrail : ∀ a, rail (dualLetter a) = rail a) {e e' : (ℕ × ℕ) × Bool}
    (h : joinPartner ws listOne tsrc r e = some e') : rail (letterOf ws e.1) = rail (letterOf ws e'.1) :=
  rail_eq_of_linked hL hT hC hrail (linked_of_joinPartner h)

/-- **The ends off the rails are closed under the partners.** -/
theorem offRailEnd_partner {lab : ℕ → List LabelSeg} (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws)
    (hC : TablesContinue ws listOne tsrc r) (hrail : ∀ a, rail (dualLetter a) = rail a) :
    ∀ e ∈ {e | OffRailEnd ws rail r e}, ∀ u e', endPartner ws listOne tsrc r u e = some e' →
      e' ∈ {e | OffRailEnd ws rail r e} := by
  intro e he u e' h
  cases u
  · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨(joinPartner_mem ws listOne tsrc r h).2,
      (rail_eq_of_linked hL hT hC hrail (linked_of_joinPartner h)).symm.trans he.2⟩
  · simp only [endPartner, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact he

/-- **The strand of an end lies on the strand of its letter.** -/
theorem linked_of_endClass {e e' : (ℕ × ℕ) × Bool} (h : EndClass (endPartner ws listOne tsrc r) e e') :
    Linked ws listOne tsrc r e.1 e'.1 := by
  induction h with
  | rel e e' h =>
      obtain ⟨u, hu⟩ := h
      cases u
      · simp only [endPartner, Bool.false_eq_true, ↓reduceIte] at hu
        exact linked_of_joinPartner hu
      · simp only [endPartner, ↓reduceIte, Option.some.injEq] at hu
        subst hu
        exact Relation.EqvGen.refl _
  | refl e => exact Relation.EqvGen.refl _
  | symm e e' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans e e' e'' _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- **The strands of the ends are the strands of the letters.** -/
theorem endClass_iff_linked (hnd : r.addresses.Nodup) {x y : ℕ × ℕ} (a b : Bool) :
    EndClass (endPartner ws listOne tsrc r) (x, a) (y, b) ↔ Linked ws listOne tsrc r x y :=
  ⟨fun h => linked_of_endClass h, fun h => eqvGen_ends ws listOne tsrc hnd h a b⟩

/-- **A letter lies on a circle inside the recipe exactly when no partner on the strand of an end is missing.** -/
theorem innerLetter_iff_partners (hnd : r.addresses.Nodup) {x : ℕ × ℕ} (a : Bool) :
    InnerLetter ws listOne tsrc r x ↔
      ∀ e, EndClass (endPartner ws listOne tsrc r) (x, a) e → ∀ u, endPartner ws listOne tsrc r u e ≠ none := by
  constructor
  · intro hin e he u
    cases u
    · simpa [endPartner] using hin e.1 (linked_of_endClass he) e.2
    · simp [endPartner]
  · intro h y hy b
    simpa [endPartner] using h (y, b) ((endClass_iff_linked hnd a b).mpr hy) false

/-- The partners of a recipe with distinct addresses whose tables read every place once are involutions. -/
theorem partners_involutive (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc) :
    PartnersInvolutive (endPartner ws listOne tsrc r) :=
  endPartner_inv ws listOne tsrc r hnd hOnce

section Orbits

variable {lab : ℕ → List LabelSeg}

/-- **Two ends on one orbit lie on one strand.** -/
theorem linked_of_stepOrbit {x y : ℕ × ℕ} {a b u v : Bool}
    (h : StepOrbit (endPartner ws listOne tsrc r) ((x, a), u) ((y, b), v)) : Linked ws listOne tsrc r x y :=
  linked_of_endClass h.end_class

/-- **The orbits of an end off the rails and of its kind swap meet every state of its strand.** -/
theorem stepOrbit_of_linked (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {x y : ℕ × ℕ} {a : Bool} (hx : OffRailEnd ws rail r (x, a))
    (h : Linked ws listOne tsrc r x y) (u b v : Bool) :
    StepOrbit (endPartner ws listOne tsrc r) ((x, a), u) ((y, b), v) ∨
      StepOrbit (endPartner ws listOne tsrc r) ((x, a), u) ((y, b), !v) :=
  stepOrbit_or_swap (partners_involutive hnd hOnce) (offRailEnd_finite ws rail r) (offRailEnd_partner hL hT hC hrail)
    (s := ((x, a), u)) hx ((endClass_iff_linked hnd a b).mpr h) v

/-- **A letter off the rails lies on a circle inside the recipe exactly when its orbits pass no missing partner.** -/
theorem innerLetter_iff_not_marked (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {x : ℕ × ℕ} {a : Bool} (hx : OffRailEnd ws rail r (x, a))
    (u : Bool) : InnerLetter ws listOne tsrc r x ↔ ¬ OrbitMarked (endPartner ws listOne tsrc r) ((x, a), u) := by
  rw [orbitMarked_iff (partners_involutive hnd hOnce) (offRailEnd_finite ws rail r)
    (offRailEnd_partner hL hT hC hrail) (s := ((x, a), u)) hx, innerLetter_iff_partners hnd a]
  simp only [not_exists, not_and]

/-- **On a circle inside the recipe the two orbits of an end are distinct.** -/
theorem not_stepOrbit_swap_of_inner (hnd : r.addresses.Nodup) (hL : r.LabelTyped lab ws listOne tsrc)
    (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r) {x : ℕ × ℕ} (hin : InnerLetter ws listOne tsrc r x)
    (a u : Bool) :
    ¬ StepOrbit (endPartner ws listOne tsrc r) ((x, a), u) ((x, a), !u) :=
  not_stepOrbit_swap (s := ((x, a), u)) (endOut lab)
    (fun _ _ w y hy => endPartner_out ws listOne tsrc lab hL hT hC w _ y hy)
    ((innerLetter_iff_partners hnd a).mp hin)

end Orbits

/-! ## The cuts of the circles by the orbits -/

/-- **A letter whose two ends sit at the source side of their atom is a letter of a cap word.** -/
theorem mem_capAddrs_of_endPlace : ∀ (r : SymPlGH.Record.Direct.Expr) {x : ℕ × ℕ}, x.1 ∈ r.addresses →
    endPlace r (x, false) = 0 → endPlace r (x, true) = 0 → x.1 ∈ capAddrs r
  | .coupon _ s _, x, _, _, h => by
      by_cases hs : x.1 = s <;> simp [endPlace, hs] at h
  | .identity _, _, _, _, h => by simp [endPlace] at h
  | .cup _, _, _, _, h => by simp [endPlace] at h
  | .cap w, x, hx, _, _ => by simpa [addresses, capAddrs] using hx
  | .comp f g, x, hx, h0, h1 => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte] at h0 h1
        exact List.mem_append_left _ (mem_capAddrs_of_endPlace f hf h0 h1)
      · simp only [endPlace, hf, ↓reduceIte] at h0 h1
        have hg : x.1 ∈ g.addresses := by
          rcases List.mem_append.mp hx with h | h
          · exact absurd h hf
          · exact h
        exact List.mem_append_right _ (mem_capAddrs_of_endPlace g hg h0 h1)
  | .tensor f g, x, hx, h0, h1 => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte] at h0 h1
        exact List.mem_append_left _ (mem_capAddrs_of_endPlace f hf h0 h1)
      · simp only [endPlace, hf, ↓reduceIte] at h0 h1
        have hg : x.1 ∈ g.addresses := by
          rcases List.mem_append.mp hx with h | h
          · exact absurd h hf
          · exact h
        exact List.mem_append_right _ (mem_capAddrs_of_endPlace g hg h0 h1)

/-- A read cap letter is a letter of the recipe off the rails. -/
theorem offRailEnd_of_mem_capLetters {x : ℕ × ℕ} (hx : x ∈ capLetters ws rail r) (a : Bool) :
    OffRailEnd ws rail r (x, a) := by
  obtain ⟨hw, hlt, hr⟩ := (mem_capLetters ws rail).mp hx
  exact ⟨List.mem_flatMap.mpr ⟨x.1, capAddrs_sub r _ hw, (mem_posWord ws).mpr ⟨rfl, hlt⟩⟩, hr⟩

section Cuts

variable {lab : ℕ → List LabelSeg}

/-- **Every circle inside the recipe off the rails meets a read cap letter** (`exists_cap_of_inner`, with the rails
closed under the dual). -/
theorem exists_capLetter_of_inner (hnd : r.addresses.Nodup) (hL : r.LabelTyped lab ws listOne tsrc)
    (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r) (hrail : ∀ a, rail (dualLetter a) = rail a)
    {x : ℕ × ℕ} (hx : OffRailEnd ws rail r (x, false)) (hin : InnerLetter ws listOne tsrc r x) :
    ∃ z ∈ capLetters ws rail r, Linked ws listOne tsrc r x z := by
  obtain ⟨z, hxz, h0, h1⟩ := exists_cap_of_inner ws listOne tsrc hnd hx.1 hin
  have hz : z ∈ positions ws r := (mem_positions_iff_of_linked hxz).mp hx.1
  obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.mp hz
  obtain ⟨hzw1, hlt⟩ := (mem_posWord ws).mp hzw
  have haddr : z.1 ∈ r.addresses := by rw [hzw1]; exact hw
  refine ⟨z, (mem_capLetters ws rail).mpr ⟨mem_capAddrs_of_endPlace r haddr h0 h1, ?_, ?_⟩, hxz⟩
  · rw [hzw1]; exact hlt
  · exact (rail_eq_of_linked hL hT hC hrail hxz).symm.trans hx.2

/-- **The cuts of the circles by the orbits**: a cut is a read cap letter whose orbit passes no missing partner and
meets no earlier read cap letter, in either kind. -/
theorem mem_circleCutsOf_iff_orbit (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {x : ℕ × ℕ} :
    x ∈ circleCutsOf ws listOne tsrc rail r ↔ x ∈ capLetters ws rail r ∧
      ¬ OrbitMarked (endPartner ws listOne tsrc r) ((x, false), false) ∧
      ∀ y ∈ capLetters ws rail r, (capLetters ws rail r).idxOf y < (capLetters ws rail r).idxOf x →
        ¬ StepOrbit (endPartner ws listOne tsrc r) ((x, false), false) ((y, false), false) ∧
        ¬ StepOrbit (endPartner ws listOne tsrc r) ((x, false), false) ((y, false), true) := by
  rw [mem_circleCutsOf]
  constructor
  · rintro ⟨hx, hin, hfirst⟩
    have hoff := offRailEnd_of_mem_capLetters hx false
    refine ⟨hx, (innerLetter_iff_not_marked hnd hOnce hL hT hC hrail hoff false).mp hin, fun y hy hlt => ?_⟩
    have hle : ∀ b, ¬ StepOrbit (endPartner ws listOne tsrc r) ((x, false), false) ((y, false), b) := by
      intro b h
      have := hfirst y hy (linked_of_stepOrbit h)
      omega
    exact ⟨hle false, hle true⟩
  · rintro ⟨hx, hmark, hfirst⟩
    have hoff := offRailEnd_of_mem_capLetters hx false
    refine ⟨hx, (innerLetter_iff_not_marked hnd hOnce hL hT hC hrail hoff false).mpr hmark, fun y hy hxy => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨h1, h2⟩ := hfirst y hy hlt
    rcases stepOrbit_of_linked hnd hOnce hL hT hC hrail hoff hxy false false false with h | h
    · exact h1 h
    · exact h2 h

/-- **The orbits of a cut pass no missing partner.** -/
theorem not_orbitMarked_of_mem_circleCutsOf (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {x : ℕ × ℕ} (hx : x ∈ circleCutsOf ws listOne tsrc rail r)
    (a u : Bool) : ¬ OrbitMarked (endPartner ws listOne tsrc r) ((x, a), u) := by
  obtain ⟨hcap, hin, -⟩ := (mem_circleCutsOf ws listOne tsrc rail).mp hx
  exact (innerLetter_iff_not_marked hnd hOnce hL hT hC hrail (offRailEnd_of_mem_capLetters hcap a) u).mp hin

/-- **Every unmarked orbit of an end off the rails is the orbit of exactly one cut, in one kind**
(Lemma 14.34): the unmarked orbits are twice as many as the cuts. -/
theorem existsUnique_cut_of_unmarked (hnd : r.addresses.Nodup) (hOnce : r.TablesOnce ws listOne tsrc)
    (hL : r.LabelTyped lab ws listOne tsrc) (hT : r.Typed ws) (hC : TablesContinue ws listOne tsrc r)
    (hrail : ∀ a, rail (dualLetter a) = rail a) {t : ((ℕ × ℕ) × Bool) × Bool} (ht : OffRailEnd ws rail r t.1)
    (hm : ¬ OrbitMarked (endPartner ws listOne tsrc r) t) :
    ∃! c : (ℕ × ℕ) × Bool, c.1 ∈ circleCutsOf ws listOne tsrc rail r ∧
      StepOrbit (endPartner ws listOne tsrc r) ((c.1, false), c.2) t := by
  obtain ⟨⟨z, b⟩, w⟩ := t
  have hP := partners_involutive hnd hOnce
  have ret : ∀ s : ((ℕ × ℕ) × Bool) × Bool, OffRailEnd ws rail r s.1 →
      ∃ n, 0 < n ∧ (endStep (endPartner ws listOne tsrc r))^[n] s = s := fun s hs =>
    endStep_returns hP (offRailEnd_finite ws rail r) (offRailEnd_partner hL hT hC hrail) hs
  have hin : InnerLetter ws listOne tsrc r z := (innerLetter_iff_not_marked hnd hOnce hL hT hC hrail ht w).mpr hm
  obtain ⟨y, hy, hzy⟩ := exists_capLetter_of_inner hnd hL hT hC hrail ⟨ht.1, ht.2⟩ hin
  obtain ⟨x, hx, hyx⟩ := exists_circleCut ws listOne tsrc rail hy (InnerLetter.of_linked ws listOne tsrc hin hzy)
  have hzx : Linked ws listOne tsrc r z x := Relation.EqvGen.trans _ _ _ hzy hyx
  have hxz : Linked ws listOne tsrc r x z := Relation.EqvGen.symm _ _ hzx
  have hxoff := offRailEnd_of_mem_capLetters ((mem_circleCutsOf ws listOne tsrc rail).mp hx).1 false
  have hxin : InnerLetter ws listOne tsrc r x := InnerLetter.of_linked ws listOne tsrc hin hzx
  have hex : ∃ v, StepOrbit (endPartner ws listOne tsrc r) ((x, false), v) ((z, b), w) := by
    rcases stepOrbit_of_linked hnd hOnce hL hT hC hrail hxoff hxz w b w with h | h
    · exact ⟨w, h⟩
    · have h' := h.swap hP
      simp only [kindSwap, Bool.not_not] at h'
      exact ⟨!w, h'.symm (ret _ ht)⟩
  obtain ⟨v, hv⟩ := hex
  refine ⟨(x, v), ⟨hx, hv⟩, ?_⟩
  rintro ⟨x', v'⟩ ⟨hx', hv'⟩
  have hx'z : Linked ws listOne tsrc r x' z := linked_of_stepOrbit hv'
  have hxx' : x = x' := eq_of_circleCuts_linked ws listOne tsrc rail hx hx'
    (Relation.EqvGen.trans _ _ _ hxz (Relation.EqvGen.symm _ _ hx'z))
  subst hxx'
  by_contra hne
  have hvv : v' = !v := by
    have : v' ≠ v := fun h => hne (by rw [h])
    cases v <;> cases v' <;> simp_all
  have hback : StepOrbit (endPartner ws listOne tsrc r) ((z, b), w) ((x, false), v') :=
    hv'.symm (ret _ hxoff)
  rw [hvv] at hback
  exact not_stepOrbit_swap_of_inner hnd hL hT hC hxin false v (hv.trans hback)

end Cuts

end Expr

end SymPlGH.Record.Direct
