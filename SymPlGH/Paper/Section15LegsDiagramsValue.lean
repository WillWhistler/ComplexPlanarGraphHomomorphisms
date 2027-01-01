module

public import SymPlGH.Paper.Section15LegsDiagramsToGadget

/-!
# The value of a diagram and of its gadget

The value of a diagram is the sum over the colours of the main vertices of its gadget
(`LegShape.value_eq_mainValue`): every wire and every free leg receives the colour of its middle,
and the left colour of every edge is the colour of the middle of the one left link that ends at it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.LegShape

open SymPlGH PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.LegRelay
open scoped BigOperators

theorem sum_bracket_pair {C K : Type*} [Fintype C] [DecidableEq C] [CommSemiring K] (a b : C) :
    (∑ m : C, (if m = a then (1 : K) else 0) * (if m = b then 1 else 0)) = if a = b then 1 else 0 := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ b]
  simp [eq_comm]

theorem sum_two_mid {K α β : Type*} [CommSemiring K] [Fintype α] [Fintype β] (c : K) (F : α → K) (G : β → K) :
    (∑ a, ∑ b, c * (F a * G b)) = (∑ a, F a) * (c * ∑ b, G b) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The colours of the middles.** Summing over the colours of the middles of the links and of
the ends of the free legs contracts every wire and puts on every free leg the colour of its
tensor. -/
theorem sum_mids {W Tm C K : Type*} [Fintype W] [Fintype Tm] [Fintype C] [DecidableEq W] [DecidableEq Tm]
    [DecidableEq C] [CommSemiring K] (a b : W → C) (f : Tm → C) (g : Tm → C → K) :
    (∑ tL : Tm → C, ∑ mid : W ⊕ Tm → C, (∏ t, g t (tL t)) *
      ∏ d : (W ⊕ Tm) × Bool, if mid d.1 = Sum.elim (fun w => if d.2 then b w else a w)
        (fun t => if d.2 then tL t else f t) d.1 then (1 : K) else 0) =
      (∏ w, if a w = b w then 1 else 0) * ∏ t, g t (f t) := by
  have wires : (∑ mw : W → C, ∏ w, ((if mw w = b w then (1 : K) else 0) * (if mw w = a w then 1 else 0))) =
      ∏ w, if a w = b w then 1 else 0 :=
    (Fintype.prod_sum (fun w (m : C) => (if m = b w then (1 : K) else 0) * (if m = a w then 1 else 0))).symm.trans
      (Finset.prod_congr rfl fun w _ => by rw [sum_bracket_pair]; simp [eq_comm])
  have stubs (tL : Tm → C) : (∑ ms : Tm → C, ∏ t, ((if ms t = tL t then (1 : K) else 0) *
      (if ms t = f t then 1 else 0))) = ∏ t, if tL t = f t then 1 else 0 :=
    (Fintype.prod_sum (fun t (m : C) => (if m = tL t then (1 : K) else 0) * (if m = f t then 1 else 0))).symm.trans
      (Finset.prod_congr rfl fun t _ => sum_bracket_pair _ _)
  have frees : (∑ tL : Tm → C, ∏ t, (g t (tL t) * if tL t = f t then 1 else 0)) = ∏ t, g t (f t) :=
    (Fintype.prod_sum (fun t (c : C) => g t c * if c = f t then 1 else 0)).symm.trans
      (Finset.prod_congr rfl fun t _ => by simp)
  have term (tL : Tm → C) : (∑ mid : W ⊕ Tm → C, (∏ t, g t (tL t)) *
      ∏ d : (W ⊕ Tm) × Bool, if mid d.1 = Sum.elim (fun w => if d.2 then b w else a w)
        (fun t => if d.2 then tL t else f t) d.1 then (1 : K) else 0) =
      (∏ w, if a w = b w then 1 else 0) * ∏ t, (g t (tL t) * if tL t = f t then 1 else 0) := by
    rw [sum_sumElim]
    simp only [Fintype.prod_prod_type, Fintype.prod_sum_type, Fintype.prod_bool, Sum.elim_inl, Sum.elim_inr,
      ite_true, Bool.false_eq_true, ite_false]
    rw [Finset.prod_mul_distrib, ← stubs tL, ← wires]
    exact sum_two_mid (∏ t, g t (tL t))
      (fun mw : W → C => ∏ w, ((if mw w = b w then (1 : K) else 0) * (if mw w = a w then 1 else 0)))
      (fun ms : Tm → C => ∏ t, ((if ms t = tL t then (1 : K) else 0) * (if ms t = f t then 1 else 0)))
  refine (Finset.sum_congr rfl fun tL _ => term tL).trans ?_
  rw [← Finset.mul_sum, frees]

variable {l r : ℕ} {P : Presentation l r} {T n : ℕ} {word : Fin n → Bool} (S : LegShape P T word)
  (tags : Fin n → Fin T)

/-- The colour at the tensor or the end of a free leg at an end of a left link, for colours of
the main left vertices and left colours of the edges. -/
def targetColour (mL : S.LMain → Fin l) (x : Fin S.edges → Fin l) : S.LeftNode ⊕ TermL word → Fin l
  | .inl (.copy i) => mL (.inr (.inl (.inl i)))
  | .inl (.weight j) => mL (.inr (.inl (.inr j)))
  | .inl (.edge k) => x k
  | .inr t => mL (.inl t)

/-- The bracket at the tensor or the end of a free leg at an end of a left link, unless it is an
edge. -/
def leftBracketAt (mL : S.LMain → Fin l) (m : Fin l) : S.LeftNode ⊕ TermL word → P.field.K
  | .inl (.copy i) => if m = mL (.inr (.inl (.inl i))) then 1 else 0
  | .inl (.weight j) => if m = mL (.inr (.inl (.inr j))) then 1 else 0
  | .inl (.edge _) => 1
  | .inr t => if m = mL (.inl t) then 1 else 0

/-- The bracket of an end of a left link that is not at an edge. -/
def leftBracket (mL : S.LMain → Fin l) (d : S.LL × Bool) : P.field.K :=
  S.leftBracketAt mL (mL (S.leftMid d.1)) (S.leftTarget d)

/-- Exactly one end of a left link is at each edge. -/
theorem exists_unique_leftEnd (legal : ∀ v, S.Legal tags v) (k : Fin S.edges) :
    ∃ dk : S.LL × Bool, ∀ d, S.leftNodeOf (S.leftTarget d) = some (.edge k) ↔ d = dk := by
  have key := S.legs_map_sum tags (fun p : Bool × ZMod T => if p.1 then (0 : ℕ) else 1) (.edge k)
  have legs : S.legs tags (.edge k) = {(false, 1), (true, 1)} := legal (.edge k)
  rw [legs] at key
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Bool.false_eq_true, ite_false, ite_true, add_zero, ite_self, Finset.sum_const_zero,
    Finset.sum_boole] at key
  obtain ⟨dk, hdk⟩ := Finset.card_eq_one.mp (Nat.cast_injective (R := ℕ) key.symm)
  refine ⟨dk, fun d => ?_⟩
  have := Finset.ext_iff.mp hdk d
  simpa using this

theorem sum_edge_colours (legal : ∀ v, S.Legal tags v) (mL : S.LMain → Fin l) (mR : S.RMain → Fin r) :
    (∑ x : Fin S.edges → Fin l, (∏ k, P.block (x k) (mR (.inr (.inl (.inr (.inr k)))))) *
      ∏ d : S.LL × Bool, if mL (S.leftMid d.1) = S.targetColour mL x (S.leftTarget d) then 1 else 0) =
      ∏ d, S.leftEndFactor d mL mR := by
  choose dk hdk using fun k => S.exists_unique_leftEnd tags legal k
  have brk (x : Fin S.edges → Fin l) (d : S.LL × Bool) :
      (if mL (S.leftMid d.1) = S.targetColour mL x (S.leftTarget d) then (1 : P.field.K) else 0) =
        S.leftBracket mL d * ∏ k, (if S.leftNodeOf (S.leftTarget d) = some (.edge k) then
          (if mL (S.leftMid d.1) = x k then 1 else 0) else 1) := by
    unfold leftBracket
    rcases S.leftTarget d with (i | k0 | j) | t <;>
      simp [leftBracketAt, targetColour, leftNodeOf, LeftLegNode.toNode, Finset.prod_ite_eq] <;> rfl
  have fac (d : S.LL × Bool) : S.leftEndFactor d mL mR =
      S.leftBracket mL d * ∏ k, (if S.leftNodeOf (S.leftTarget d) = some (.edge k) then
        P.block (mL (S.leftMid d.1)) (mR (.inr (.inl (.inr (.inr k))))) else 1) := by
    unfold leftBracket leftEndFactor
    rcases S.leftTarget d with (i | k0 | j) | t <;>
      simp [leftBracketAt, leftVertex, leftNodeOf, LeftLegNode.toNode, Finset.prod_ite_eq] <;> rfl
  have regroup (g : S.LL × Bool → Fin S.edges → P.field.K) :
      (∏ d, ∏ k, if S.leftNodeOf (S.leftTarget d) = some (.edge k) then g d k else 1) = ∏ k, g (dk k) k := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [hdk k]
    rw [Finset.prod_ite_eq' Finset.univ (dk k)]
    simp
  have inner (x : Fin S.edges → Fin l) :
      (∏ k, P.block (x k) (mR (.inr (.inl (.inr (.inr k)))))) *
        (∏ d : S.LL × Bool, if mL (S.leftMid d.1) = S.targetColour mL x (S.leftTarget d) then 1 else 0) =
      (∏ d, S.leftBracket mL d) * ∏ k, (P.block (x k) (mR (.inr (.inl (.inr (.inr k))))) *
        if mL (S.leftMid (dk k).1) = x k then 1 else 0) := by
    rw [Finset.prod_congr rfl fun d _ => brk x d, Finset.prod_mul_distrib,
      regroup (fun d k => if mL (S.leftMid d.1) = x k then 1 else 0), Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun x _ => inner x, ← Finset.mul_sum,
    ← Fintype.prod_sum (fun k (c : Fin l) => P.block c (mR (.inr (.inl (.inr (.inr k))))) *
      if mL (S.leftMid (dk k).1) = c then 1 else 0),
    Finset.prod_congr rfl fun d _ => fac d, Finset.prod_mul_distrib,
    regroup (fun d k => P.block (mL (S.leftMid d.1)) (mR (.inr (.inl (.inr (.inr k))))))]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  simp

/-! ### The value of the diagram as a sum over the colours of the main vertices -/

/-- The state of the tensors for colours of the copying tensors and the weights of the two sides,
the right colours of the edges, and left colours of the edges. -/
def stateOf (nL : Fin S.leftCopies ⊕ Fin S.leftWeightCount → Fin l)
    (nR : Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges → Fin r) (x : Fin S.edges → Fin l) : S.State :=
  (fun i => nL (.inl i), fun i => nR (.inl i), fun k => (x k, nR (.inr (.inr k))), fun j => nL (.inr j),
    fun j => nR (.inr (.inl j)))

/-- The states of the tensors, by these colours. -/
def stateEquiv : ((Fin S.leftCopies ⊕ Fin S.leftWeightCount → Fin l) ×
    (Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges → Fin r) × (Fin S.edges → Fin l)) ≃ S.State where
  toFun p := S.stateOf p.1 p.2.1 p.2.2
  invFun σ := (Sum.elim σ.1 σ.2.2.2.1, Sum.elim σ.2.1 (Sum.elim σ.2.2.2.2 fun k => (σ.2.2.1 k).2),
    fun k => (σ.2.2.1 k).1)
  left_inv := by
    rintro ⟨nL, nR, x⟩
    refine Prod.ext (funext ?_) (Prod.ext (funext ?_) rfl)
    · rintro (i | j) <;> rfl
    · rintro (i | j | k) <;> rfl
  right_inv σ := rfl

/-- The summand of the value of a diagram at a state. -/
def valueTerm (colour : Fin n → Fin l ⊕ Fin r) (σ : S.State) : P.field.K :=
  S.amplitude σ *
    (∏ e, if S.readLeft σ (S.leftWires e).src = S.readLeft σ (S.leftWires e).dst then 1 else 0) *
    (∏ e, if S.readRight σ (S.rightWires e).src = S.readRight σ (S.rightWires e).dst then 1 else 0) *
    (∏ i : {i : Fin n // word i = false}, if colour i.1 = .inl (S.readLeft σ (S.leftFree i)) then 1 else 0) *
    ∏ i : {i : Fin n // word i = true}, if colour i.1 = .inr (S.readRight σ (S.rightFree i)) then 1 else 0

theorem value_eq_sum (colour : Fin n → Fin l ⊕ Fin r) :
    S.value colour = ∑ nL, ∑ nR, ∑ x, S.valueTerm colour (S.stateOf nL nR x) := by
  change (∑ σ : S.State, S.valueTerm colour σ) = _
  rw [← Equiv.sum_comp S.stateEquiv (S.valueTerm colour), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun nL _ => Fintype.sum_prod_type _

/-- The brackets of the ends of the left links, by the colours of the middles and of the ends of
the free legs. -/
def leftMidBrackets (σ : S.State) (tL : TermL word → Fin l) (midL : S.LL → Fin l) : P.field.K :=
  ∏ d : S.LL × Bool, if midL d.1 = Sum.elim
      (fun w => if d.2 then S.readLeft σ (S.leftWires w).dst else S.readLeft σ (S.leftWires w).src)
      (fun t => if d.2 then tL t else S.readLeft σ (S.leftFree t)) d.1 then 1 else 0

/-- The brackets of the ends of the right links. -/
def rightMidBrackets (σ : S.State) (tR : TermR word → Fin r) (midR : S.RL → Fin r) : P.field.K :=
  ∏ d : S.RL × Bool, if midR d.1 = Sum.elim
      (fun w => if d.2 then S.readRight σ (S.rightWires w).dst else S.readRight σ (S.rightWires w).src)
      (fun t => if d.2 then tR t else S.readRight σ (S.rightFree t)) d.1 then 1 else 0

theorem sum_leftMidBrackets (colour : Fin n → Fin l ⊕ Fin r) (σ : S.State) :
    (∑ tL : TermL word → Fin l, ∑ midL : S.LL → Fin l,
      (∏ t : TermL word, if colour t.1 = .inl (tL t) then (1 : P.field.K) else 0) * S.leftMidBrackets σ tL midL) =
      (∏ e, if S.readLeft σ (S.leftWires e).src = S.readLeft σ (S.leftWires e).dst then 1 else 0) *
        ∏ i : {i : Fin n // word i = false}, if colour i.1 = .inl (S.readLeft σ (S.leftFree i)) then 1 else 0 :=
  sum_mids (fun w => S.readLeft σ (S.leftWires w).src) (fun w => S.readLeft σ (S.leftWires w).dst)
    (fun t => S.readLeft σ (S.leftFree t))
    (fun (t : TermL word) c => if colour t.1 = .inl c then (1 : P.field.K) else 0)

theorem sum_rightMidBrackets (colour : Fin n → Fin l ⊕ Fin r) (σ : S.State) :
    (∑ tR : TermR word → Fin r, ∑ midR : S.RL → Fin r,
      (∏ t : TermR word, if colour t.1 = .inr (tR t) then (1 : P.field.K) else 0) * S.rightMidBrackets σ tR midR) =
      (∏ e, if S.readRight σ (S.rightWires e).src = S.readRight σ (S.rightWires e).dst then 1 else 0) *
        ∏ i : {i : Fin n // word i = true}, if colour i.1 = .inr (S.readRight σ (S.rightFree i)) then 1 else 0 :=
  sum_mids (fun w => S.readRight σ (S.rightWires w).src) (fun w => S.readRight σ (S.rightWires w).dst)
    (fun t => S.readRight σ (S.rightFree t))
    (fun (t : TermR word) c => if colour t.1 = .inr c then (1 : P.field.K) else 0)

theorem sum_main {A B C D K : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] [AddCommMonoid K] (F : (A ⊕ (B ⊕ C) → D) → K) :
    (∑ m, F m) = ∑ b : B → D, ∑ a : A → D, ∑ c : C → D, F (Sum.elim a (Sum.elim b c)) := by
  rw [sum_sumElim, Finset.sum_congr rfl fun a _ => sum_sumElim (fun bc => F (Sum.elim a bc))]
  exact Finset.sum_comm

theorem sum_swap3 {α β γ K : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid K] (F : α → β → γ → K) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ c, ∑ a, ∑ b, F a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
  exact Finset.sum_comm

theorem sum_sep5 {K ι α β γ δ : Type*} [CommSemiring K] [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (c : ι → K) (U : ι → α → β → K) (V : ι → γ → δ → K) :
    (∑ a, ∑ b, ∑ g, ∑ d, ∑ x, c x * U x a b * V x g d) =
      ∑ x, c x * (∑ a, ∑ b, U x a b) * ∑ g, ∑ d, V x g d := by
  have inner (x : ι) : c x * (∑ a, ∑ b, U x a b) * (∑ g, ∑ d, V x g d) =
      ∑ a, ∑ b, ∑ g, ∑ d, c x * U x a b * V x g d := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum_swap3 (fun g d a => ∑ b, c x * U x a b * V x g d)]
    exact Finset.sum_congr rfl fun a _ => sum_swap3 (fun g d b => c x * U x a b * V x g d)
  rw [Finset.sum_congr rfl fun x _ => inner x]
  have s1 : (∑ x, ∑ a, ∑ b, ∑ g, ∑ d, c x * U x a b * V x g d) =
      ∑ a, ∑ x, ∑ b, ∑ g, ∑ d, c x * U x a b * V x g d := Finset.sum_comm
  have s2 (a : α) : (∑ x, ∑ b, ∑ g, ∑ d, c x * U x a b * V x g d) =
      ∑ b, ∑ x, ∑ g, ∑ d, c x * U x a b * V x g d := Finset.sum_comm
  have s3 (a : α) (b : β) : (∑ x, ∑ g, ∑ d, c x * U x a b * V x g d) =
      ∑ g, ∑ x, ∑ d, c x * U x a b * V x g d := Finset.sum_comm
  have s4 (a : α) (b : β) (g : γ) : (∑ x, ∑ d, c x * U x a b * V x g d) =
      ∑ d, ∑ x, c x * U x a b * V x g d := Finset.sum_comm
  rw [s1]
  simp only [s2, s3, s4]

theorem sum_main2 {A B C D A' B' C' D' K : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D']
    [DecidableEq A'] [DecidableEq B'] [DecidableEq C'] [AddCommMonoid K]
    (G : (A ⊕ (B ⊕ C) → D) → (A' ⊕ (B' ⊕ C') → D') → K) :
    (∑ mL, ∑ mR, G mL mR) = ∑ nL : B → D, ∑ nR : B' → D', ∑ tL : A → D, ∑ midL : C → D, ∑ tR : A' → D',
      ∑ midR : C' → D', G (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR)) := by
  rw [sum_main (fun mL => ∑ mR, G mL mR)]
  refine Finset.sum_congr rfl fun nL _ => ?_
  have h (tL : A → D) (midL : C → D) : (∑ mR, G (Sum.elim tL (Sum.elim nL midL)) mR) =
      ∑ nR : B' → D', ∑ tR : A' → D', ∑ midR : C' → D',
        G (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR)) :=
    sum_main (fun mR => G (Sum.elim tL (Sum.elim nL midL)) mR)
  simp only [h]
  exact sum_swap3 (fun (tL : A → D) (midL : C → D) (nR : B' → D') => ∑ tR : A' → D', ∑ midR : C' → D',
    G (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR)))

theorem targetColour_node (tL : TermL word → Fin l) (nL : Fin S.leftCopies ⊕ Fin S.leftWeightCount → Fin l)
    (midL : S.LL → Fin l) (nR : Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges → Fin r)
    (x : Fin S.edges → Fin l) (u : S.LeftNode) :
    S.targetColour (Sum.elim tL (Sum.elim nL midL)) x (.inl u) = S.readLeft (S.stateOf nL nR x) u := by
  cases u <;> rfl

theorem rightVertex_node (tR : TermR word → Fin r)
    (nR : Fin S.rightCopies ⊕ Fin S.rightWeightCount ⊕ Fin S.edges → Fin r) (midR : S.RL → Fin r)
    (nL : Fin S.leftCopies ⊕ Fin S.leftWeightCount → Fin l) (x : Fin S.edges → Fin l) (u : S.RightNode) :
    (Sum.elim tR (Sum.elim nR midR) : S.RMain → Fin r) (S.rightVertex (.inl u)) =
      S.readRight (S.stateOf nL nR x) u := by
  cases u <;> rfl

/-- **The value of a diagram is the sum over the colours of the main vertices of its gadget.** -/
theorem value_eq_mainValue (legal : ∀ v, S.Legal tags v) (colour : Fin n → Fin l ⊕ Fin r) :
    S.value colour = S.mainValue colour := by
  rw [S.value_eq_sum]
  unfold mainValue
  refine Eq.trans ?_ (sum_main2 _).symm
  refine Finset.sum_congr rfl fun nL _ => ?_
  refine Finset.sum_congr rfl fun nR _ => ?_
  symm
  have body (tL : TermL word → Fin l) (midL : S.LL → Fin l) (tR : TermR word → Fin r) (midR : S.RL → Fin r) :
      (∏ m, gradedProductTable P.leftFields ((S.gadgetLeftMarks (.inl m)).map Prod.fst)
          ((Sum.elim tL (Sum.elim nL midL) : S.LMain → Fin l) m)) *
        (∏ m, gradedProductTable P.rightFields ((S.gadgetRightMarks (.inl m)).map Prod.fst)
          ((Sum.elim tR (Sum.elim nR midR) : S.RMain → Fin r) m)) *
        (∏ i, if colour i = S.portColour (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR)) i
          then 1 else 0) *
        (∏ d, S.leftEndFactor d (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR))) *
        (∏ d, S.rightEndFactor d (Sum.elim tR (Sum.elim nR midR))) =
      ∑ x : Fin S.edges → Fin l,
        ((∏ j, P.leftFields.get (S.leftWeights j).1 (nL (.inr j))) *
          (∏ j, P.rightFields.get (S.rightWeights j).1 (nR (.inr (.inl j)))) *
          ∏ k, P.block (x k) (nR (.inr (.inr k)))) *
        ((∏ t : TermL word, if colour t.1 = .inl (tL t) then (1 : P.field.K) else 0) *
          S.leftMidBrackets (S.stateOf nL nR x) tL midL) *
        ((∏ t : TermR word, if colour t.1 = .inr (tR t) then (1 : P.field.K) else 0) *
          S.rightMidBrackets (S.stateOf nL nR x) tR midR) := by
    have f1 : (∏ m, gradedProductTable P.leftFields ((S.gadgetLeftMarks (.inl m)).map Prod.fst)
        ((Sum.elim tL (Sum.elim nL midL) : S.LMain → Fin l) m)) =
        ∏ j, P.leftFields.get (S.leftWeights j).1 (nL (.inr j)) := by
      simp only [Fintype.prod_sum_type]
      simp [gadgetLeftMarks, gradedProductTable_apply]
    have f2 : (∏ m, gradedProductTable P.rightFields ((S.gadgetRightMarks (.inl m)).map Prod.fst)
        ((Sum.elim tR (Sum.elim nR midR) : S.RMain → Fin r) m)) =
        ∏ j, P.rightFields.get (S.rightWeights j).1 (nR (.inr (.inl j))) := by
      simp only [Fintype.prod_sum_type]
      simp [gadgetRightMarks, gradedProductTable_apply]
    have f3 : (∏ i, if colour i = S.portColour (Sum.elim tL (Sum.elim nL midL))
        (Sum.elim tR (Sum.elim nR midR)) i then (1 : P.field.K) else 0) =
        (∏ t : TermL word, if colour t.1 = .inl (tL t) then 1 else 0) *
          ∏ t : TermR word, if colour t.1 = .inr (tR t) then 1 else 0 := by
      rw [prod_word_split word]
      congr 1
      · exact Finset.prod_congr rfl fun t _ => by simp [portColour, t.2]
      · exact Finset.prod_congr rfl fun t _ => by simp [portColour, t.2]
    have f4 : (∏ d, S.leftEndFactor d (Sum.elim tL (Sum.elim nL midL)) (Sum.elim tR (Sum.elim nR midR))) =
        ∑ x : Fin S.edges → Fin l, (∏ k, P.block (x k) (nR (.inr (.inr k)))) *
          S.leftMidBrackets (S.stateOf nL nR x) tL midL := by
      rw [← S.sum_edge_colours tags legal]
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      unfold leftMidBrackets
      refine Finset.prod_congr rfl fun d _ => ?_
      rcases d with ⟨w | t, _ | _⟩
      · exact if_congr (Eq.to_iff (congrArg (Eq (midL (Sum.inl w)))
          (S.targetColour_node tL nL midL nR x (S.leftWires w).src))) rfl rfl
      · exact if_congr (Eq.to_iff (congrArg (Eq (midL (Sum.inl w)))
          (S.targetColour_node tL nL midL nR x (S.leftWires w).dst))) rfl rfl
      · exact if_congr (Eq.to_iff (congrArg (Eq (midL (Sum.inr t)))
          (S.targetColour_node tL nL midL nR x (S.leftFree t)))) rfl rfl
      · rfl
    have f5 (x : Fin S.edges → Fin l) : (∏ d, S.rightEndFactor d (Sum.elim tR (Sum.elim nR midR))) =
        S.rightMidBrackets (S.stateOf nL nR x) tR midR := by
      unfold rightMidBrackets rightEndFactor
      refine Finset.prod_congr rfl fun d _ => ?_
      rcases d with ⟨w | t, _ | _⟩
      · exact if_congr (Eq.to_iff (congrArg (Eq (midR (Sum.inl w)))
          (S.rightVertex_node tR nR midR nL x (S.rightWires w).src))) rfl rfl
      · exact if_congr (Eq.to_iff (congrArg (Eq (midR (Sum.inl w)))
          (S.rightVertex_node tR nR midR nL x (S.rightWires w).dst))) rfl rfl
      · exact if_congr (Eq.to_iff (congrArg (Eq (midR (Sum.inr t)))
          (S.rightVertex_node tR nR midR nL x (S.rightFree t)))) rfl rfl
      · rfl
    rw [f1, f2, f3, f4, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [f5 x]
    ring
  rw [Finset.sum_congr rfl fun tL _ => Finset.sum_congr rfl fun midL _ => Finset.sum_congr rfl fun tR _ =>
    Finset.sum_congr rfl fun midR _ => body tL midL tR midR]
  rw [sum_sep5 (fun x : Fin S.edges → Fin l => (∏ j, P.leftFields.get (S.leftWeights j).1 (nL (.inr j))) *
      (∏ j, P.rightFields.get (S.rightWeights j).1 (nR (.inr (.inl j)))) *
      ∏ k, P.block (x k) (nR (.inr (.inr k))))
    (fun x tL midL => (∏ t : TermL word, if colour t.1 = .inl (tL t) then (1 : P.field.K) else 0) *
      S.leftMidBrackets (S.stateOf nL nR x) tL midL)
    (fun x tR midR => (∏ t : TermR word, if colour t.1 = .inr (tR t) then (1 : P.field.K) else 0) *
      S.rightMidBrackets (S.stateOf nL nR x) tR midR)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [S.sum_leftMidBrackets colour, S.sum_rightMidBrackets colour]
  unfold valueTerm amplitude
  simp only [stateOf]
  ring

end SymPlGH.TwoSorted.LegShape

namespace SymPlGH.TwoSorted.LegDiagram

open SymPlGH SymPlGH.TwoSorted.LegRelay SymPlGH.TwoSorted.LegShape
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {T n : ℕ} {word : Fin n → Bool}
  {tags : Fin n → Fin T}

/-- **A diagram is a gadget.** Every diagram on given legs has an ordered gadget whose terminals
have the sides and the degrees of the legs, and whose value is a nonzero multiple of the value of
the diagram. -/
theorem exists_cyclicGadget (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (I : BundleIdentity P T) (D : LegDiagram R T word tags) :
    ∃ (G : CyclicBoundaryGadget R T word) (c : P.field.K), c ≠ 0 ∧ G.terminalTag positive = tags ∧
      (G.toLocal leftDivides rightDivides).tensor = c • D.value := by
  have hL : (((D.toLegShape.gadgetEdges tags positive).toList : List _) : Multiset _) =
      D.toLegShape.gadgetEdges tags positive := Multiset.coe_toList _
  have drawn := D.toLegShape.nonempty_gadget_drawn tags positive D.plane _ hL
  refine ⟨D.toGadget positive (Fintype.equivFin _) (Fintype.equivFin _) _ hL drawn,
    (I.leftScale ^ T) ^ Fintype.card (D.toLegShape.LL × Bool) *
      (I.rightScale ^ T) ^ Fintype.card (D.toLegShape.RL × Bool),
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ I.leftScale_ne)) (pow_ne_zero _ (pow_ne_zero _ I.rightScale_ne)),
    D.toGadget_terminalTag positive _ _ _ hL drawn, ?_⟩
  funext colour
  rw [D.toGadget_tensor positive _ _ _ hL drawn I leftDivides rightDivides colour,
    ← D.toLegShape.value_eq_mainValue tags D.legal colour]
  rfl

/-- The lines of the values of the diagrams on given legs are lines of values of ordered gadgets
with these legs. -/
theorem raysAt_subset_cyclic (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (I : BundleIdentity P T) (word : Fin n → Bool) (tags : Fin n → Fin T) :
    LegDiagram.raysAt R T word tags ⊆
      CyclicBoundaryGadget.raysAt (R := R) (word := word) positive leftDivides rightDivides tags := by
  rintro _ ⟨D, live, rfl⟩
  obtain ⟨G, c, hc, tag, val⟩ := D.exists_cyclicGadget positive leftDivides rightDivides I
  refine ⟨G, tag, ?_, ?_⟩
  · rw [val]
    exact smul_ne_zero hc live
  · rw [val, projectiveRay_smul_nonzero _ c hc]

/-- **Diagrams and gadgets have the same lines.** For every list of sides and of degrees modulo the
period, the lines of the nonzero values of the diagrams on these legs are the lines of the nonzero
values of the ordered gadgets with these legs. -/
theorem raysAt_eq_cyclic (positive : 0 < T) (leftDivides : R.leftOrder ∣ T) (rightDivides : R.rightOrder ∣ T)
    (I : BundleIdentity P T) (word : Fin n → Bool) (tags : Fin n → Fin T) :
    LegDiagram.raysAt R T word tags =
      CyclicBoundaryGadget.raysAt (R := R) (word := word) positive leftDivides rightDivides tags :=
  Set.Subset.antisymm (raysAt_subset_cyclic positive leftDivides rightDivides I word tags)
    (CyclicBoundaryGadget.raysAt_subset_legDiagram positive leftDivides rightDivides tags)

end SymPlGH.TwoSorted.LegDiagram
