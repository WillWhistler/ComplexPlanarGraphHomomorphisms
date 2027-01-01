module

public import SymPlGH.Hardness.Sorted.CyclesFrameEval
public import SymPlGH.Hardness.Sorted.CyclesLadder

/-!
# (Lemma 27.13): ladder networks

Lemma 27.13: all other legs can be extended by identities at
each step, so an arbitrary finite sequence is plane in successive
collars of the disc. A network with one constraint of arity `n`
(`LNet`): its legs run to variables, its inner links join variables. One
collar (`LNet.extend`) subdivides every leg by a new variable and adds
links (rungs) between the new variables. Its one-bit frame function is
obtained from the old one by the leg parameters of the new legs and the
rungs (`frameFn_extend`): a new leg with parameter `s` at one group acts
as `D(s)`, a rung with parameter `t` at one group and `0` at the others
as `I + t X_i X_j`. Starting from all legs at one variable with leg
parameters zero (the vacuum), the ladder of a sequence of operations has
the one-bit signatures `ladderSig` (`frameFn_ladder`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open MvPolynomial
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical symmDiff

variable {n : ℕ} {G : Type}

/-- A network with one constraint of arity `n`: the legs run to
variables, the inner links join variables. -/
structure LNet (n : ℕ) where
  Inner : Type
  V : Type
  [fInner : Fintype Inner]
  [fV : Fintype V]
  legTgt : Fin n → V
  src : Inner → V
  tgt : Inner → V

attribute [instance] LNet.fInner LNet.fV

namespace LNet

variable (L : LNet n)

/-- The network of an `LNet`. -/
def net : Net (Fin n ⊕ L.Inner) Unit L.V where
  ar _ := n
  leg _ := Sum.inl
  leg_inj _ := Sum.inl_injective
  src := Sum.elim (fun _ => .inl ()) (fun b => .inr (L.src b))
  tgt := Sum.elim L.legTgt L.tgt
  src_leg _ _ := rfl
  leg_of_src a c h := by
    cases a with
    | inl k => exact ⟨k, rfl⟩
    | inr b => exact absurd h (by simp)

/-- All legs at one variable. -/
def base (n : ℕ) : LNet n where
  Inner := Empty
  V := Unit
  legTgt _ := ()
  src := Empty.elim
  tgt := Empty.elim

/-- **One collar**: every leg subdivided by a new variable, and rungs
between the new variables. -/
def extend (X : Type) [Fintype X] (rung : X → Fin n × Fin n) : LNet n where
  Inner := (Fin n ⊕ L.Inner) ⊕ X
  V := L.V ⊕ Fin n
  legTgt k := .inr k
  src := Sum.elim (Sum.elim (fun k => .inr k) (fun b => .inl (L.src b))) (fun x => .inr (rung x).1)
  tgt := Sum.elim (Sum.elim (fun k => .inl (L.legTgt k)) (fun b => .inl (L.tgt b)))
    (fun x => .inr (rung x).2)

/-- The parameters of a collar: `ℓ` on the new legs, `y` on the old links,
`r` on the rungs. -/
def extParams {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (y : (Fin n ⊕ L.Inner) × G → ℂ) (ℓ : Fin n × G → ℂ) (r : X × G → ℂ) :
    (Fin n ⊕ (L.extend X rung).Inner) × G → ℂ :=
  fun p => Sum.elim (fun k => ℓ (k, p.2)) (Sum.elim (fun a => y (a, p.2)) (fun x => r (x, p.2))) p.1

/-- The parity of the rungs at a new variable. -/
def rungPar {X : Type} [Fintype X] (rung : X → Fin n × Fin n) (ρ : X → Bool) (k : Fin n) : Bool :=
  decide (Odd (∑ x, ((if (rung x).1 = k then 1 else 0) + (if (rung x).2 = k then 1 else 0)) *
    (if ρ x then 1 else 0)))

/-- The legs at which the rungs have odd parity. -/
def rungSet {X : Type} [Fintype X] (rung : X → Fin n × Fin n) (ρ : X → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun k => rungPar rung ρ k = true

/-- A sum over the links of the extension splits into new legs, old links and rungs. -/
theorem sum_extend {M : Type} [AddCommMonoid M] {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (f : Fin n ⊕ (L.extend X rung).Inner → M) :
    ∑ a, f a = ∑ k, f (.inl k) + ((∑ k, f (.inr (.inl (.inl k))) +
      ∑ b, f (.inr (.inl (.inr b)))) + ∑ x, f (.inr (.inr x))) := by
  rw [Fintype.sum_sum_type]
  congr 1
  change ∑ a : (Fin n ⊕ L.Inner) ⊕ X, f (.inr a) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]

/-- A sum over the links of a ladder splits into legs and inner links. -/
theorem sum_net {M : Type} [AddCommMonoid M] (f : Fin n ⊕ L.Inner → M) :
    ∑ a, f a = ∑ k, f (.inl k) + ∑ b, f (.inr b) :=
  Fintype.sum_sum_type f

section EndCount

variable {X : Type} [Fintype X] (rung : X → Fin n × Fin n)

/-- New legs have no ends at old variables. -/
theorem ec_old_leg (v : L.V) (k : Fin n) : (L.extend X rung).net.endCount (.inl v) (.inl k) = 0 := by
  simp [Net.endCount, net, extend]

/-- Old legs keep their end counts at old variables. -/
theorem ec_old_oldleg (v : L.V) (k : Fin n) :
    (L.extend X rung).net.endCount (.inl v) (.inr (.inl (.inl k))) = L.net.endCount v (.inl k) := by
  simp [Net.endCount, net, extend]
  congr

/-- Old inner links keep their end counts at old variables. -/
theorem ec_old_inner (v : L.V) (b : L.Inner) :
    (L.extend X rung).net.endCount (.inl v) (.inr (.inl (.inr b))) = L.net.endCount v (.inr b) := by
  simp [Net.endCount, net, extend]
  congr

/-- Rungs have no ends at old variables. -/
theorem ec_old_rung (v : L.V) (x : X) :
    (L.extend X rung).net.endCount (.inl v) (.inr (.inr x)) = 0 := by
  simp [Net.endCount, net, extend]

/-- A new leg has one end at its own new variable. -/
theorem ec_new_leg (k₀ k : Fin n) :
    (L.extend X rung).net.endCount (.inr k₀) (.inl k) = if k = k₀ then 1 else 0 := by
  simp [Net.endCount, net, extend]

/-- An old leg has one end at the new variable of its index. -/
theorem ec_new_oldleg (k₀ k : Fin n) :
    (L.extend X rung).net.endCount (.inr k₀) (.inr (.inl (.inl k))) = if k = k₀ then 1 else 0 := by
  simp [Net.endCount, net, extend]

/-- Old inner links have no ends at new variables. -/
theorem ec_new_inner (k₀ : Fin n) (b : L.Inner) :
    (L.extend X rung).net.endCount (.inr k₀) (.inr (.inl (.inr b))) = 0 := by
  simp [Net.endCount, net, extend]

/-- A rung has one end at each of its two new variables. -/
theorem ec_new_rung (k₀ : Fin n) (x : X) :
    (L.extend X rung).net.endCount (.inr k₀) (.inr (.inr x)) =
      (if (rung x).1 = k₀ then 1 else 0) + (if (rung x).2 = k₀ then 1 else 0) := by
  simp [Net.endCount, net, extend]

end EndCount

/-- The parity condition with two bits holds exactly when the second bit is the first xor the
    parity of `m`. -/
theorem even_bits_iff (b₁ b₂ : Bool) (m : ℕ) :
    Even ((if b₁ then 1 else 0) + ((if b₂ then 1 else 0) + m)) ↔ b₂ = xor b₁ (decide (Odd m)) := by
  cases b₁ <;> cases b₂ <;> simp [Nat.even_add_one, parity_simps]

/-- A bit layer of the extension is admissible exactly when the old layer is and the new legs
    follow the rung parities. -/
theorem bitOK_extend_iff {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (ε : Fin n ⊕ (L.extend X rung).Inner → Bool) :
    (L.extend X rung).net.BitOK ε ↔
      L.net.BitOK (fun a => ε (.inr (.inl a))) ∧
        ∀ k, ε (.inr (.inl (.inl k))) = xor (ε (.inl k))
          (rungPar rung (fun x => ε (.inr (.inr x))) k) := by
  unfold Net.BitOK
  have key : ∀ P : (L.extend X rung).V → Prop,
      (∀ v, P v) ↔ (∀ v : L.V, P (.inl v)) ∧ ∀ k : Fin n, P (.inr k) := fun P => Sum.forall
  rw [key]
  refine and_congr (forall_congr' fun v => ?_) (forall_congr' fun k₀ => ?_)
  · rw [sum_extend, sum_net]
    simp only [ec_old_leg, ec_old_oldleg, ec_old_inner, ec_old_rung, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero]
  · rw [sum_extend]
    simp only [ec_new_leg, ec_new_oldleg, ec_new_inner, ec_new_rung, zero_mul,
      Finset.sum_const_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    rw [rungPar, ← even_bits_iff]

/-- A product over the links of the extension splits into new legs, old links and rungs. -/
theorem prod_extend {M : Type} [CommMonoid M] {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (f : Fin n ⊕ (L.extend X rung).Inner → M) :
    ∏ a, f a = (∏ k, f (.inl k)) * ((∏ a : Fin n ⊕ L.Inner, f (.inr (.inl a))) *
      ∏ x, f (.inr (.inr x))) := by
  rw [Fintype.prod_sum_type]
  congr 1
  change ∏ a : (Fin n ⊕ L.Inner) ⊕ X, f (.inr a) = _
  rw [Fintype.prod_sum_type]

/-- Membership in `S ∆ rungSet` is membership in `S` xor the rung parity. -/
theorem decide_mem_symmDiff_rungSet {X : Type} [Fintype X] (rung : X → Fin n × Fin n)
    (ρ : X → Bool) (S : Finset (Fin n)) (k : Fin n) :
    decide (k ∈ S ∆ rungSet rung ρ) = xor (decide (k ∈ S)) (rungPar rung ρ k) := by
  by_cases h1 : k ∈ S <;> cases h2 : rungPar rung ρ k <;>
    simp [Finset.mem_symmDiff, rungSet, h1, h2]

/-- The one-bit frame function of an `LNet`, read on sets of legs. -/
def oneBit (y : (Fin n ⊕ L.Inner) × G → ℂ) (g : G) (S : Finset (Fin n)) : ℂ :=
  ∑ ε : Fin n ⊕ L.Inner → Bool,
    if (∀ k, ε (.inl k) = decide (k ∈ S)) ∧ L.net.BitOK ε then
      ∏ a, (if ε a then y (a, g) else 1) else 0

/-- The frame function of a ladder network is its one-bit signature. -/
theorem frameFn_net (y : (Fin n ⊕ L.Inner) × G → ℂ) (g : G) (S : Finset (Fin n)) :
    L.net.frameFn y g S = L.oneBit y g S := by
  unfold Net.frameFn oneBit
  congr
  exact Subsingleton.elim _ _

/-- **One collar on the one-bit frame function.** -/
theorem frameFn_extend {X : Type} [Fintype X] [DecidableEq X] (rung : X → Fin n × Fin n)
    (y : (Fin n ⊕ L.Inner) × G → ℂ) (ℓ : Fin n × G → ℂ) (r : X × G → ℂ) (g : G)
    (S : Finset (Fin n)) :
    (L.extend X rung).oneBit (L.extParams rung y ℓ r) g S =
      ∑ ρ : X → Bool, (∏ x, if ρ x then r (x, g) else 1) *
        ((∏ k, if k ∈ S then ℓ (k, g) else 1) * L.oneBit y g (S ∆ rungSet rung ρ)) := by
  unfold oneBit
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  simp only [ite_and]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun ε' => ((fun x => ε' (.inr (.inr x))), fun a => ε' (.inr (.inl a))))
    (fun p => Sum.elim (fun k => decide (k ∈ S)) (Sum.elim p.2 p.1))
    (fun _ _ => by simp) (fun p _ => ?_) (fun ε' hε' => ?_) (fun p _ => rfl) (fun ε' hε' => ?_)
  · rw [Finset.mem_filter]
    exact ⟨by convert Finset.mem_univ _, fun k => rfl⟩
  · have hS := (Finset.mem_filter.mp hε').2
    funext a
    rcases a with k | (a | x)
    · exact (hS k).symm
    · rfl
    · rfl
  · have hS : ∀ k, ε' (.inl k) = decide (k ∈ S) := (Finset.mem_filter.mp hε').2
    have hB := L.bitOK_extend_iff rung ε'
    have hw : (∏ a, if ε' a then L.extParams rung y ℓ r (a, g) else 1) =
        (∏ k, if k ∈ S then ℓ (k, g) else 1) *
          ((∏ a, if ε' (.inr (.inl a)) then y (a, g) else 1) *
            ∏ x, if ε' (.inr (.inr x)) then r (x, g) else 1) := by
      rw [prod_extend]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [hS k]
      by_cases hk : k ∈ S
      · simp only [hk, decide_true, ↓reduceIte]
        rfl
      · simp [hk]
    have hcond : (∀ k, ε' (.inr (.inl (.inl k))) =
        xor (ε' (.inl k)) (rungPar rung (fun x => ε' (.inr (.inr x))) k)) ↔
        ∀ k, ε' (.inr (.inl (.inl k))) =
          decide (k ∈ S ∆ rungSet rung fun x => ε' (.inr (.inr x))) := by
      refine forall_congr' fun k => ?_
      rw [decide_mem_symmDiff_rungSet, hS k]
    dsimp only
    by_cases h1 : L.net.BitOK fun a => ε' (.inr (.inl a))
    · by_cases h2 : ∀ k, ε' (.inr (.inl (.inl k))) =
          xor (ε' (.inl k)) (rungPar rung (fun x => ε' (.inr (.inr x))) k)
      · rw [ite_pos_of (hB.mpr ⟨h1, h2⟩), hw, ite_pos_of (hcond.mp h2), ite_pos_of h1]
        ring
      · rw [ite_neg_of (fun h => h2 (hB.mp h).2), ite_neg_of (fun h => h2 (hcond.mpr h))]
        ring
    · rw [ite_neg_of (fun h => h1 (hB.mp h).1)]
      by_cases hc : ∀ k, ε' (.inr (.inl (.inl k))) =
          decide (k ∈ S ∆ rungSet rung fun x => ε' (.inr (.inr x)))
      · rw [ite_pos_of hc, ite_neg_of h1]
        ring
      · rw [ite_neg_of hc]
        ring

/-- The one-bit frame function of the base at leg parameters zero is the
vacuum. -/
theorem oneBit_base (g : G) (S : Finset (Fin n)) :
    (base n).oneBit (fun _ => 0) g S = vac S := by
  have hzero : ∀ ε : Fin n ⊕ (base n).Inner → Bool, (∃ a, ε a = true) →
      (∏ a, if ε a then (fun _ => (0 : ℂ)) (a, g) else 1) = 0 := by
    rintro ε ⟨a, ha⟩
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  unfold oneBit vac
  by_cases hS : S = ∅
  · subst hS
    rw [ite_pos_of rfl]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hB : (base n).net.BitOK fun _ => false := fun v => by simp
      rw [ite_pos_of ⟨fun k => by simp, hB⟩]
      simp
    · intro ε _ hε
      have : ∃ a, ε a = true := by
        by_contra h
        push Not at h
        exact hε (funext fun a => by simpa using h a)
      split_ifs
      · exact hzero ε this
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_neg_of hS]
    refine Finset.sum_eq_zero fun ε _ => ?_
    split_ifs with h
    · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      exact hzero ε ⟨.inl k, by rw [h.1 k]; simpa using hk⟩
    · rfl

/-- With no rungs, the rung set is empty. -/
theorem rungSet_empty (ρ : Empty → Bool) : rungSet (n := n) Empty.elim ρ = ∅ := by
  ext k
  simp [rungSet, rungPar]

/-- With one rung `(i, j)`, the rung set is `{i, j}` when the rung is set and empty otherwise. -/
theorem rungSet_unit {i j : Fin n} (hij : i ≠ j) (ρ : Unit → Bool) :
    rungSet (fun _ : Unit => (i, j)) ρ = if ρ () then {i, j} else ∅ := by
  ext k
  have hsum : ∀ f : Unit → ℕ, ∑ x, f x = f () := fun f => by simp
  simp only [rungSet, rungPar, Finset.mem_filter, Finset.mem_univ, true_and, hsum,
    decide_eq_true_eq]
  cases h : ρ ()
  · simp
  · by_cases hi : i = k
    · subst hi
      simp [Ne.symm hij]
    · by_cases hj : j = k
      · subst hj
        simp [hi]
      · simp [hi, hj, Ne.symm hi, Ne.symm hj]

end LNet

/-- An `LNet` with parameters. -/
structure LNetP (n : ℕ) (G : Type) where
  L : LNet n
  y : (Fin n ⊕ L.Inner) × G → ℂ

namespace LNetP

/-- A collar carrying `D(s)` on the leg `w` at the group `g₀`. -/
def stepD (P : LNetP n G) (w : Fin n) (s : ℂ) (g₀ : G) : LNetP n G :=
  ⟨P.L.extend Empty Empty.elim, P.L.extParams Empty.elim P.y
    (fun p => if p.1 = w ∧ p.2 = g₀ then s else 1) (fun p => p.1.elim)⟩

/-- A collar carrying `I + t X_i X_j` at the group `g₀`. -/
def stepP (P : LNetP n G) (i j : Fin n) (t : ℂ) (g₀ : G) : LNetP n G :=
  ⟨P.L.extend Unit (fun _ => (i, j)), P.L.extParams (fun _ => (i, j)) P.y (fun _ => 1)
    (fun p => if p.2 = g₀ then t else 0)⟩

/-- A diagonal step multiplies the one-bit signature by `s` on sets containing its leg in its
    group. -/
theorem oneBit_stepD (P : LNetP n G) (w : Fin n) (s : ℂ) (g₀ g : G) (S : Finset (Fin n)) :
    (P.stepD w s g₀).L.oneBit (P.stepD w s g₀).y g S =
      (if w ∈ S ∧ g = g₀ then s else 1) * P.L.oneBit P.y g S := by
  simp only [stepD]
  rw [LNet.frameFn_extend, Fintype.sum_unique, LNet.rungSet_empty, show S ∆ ∅ = S by simp]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  rw [Finset.prod_eq_single w]
  · by_cases hw : w ∈ S <;> simp [hw]
  · intro k _ hk
    simp [hk]
  · simp

/-- A pair step adds `t` times the signature at `S ∆ {i, j}` in its group. -/
theorem oneBit_stepP (P : LNetP n G) {i j : Fin n} (hij : i ≠ j) (t : ℂ) (g₀ g : G)
    (S : Finset (Fin n)) :
    (P.stepP i j t g₀).L.oneBit (P.stepP i j t g₀).y g S =
      P.L.oneBit P.y g S + (if g = g₀ then t else 0) * P.L.oneBit P.y g (S ∆ {i, j}) := by
  simp only [stepP]
  rw [LNet.frameFn_extend]
  rw [Fintype.sum_eq_add (fun _ => false) (fun _ => true)
    (fun h => Bool.false_ne_true (congrFun h ())) (fun ρ hρ => ?_)]
  · simp only [LNet.rungSet_unit hij, Finset.univ_unique, Finset.prod_singleton,
      Bool.false_eq_true, ↓reduceIte, ite_self, Finset.prod_const_one, one_mul]
    rw [show S ∆ ∅ = S by simp]
  · exfalso
    cases h : ρ ()
    · exact hρ.1 (funext fun u => by cases u; exact h)
    · exact hρ.2 (funext fun u => by cases u; exact h)

end LNetP

/-- The parametrized network of one operation. -/
def LOp.step : LOp n G → LNetP n G → LNetP n G
  | .d w s g₀, P => P.stepD w s g₀
  | .p i j t g₀, P => P.stepP i j t g₀

/-- **The ladder network** of a sequence of operations, from all legs at
one variable with leg parameters zero. -/
def ladderP (ops : List (LOp n G)) : LNetP n G :=
  ops.foldl (fun P op => op.step P) ⟨LNet.base n, fun _ => 0⟩

/-- **The ladder has the one-bit signatures of its operations.** -/
theorem oneBit_ladderP (ops : List (LOp n G)) (hops : ∀ op ∈ ops, op.Adj) (g : G) :
    (ladderP ops).L.oneBit (ladderP ops).y g = ladderSig ops g := by
  induction ops using List.reverseRecOn with
  | nil =>
    funext S
    exact LNet.oneBit_base g S
  | append_singleton ops op ih =>
    have ih' := ih fun o ho => hops o (by simp [ho])
    have hop := hops op (by simp)
    have hL : ladderP (ops ++ [op]) = op.step (ladderP ops) := by
      simp [ladderP, List.foldl_append]
    have hS : ladderSig (ops ++ [op]) g =
        if op.grp = g then op.oneBit (ladderSig ops g) else ladderSig ops g := by
      simp [ladderSig, List.foldl_append]
    rw [hL, hS]
    funext S
    cases op with
    | d w s g₀ =>
      simp only [LOp.step, LOp.grp, LOp.oneBit]
      rw [LNetP.oneBit_stepD, ih']
      by_cases hg : g₀ = g
      · subst hg
        simp [dOp]
      · simp [hg, Ne.symm hg]
    | p i j t g₀ =>
      have hij : i ≠ j := fun h => by
        simp only [LOp.Adj] at hop; rw [h] at hop; omega
      simp only [LOp.step, LOp.grp, LOp.oneBit]
      rw [LNetP.oneBit_stepP _ hij, ih']
      by_cases hg : g₀ = g
      · subst hg
        simp [pOp]
      · simp [hg, Ne.symm hg]

/-! ### Every realizable tied product is a ladder -/

/-- Appending an operation applies it to the signature of its group. -/
theorem ladderSig_append_single (ops : List (LOp n G)) (op : LOp n G) (g : G) :
    ladderSig (ops ++ [op]) g =
      if op.grp = g then op.oneBit (ladderSig ops g) else ladderSig ops g := by
  simp [ladderSig, List.foldl_append]

/-- A realizable signature is a multiple of the one-bit signature of a
sequence of operations of one group. -/
theorem realizable_eq_smul_ladderSig {F : Finset (Fin n) → ℂ} (h : Realizable F) (g : G) :
    ∃ (c : ℂ) (ops : List (LOp n G)), (∀ op ∈ ops, op.Adj ∧ op.grp = g) ∧
      F = c • ladderSig ops g := by
  induction h with
  | vac => exact ⟨1, [], by simp, by simp [ladderSig]⟩
  | dOp i s _ ih =>
    obtain ⟨c, ops, hops, rfl⟩ := ih
    refine ⟨c, ops ++ [.d i s g], fun op hop => ?_, ?_⟩
    · rcases List.mem_append.mp hop with h | h
      · exact hops op h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨trivial, rfl⟩
    · rw [ladderSig_append_single]
      funext S
      simp [LOp.grp, LOp.oneBit, dOp]
      ring
  | pOp i j hij t _ ih =>
    obtain ⟨c, ops, hops, rfl⟩ := ih
    refine ⟨c, ops ++ [.p i j t g], fun op hop => ?_, ?_⟩
    · rcases List.mem_append.mp hop with h | h
      · exact hops op h
      · simp only [List.mem_singleton] at h
        subst h
        exact ⟨hij, rfl⟩
    · rw [ladderSig_append_single]
      funext S
      simp [LOp.grp, LOp.oneBit, pOp]
      ring
  | smul c' _ ih =>
    obtain ⟨c, ops, hops, rfl⟩ := ih
    exact ⟨c' * c, ops, hops, by rw [smul_smul]⟩

/-- Folding the operations of group `g` is folding the filtered operations. -/
theorem foldl_sig_filter (g : G) : ∀ (ops : List (LOp n G)) (F : Finset (Fin n) → ℂ),
    ops.foldl (fun F op => if op.grp = g then op.oneBit F else F) F =
      (ops.filter fun op => op.grp = g).foldl
        (fun F op => if op.grp = g then op.oneBit F else F) F
  | [], _ => rfl
  | op :: ops, F => by
    by_cases h : op.grp = g
    · rw [List.filter_cons_of_pos (by simpa using h), List.foldl_cons, List.foldl_cons]
      exact foldl_sig_filter g ops _
    · rw [List.filter_cons_of_neg (by simpa using h), List.foldl_cons, ite_neg_of h]
      exact foldl_sig_filter g ops _

/-- The ladder signature of `g` depends only on the operations of group `g`. -/
theorem ladderSig_filter (ops : List (LOp n G)) (g : G) :
    ladderSig ops g = ladderSig (ops.filter fun op => op.grp = g) g :=
  foldl_sig_filter g ops vac

variable {e : ℕ} {group : Fin e → G}

/-- Filtering a flat map of per-group operations by group `g` keeps the operations of `g`. -/
theorem filter_flatMap_grp (ops : Net.Grp group → List (LOp n G))
    (hops : ∀ g, ∀ op ∈ ops g, op.grp = g.1) (g : Net.Grp group) :
    ∀ l : List (Net.Grp group), l.Nodup →
      ((l.flatMap ops).filter fun op => op.grp = g.1) = if g ∈ l then ops g else []
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.flatMap_cons, List.filter_append, filter_flatMap_grp ops hops g l (List.nodup_cons.mp hl).2]
    by_cases ha : a = g
    · subst ha
      have hnot : a ∉ l := (List.nodup_cons.mp hl).1
      rw [List.filter_eq_self.mpr fun op hop => by simpa using hops a op hop]
      simp [hnot]
    · rw [List.filter_eq_nil_iff.mpr fun op hop => by
        have := hops a op hop
        simp only [decide_eq_true_eq, this]
        exact fun h => ha (Subtype.ext h)]
      simp [Ne.symm ha]

/-- **(Lemma 27.14), the pairing identities** (the hypothesis of
`normalizedProductForm_of`): if every ladder network over a normalized
constraint factorizes, the constraint and its product form have the same
pairing with every tied product of realizable signatures. -/
theorem pairing_realizable {A : (Fin n → Cube e) → ℂ} (hA : NormalFn group n A)
    (F₁ : (oneNet n).Factorization group (fun _ => A))
    (hfac : ∀ ops : List (LOp n G), (∀ op ∈ ops, op.Adj) →
      (ladderP ops).L.net.Factorization group (fun _ => A))
    (δ : Net.Grp group → Finset (Fin n) → ℂ) (hδ : ∀ g, Realizable (δ g)) :
    ∑ α, A α * tiedProd group δ α = ∑ α, prodFn F₁ α * tiedProd group δ α := by
  choose c ops hops hF using fun g : Net.Grp group => realizable_eq_smul_ladderSig (hδ g) g.1
  set all := (Finset.univ : Finset (Net.Grp group)).toList.flatMap ops with hall_def
  have hall : ∀ op ∈ all, op.Adj := by
    intro op hop
    obtain ⟨g, -, hg⟩ := List.mem_flatMap.mp hop
    exact (hops g op hg).1
  have key := Net.pairing_frameFn (ladderP all).L.net hA (hfac all hall) F₁ (ladderP all).y
  have hsig : ∀ g : Net.Grp group, (ladderP all).L.net.frameFn (ladderP all).y g.1 =
      ladderSig (ops g) g.1 := by
    intro g
    funext S
    refine (LNet.frameFn_net (ladderP all).L (ladderP all).y g.1 S).trans ?_
    rw [oneBit_ladderP all hall, ladderSig_filter, hall_def,
      filter_flatMap_grp ops (fun g op h => (hops g op h).2) g _ (Finset.nodup_toList _)]
    simp
  have hT : ∀ α, tiedProd group δ α = (∏ i, c (grpOf group i)) *
      tiedProd group (fun g => (ladderP all).L.net.frameFn (ladderP all).y g.1) α := by
    intro α
    simp only [tiedProd, hsig, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hF (grpOf group i)]
    rfl
  simp only [hT, mul_left_comm _ (∏ i, c (grpOf group i)), ← Finset.mul_sum]
  first | (refine congrArg (HMul.hMul _) ?_; rfl) | (refine congrArg (HSMul.hSMul _) ?_; rfl) | (refine congrArg (fun t => t * _) ?_; rfl) | congr 1

end SymPlGH.Hardness.Sorted.Cycles
