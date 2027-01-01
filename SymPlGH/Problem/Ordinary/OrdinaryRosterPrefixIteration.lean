module

public import SymPlGH.Problem.Ordinary.OrdinaryRosterPairedClosure

/-!
# Arithmetic residuals of ordered reflected caps

The residual after closing a prefix sums exactly over the
original common prefix colours. Its surviving ports are
stored in the cap order. Capping advances the prefix by one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.OrderedRosterAssembly

open Matrix SymPlGH
open scoped Classical BigOperators

variable {C K : Type} [Fintype C] [Field K]

omit [Fintype C] [Field K] in
/-- Change the arity index without moving any port. -/
def castOrdinaryTensor {a b : ℕ} (size : a = b) (f : (Fin b → C) → K) : (Fin a → C) → K :=
  fun pins => f (pins ∘ Fin.cast size.symm)

omit [Fintype C] [Field K] in
/-- Casting twice is casting along the composite. -/
theorem castOrdinaryTensor_trans {a b c : ℕ} (first : a = b) (second : b = c)
    (f : (Fin c → C) → K) :
    castOrdinaryTensor first (castOrdinaryTensor second f) =
      castOrdinaryTensor (first.trans second) f := by
  subst b
  subst c
  rfl

omit [Fintype C] [Field K] in
/-- Splitting a colouring with a leading pair into paired assignments puts the two pair colours at
    the head of the two sides. -/
theorem pairedAssignments_append (n : ℕ) (p : Fin 2 → C) (z : Fin (pairedPortCount n) → C) :
    pairedAssignments (n+1) (Fin.append p z) =
      (Fin.cons (p 0) (pairedAssignments n z).1,Fin.cons (p 1) (pairedAssignments n z).2) := by
  let combine := ((finTwoArrowEquiv C).prodCongr (pairedAssignments n)).trans
    ((Equiv.prodProdProdComm C C (Fin n → C) (Fin n → C)).trans
      ((Fin.consEquiv (fun _ : Fin (n+1) => C)).prodCongr (Fin.consEquiv (fun _ : Fin (n+1) => C))))
  let split : (Fin (2+pairedPortCount n) → C) ≃ (Fin 2 → C) × (Fin (pairedPortCount n) → C) :=
    (Fin.appendEquiv 2 (pairedPortCount n)).symm
  change combine (split (Fin.append p z)) = _
  have read : split (Fin.append p z) = (p,z) :=
    (Fin.appendEquiv 2 (pairedPortCount n)).symm_apply_apply (p,z)
  rw [read]
  rfl

/-- Match the original two boundary words on their first
`a` positions. The `b` remaining pairs are in the cap order. -/
def reflectedPrefixTensor (conjugate : K →+* K) (a b : ℕ)
    (f g : (Fin (a+b) → C) → K) (pins : Fin (pairedPortCount b) → C) : K :=
  let pair := pairedAssignments b pins
  ∑ z : Fin a → C, conjugate (f (Fin.append z pair.1)) * g (Fin.append z pair.2)

/-- With an empty prefix, the reflected prefix tensor is the paired tensor. -/
theorem reflectedPrefixTensor_empty (conjugate : K →+* K) (b : ℕ)
    (f g : (Fin b → C) → K) :
    reflectedPrefixTensor conjugate 0 b (castOrdinaryTensor (Nat.zero_add b) f)
      (castOrdinaryTensor (Nat.zero_add b) g) = pairedTensor (conjugate ∘ f) g := by
  let _ : Unique (Fin 0 → C) := ⟨⟨Fin.elim0⟩,fun _ => funext fun i => i.elim0⟩
  funext pins
  let pair := pairedAssignments b pins
  have append (x : Fin b → C) :
      Fin.append (Fin.elim0 : Fin 0 → C) x ∘ Fin.cast (Nat.zero_add b).symm = x := by
    funext i
    have index : Fin.cast (Nat.zero_add b).symm i = Fin.natAdd 0 i := by
      apply Fin.ext
      simp
    rw [Function.comp_apply,index,Fin.append_right]
  change (∑ z : Fin 0 → C,
    conjugate (f (Fin.append z pair.1 ∘ Fin.cast (Nat.zero_add b).symm)) *
      g (Fin.append z pair.2 ∘ Fin.cast (Nat.zero_add b).symm)) =
    conjugate (f pair.1) * g pair.2
  rw [Fintype.sum_unique]
  change conjugate (f (Fin.append Fin.elim0 pair.1 ∘ Fin.cast (Nat.zero_add b).symm)) *
    g (Fin.append Fin.elim0 pair.2 ∘ Fin.cast (Nat.zero_add b).symm) = _
  rw [append,append]

/-- The next cap extends the original shared prefix by one colour. -/
theorem cap_reflectedPrefixTensor (conjugate : K →+* K) (a b : ℕ)
    (f g : (Fin (a+(b+1)) → C) → K) :
    capInitialTensor (reflectedPrefixTensor conjugate a (b+1) f g) =
      reflectedPrefixTensor conjugate (a+1) b (castOrdinaryTensor (Nat.add_right_comm a 1 b) f)
        (castOrdinaryTensor (Nat.add_right_comm a 1 b) g) := by
  funext pins
  let pair := pairedAssignments b pins
  have append (z : Fin a → C) (c : C) (x : Fin b → C) :
      Fin.append (Fin.snoc z c) x ∘ Fin.cast (Nat.add_right_comm a 1 b).symm =
        Fin.append z (Fin.cons c x) := by
    rw [Fin.append_left_snoc]
    rfl
  simp only [capInitialTensor,reflectedPrefixTensor,pairedAssignments_append]
  let term (p : C × (Fin a → C)) :=
    conjugate (f (Fin.append p.2 (Fin.cons p.1 pair.1))) * g (Fin.append p.2 (Fin.cons p.1 pair.2))
  calc
    _ = ∑ p, term p := (Fintype.sum_prod_type term).symm
    _ = _ := by
      apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (a+1) => C))
      intro p
      change term p =
        conjugate (f (Fin.append (Fin.snoc p.2 p.1) pair.1 ∘ Fin.cast (Nat.add_right_comm a 1 b).symm)) *
          g (Fin.append (Fin.snoc p.2 p.1) pair.2 ∘ Fin.cast (Nat.add_right_comm a 1 b).symm)
      rw [append,append]

/-- A Gram read at each exact original prefix supplies the
recursive cap certificate for the ordered reflected pairing. -/
theorem pairedCapReads_of_prefixGrams (conjugate : K →+* K)
    (two : Set (Matrix (Fin 2 → C) (Fin 2 → C) K)) {n : ℕ}
    (f g : (Fin n → C) → K)
    (reads : ∀ a b (size : a+(b+1) = n),
      normalizedOrdinaryReducedGram conjugate (initialBoundaryArray
        (reflectedPrefixTensor conjugate a (b+1) (castOrdinaryTensor size f)
          (castOrdinaryTensor size g))) ∈ two) :
    PairedCapReads conjugate two n (pairedTensor (conjugate ∘ f) g) := by
  have all (b a : ℕ) (size : a+b = n) :
      PairedCapReads conjugate two b
        (reflectedPrefixTensor conjugate a b (castOrdinaryTensor size f) (castOrdinaryTensor size g)) := by
    induction b generalizing a with
    | zero => trivial
    | succ b ih =>
      refine ⟨reads a b size,?_⟩
      rw [cap_reflectedPrefixTensor,castOrdinaryTensor_trans,castOrdinaryTensor_trans]
      exact ih (a+1) ((Nat.add_right_comm a 1 b).trans size)
  simpa only [reflectedPrefixTensor_empty] using all n 0 (Nat.zero_add n)

end SymPlGH.OrderedRosterAssembly
