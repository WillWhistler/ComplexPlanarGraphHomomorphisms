module

public import SymPlGH.Evaluation.Odd.Record.ExteriorClasses
public import SymPlGH.Even.Direct.RecordCompressed

/-!
# The lifts of the local tensors of a detached tree in the two texts (Lemma 14.36, with Lemma 14.43, 'Trees')

The expansion writes the map of a detached tree on the wire `m` as
`incl ; (1_{A^∨} ⊗ (one ; t) ⊗ 1_A) ; (1_{A^∨} ⊗ χ) ; (two ⊗ 1_Y)`, with `t : A → Y` the tree and `χ : Y A → A Y` the
crossing of the colour with the string `Y` of the tree. The disc of the tree writes it as the last local tensor
`incl ; (1_{A^∨} ⊗ one ⊗ 1_A) ; ((1_{A^∨} ⊗ cup) ; (two ⊗ 1_{A^∨})) ⊗ 1_{A A}`, a map `m → A^∨ A A`, followed by the
disc of the tree, `A^∨ A A → Y`. A node of a closed expression sits at the class `word R β` (`ExtClass.word`), `R` the
output words of the right arms above it and `β` the class at the root of the node (`LiftedLetters.nodeClass`).

* `ExtClass.word_append_right`, `ExtClass.lift_word_eq_iff`: the class after a concatenation, and two words give the same
  lift exactly when they have the same permutation.
* `ExtClass.lift_word_of_trivial`, `ExtClass.lift_word_swap`: a word of letters of permutation one keeps the lift, and
  a letter of permutation one may be moved from the right end of the right context to its left end. So the
  inclusion, the equality tensor of one leg, the readouts and the equality tensors of three legs of the tree sit at
  the same lift in both texts (the contexts `C ++ [A]` and `[A] ++ C`).
* `ExtClass.detached_two_lift`, `ExtClass.detached_two_twist`: the equality tensor of two legs sits at
  `word Y β` in the expansion and at `word [A^∨, A, A] β` in the disc; the lifts differ by the permutation of `Y`,
  and the difference `l'⁻¹ l` of the lift `l'` of the expansion and the lift `l` of the disc is
  `ρ⁻¹ s(Y) ρ`, `ρ` the lift of `β`; at the closed root `ρ = 1` it is `s(Y)`.
* `nodeTwist_colours`: the twist of the equality tensor of two legs, `A^∨ A → []`, is one at every lift.
* `nodeClass_comp_left`, `nodeClass_comp_right`, `nodeClass_tensor_left`, `nodeClass_tensor_right`,
  `nodeClass_castSource`: the classes of the nodes of a composite and of a tensor product, by coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ}
  {H : Type} [Group H]

/-- A word of letters of permutation one has permutation one. -/
theorem wordPerm_eq_one_of_trivial (σ : Fin n → H) :
    ∀ w : List (Fin n), (∀ a ∈ w, σ a = 1) → wordPerm σ w = 1
  | [], _ => rfl
  | a :: w, h => by
      rw [wordPerm_cons, wordPerm_eq_one_of_trivial σ w (fun b hb => h b (List.mem_cons_of_mem a hb)),
        h a List.mem_cons_self, one_mul]

/-- **The twist of a node between words of letters of permutation one is one** at every lift. -/
theorem nodeTwist_colours (σ : Fin n → H) (u v : List (Fin n)) (hu : ∀ a ∈ u, σ a = 1) (hv : ∀ a ∈ v, σ a = 1)
    (ρ : H) : nodeTwist σ u v ρ = 1 := by
  rw [nodeTwist_eq, wordPerm_eq_one_of_trivial σ u hu, wordPerm_eq_one_of_trivial σ v hv]
  simp

namespace LiftedLetters

variable (T : LiftedLetters R n H) (M : MoritaLines R laws)

namespace ExtClass

variable {T M}

/-- **The class after a concatenation**: the letters of the right part first. -/
theorem word_append_right : ∀ (u v : List (Fin n)) (β : T.ExtClass M), word (u ++ v) β = word u (word v β)
  | [], _, _ => rfl
  | a :: u, v, β => by
      change step a (word (u ++ v) β) = step a (word u (word v β))
      rw [word_append_right u v β]

/-- **Two words give the same lift exactly when they have the same permutation.** -/
theorem lift_word_eq_iff (u v : List (Fin n)) (β : T.ExtClass M) :
    (word u β).lift = (word v β).lift ↔ wordPerm T.σ u = wordPerm T.σ v := by
  rw [lift_word, lift_word, leftLift, leftLift, mul_left_inj, inv_inj]

/-- **A word of letters of permutation one keeps the lift.** -/
theorem lift_word_of_trivial (w : List (Fin n)) (hw : ∀ a ∈ w, T.σ a = 1) (β : T.ExtClass M) :
    (word w β).lift = β.lift := by
  rw [lift_word, leftLift, wordPerm_eq_one_of_trivial T.σ w hw, inv_one, one_mul]

/-- **A letter of permutation one moves across the right context without changing the lift**: the contexts
`C ++ [a]` of the expansion and `[a] ++ C` of the disc give the same lift. -/
theorem lift_word_swap (C : List (Fin n)) (a : Fin n) (ha : T.σ a = 1) (β : T.ExtClass M) :
    (word (C ++ [a]) β).lift = (word ([a] ++ C) β).lift := by
  rw [lift_word_eq_iff, wordPerm_append, wordPerm_append]
  simp [ha]

/-- The same, with the letter moved across the right context of a node inside a part. -/
theorem lift_word_swap' (C : List (Fin n)) (a : Fin n) (ha : T.σ a = 1) (β : T.ExtClass M) :
    (word C (step a β)).lift = (step a (word C β)).lift := by
  have h := lift_word_swap C a ha β
  rw [word_append_right, word_append_right] at h
  exact h

/-- **The lift of the equality tensor of two legs in the expansion** (`word Y β`) in terms of its lift in the disc
(`word W β`, `W = A^∨ A A` of letters of permutation one): the inverse of the permutation of `Y` times it. -/
theorem detached_two_lift (Y W : List (Fin n)) (hW : ∀ a ∈ W, T.σ a = 1) (β : T.ExtClass M) :
    (word Y β).lift = (wordPerm T.σ Y)⁻¹ * (word W β).lift := by
  rw [lift_word, lift_word_of_trivial W hW β, leftLift]

/-- **The difference of the two lifts of the equality tensor of two legs**: with `l'` its lift in the expansion and
`l` its lift in the disc, `l'⁻¹ l = ρ⁻¹ s(Y) ρ`, `ρ` the lift of the class at the root of the detached tree. -/
theorem detached_two_twist (Y W : List (Fin n)) (hW : ∀ a ∈ W, T.σ a = 1) (β : T.ExtClass M) :
    ((word Y β).lift)⁻¹ * (word W β).lift = β.lift⁻¹ * wordPerm T.σ Y * β.lift := by
  rw [lift_word, lift_word_of_trivial W hW β, leftLift]
  group

/-- **At the closed root** (`ρ = 1`) the difference of the two lifts of the equality tensor of two legs is the
permutation of the string of the tree. -/
theorem detached_two_twist_root (Y W : List (Fin n)) (hW : ∀ a ∈ W, T.σ a = 1) :
    ((word Y (root T M)).lift)⁻¹ * (word W (root T M)).lift = wordPerm T.σ Y := by
  rw [detached_two_twist Y W hW, root_lift]
  group

/-- **The two lifts of the equality tensor of two legs agree exactly when the string of the tree has permutation
one.** -/
theorem detached_two_lift_eq_iff (Y W : List (Fin n)) (hW : ∀ a ∈ W, T.σ a = 1) (β : T.ExtClass M) :
    (word Y β).lift = (word W β).lift ↔ wordPerm T.σ Y = 1 := by
  rw [lift_word_eq_iff, wordPerm_eq_one_of_trivial T.σ W hW]

end ExtClass

/-! ## The classes of the nodes by coordinates -/

variable {S : CouponSignature n}

/-- The nodes of the first factor of a composite keep the class. -/
theorem nodeClass_comp_left {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (β : T.ExtClass M) (j : ℕ)
    (hj : j < Expr.arity f) : T.nodeClass M (Expr.comp f g) β (j + 1) = T.nodeClass M f β j := by
  simp [nodeClass, hj]

/-- The nodes of the second factor of a composite keep the class. -/
theorem nodeClass_comp_right {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (β : T.ExtClass M) (j : ℕ) :
    T.nodeClass M (Expr.comp f g) β (Expr.arity f + j + 1) = T.nodeClass M g β j := by
  simp [nodeClass]

/-- The nodes of the left arm of a tensor product take the class at the left end of the output of the right arm. -/
theorem nodeClass_tensor_left {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (β : T.ExtClass M)
    (j : ℕ) (hj : j < Expr.arity f) :
    T.nodeClass M (Expr.tensor f g) β (j + 1) = T.nodeClass M f (ExtClass.word v' β) j := by
  simp [nodeClass, hj]

/-- The nodes of the right arm of a tensor product keep the class. -/
theorem nodeClass_tensor_right {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (β : T.ExtClass M)
    (j : ℕ) : T.nodeClass M (Expr.tensor f g) β (Expr.arity f + j + 1) = T.nodeClass M g β j := by
  simp [nodeClass]

/-- Retyping the source does not change the classes. -/
theorem nodeClass_castSource {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (β : T.ExtClass M) (j : ℕ) :
    T.nodeClass M (castSource h e) β j = T.nodeClass M e β j := by
  subst h
  rfl

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
