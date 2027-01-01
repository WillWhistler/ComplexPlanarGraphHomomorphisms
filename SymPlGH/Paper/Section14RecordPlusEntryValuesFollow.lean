module

public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Evaluation.Odd.Record.StrandNodeData
public import SymPlGH.Even.Direct.TurnValues

/-!
# Positions moved along a run and the lists of the lifts on the global slots (Section 14.10,
Lemma 14.46; Lemma 14.37)

Along its run the position of a letter is moved, where the run enters the first arm of a tensor product, by the top
label of the second arm on the sort of its typed letter (`moveAt`), and between two places its typed letter changes
with its lift. On the global slots (pairs of a sort and a slot) these are the slot permutation of the label
(`slotSigma`) and the twist of the change of lift (`τ`), and the lists of the lifts compose them (`listHom`).

A bijection `φ` of the positions **follows** a bijection `Φ` of the global slots from the typed letter `x` to the typed
letter `x'` (`Follows`) when every slot of the sort of `x` is carried by `Φ` to the slot of the sort of `x'` whose
number is the image under `φ`. Following is kept by products and inverses (`Follows.mul`, `Follows.inv`); the move of a
label at a letter follows its slot permutation (`follows_moveAtEquiv`), and the identity follows a twist from a typed
letter to the typed letter of the same untyped letter at the moved lift (`follows_twist`). So the position read at
the end of a run is the number of the image of the global slot of its start under the product of the lists of the run
(`Follows.val`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {RT : RecordDatum L}

/-- **A bijection of the positions follows a bijection of the global slots** from the typed letter `x` to the typed
letter `x'`: the slot of number `n` of the sort of `x` is carried to the slot of number `φ n` of the sort of `x'`. -/
def Follows (φ : Equiv.Perm ℕ) (Φ : Equiv.Perm (Σ s, Fin (RT.slots s))) (x x' : Fin RT.letters) : Prop :=
  ∀ n (hn : n < RT.slots (RT.letterSort x)), ∃ hn' : φ n < RT.slots (RT.letterSort x'),
    Φ ⟨RT.letterSort x, ⟨n, hn⟩⟩ = ⟨RT.letterSort x', ⟨φ n, hn'⟩⟩

namespace Follows

theorem one (x : Fin RT.letters) : Follows (1 : Equiv.Perm ℕ) (1 : Equiv.Perm (Σ s, Fin (RT.slots s))) x x :=
  fun _ hn => ⟨hn, rfl⟩

theorem mul {φ ψ : Equiv.Perm ℕ} {Φ Ψ : Equiv.Perm (Σ s, Fin (RT.slots s))} {x y z : Fin RT.letters}
    (h₁ : Follows φ Φ x y) (h₂ : Follows ψ Ψ y z) : Follows (ψ * φ) (Ψ * Φ) x z := by
  intro n hn
  obtain ⟨hn₁, e₁⟩ := h₁ n hn
  obtain ⟨hn₂, e₂⟩ := h₂ (φ n) hn₁
  exact ⟨hn₂, by rw [Equiv.Perm.mul_apply, e₁, e₂]; rfl⟩

theorem inv {φ : Equiv.Perm ℕ} {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} {x y : Fin RT.letters}
    (h : Follows φ Φ x y) (hs : RT.slots (RT.letterSort x) = RT.slots (RT.letterSort y)) :
    Follows φ⁻¹ Φ⁻¹ y x := by
  let f : Fin (RT.slots (RT.letterSort x)) → Fin (RT.slots (RT.letterSort y)) :=
    fun n => ⟨φ n, (h n n.isLt).1⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact Fin.ext (φ.injective (congrArg Fin.val hab))
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hs]⟩ |>.2
  intro m hm
  obtain ⟨n, hn⟩ := hsurj ⟨m, hm⟩
  have hφ : φ n = m := congrArg Fin.val hn
  have hφ' : φ⁻¹ m = n := by rw [← hφ]; simp
  have hlt : φ⁻¹ m < RT.slots (RT.letterSort x) := by rw [hφ']; exact n.isLt
  refine ⟨hlt, ?_⟩
  have e : Φ ⟨RT.letterSort x, n⟩ = ⟨RT.letterSort y, ⟨φ n, (h n n.isLt).1⟩⟩ := (h n n.isLt).2
  have hn' : (⟨φ⁻¹ m, hlt⟩ : Fin (RT.slots (RT.letterSort x))) = n := Fin.ext hφ'
  rw [hn', Equiv.Perm.inv_eq_iff_eq, e]
  subst hφ
  rfl

end Follows

/-- **The move of a slot permutation at a letter follows its slot permutation on the global slots**, at a datum
reading its principal slots. -/
theorem follows_moveAtEquiv [RT.PrincipalReaders] (g : RT.Perms) (a : Fin RT.letters) :
    Follows (moveAtEquiv g a) (RT.slotSigma g) a a := by
  intro n hn
  have hn' : n < RT.readerCount a := by rw [RT.readerCount_eq_slots]; exact hn
  have hv : moveAtEquiv g a n = (g (RT.letterSort a) ⟨n, hn⟩ : ℕ) := by
    change RT.moveAt g a n = _
    unfold RecordDatum.moveAt
    rw [dif_pos hn', RT.readerAct_val, RT.readerSlot_eq_cast]
    rfl
  refine ⟨by rw [hv]; exact (g (RT.letterSort a) ⟨n, hn⟩).isLt, ?_⟩
  change (⟨RT.letterSort a, g (RT.letterSort a) ⟨n, hn⟩⟩ : Σ s, Fin (RT.slots s)) = _
  congr 1
  exact Fin.ext hv.symm

section Twist

variable {R₀ : RecordDatum L} {H : Type} [Group H] {T : LiftedLetters RT R₀.letters H}
  {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms} {readers : Fin R₀.letters → ℕ}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ)

include hτ

/-- **The identity follows a twist** from the typed letter of an untyped letter at a lift to its typed letter at the
moved lift. -/
theorem follows_twist [RT.PrincipalReaders] (t l : H) (a : Fin R₀.letters) :
    Follows (1 : Equiv.Perm ℕ) (τ t) (T.lo l a) (T.lo (l * t⁻¹) a) := by
  intro n hn
  have e := letter_slot hτ t l a ⟨n, hn⟩
  refine ⟨by
    rw [← slots_letterSort_lo hreaders l (l * t⁻¹) a]; exact hn, ?_⟩
  rw [e]
  rfl

/-- **The list of a pair follows the move of its slot permutation** at the typed letter at the moved lift: from the
typed letter of an untyped letter at a lift `l` to its typed letter at `l t⁻¹`, `t` the twist of the pair. -/
theorem follows_listHom [RT.PrincipalReaders] (v : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) (a : Fin R₀.letters) :
    Follows (moveAtEquiv v.left (T.lo (l * v.right⁻¹) a)) (listHom hτ.act hτ.mul v) (T.lo l a)
      (T.lo (l * v.right⁻¹) a) := by
  have h := (follows_twist hτ v.right l a).mul (follows_moveAtEquiv v.left (T.lo (l * v.right⁻¹) a))
  rw [mul_one] at h
  rw [listHom_apply]
  exact h

end Twist

/-- **The position read through a following bijection** is the number of the image of the global slot. -/
theorem Follows.val {φ : Equiv.Perm ℕ} {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} {x x' : Fin RT.letters}
    (h : Follows φ Φ x x') (n : ℕ) (hn : n < RT.slots (RT.letterSort x)) :
    ((Φ ⟨RT.letterSort x, ⟨n, hn⟩⟩).2 : ℕ) = φ n ∧ (Φ ⟨RT.letterSort x, ⟨n, hn⟩⟩).1 = RT.letterSort x' := by
  obtain ⟨_, e⟩ := h n hn
  rw [e]
  exact ⟨rfl, rfl⟩

/-- **A turn tuple read through following bijections is at the values of the group words**: when at every turn
coordinate `m` the label is the image of the slot of the start variable under a bijection of the positions that follows
the value `V m` from the typed letter of the start reader to some typed letter, and no slot is explicit, the tuple is
at the values `V` (`TurnValuesAt`). -/
theorem turnValuesAt_of_follows [RT.PrincipalReaders] {d : ℕ} {kind : ℕ → LabShape RT.letters} {wc ps : List ℕ}
    {sv : ℕ → ℕ} {V : ℕ → Equiv.Perm (Σ s, Fin (RT.slots s))}
    {lit : ℕ → Option (Σ a : Fin RT.letters, Fin (RT.readerCount a))} {y t : List (Fin d)}
    (hlit : ∀ m, lit m = none) (hlen : t.length = wc.length)
    (h : ∀ m < wc.length, ∃ (φ : Equiv.Perm ℕ) (xs x : Fin RT.letters) (is : Fin (RT.readerCount xs)) (u : Fin d),
      kind (ps.getD (sv m) 0) = .reader xs ∧ (y[sv m]?).map Fin.val = some is.val ∧ Follows φ (V m) xs x ∧
        t[m]? = some u ∧ u.val = φ is.val) :
    TurnValuesAt (fun _ => True) kind wc ps sv V lit y t := by
  refine ⟨hlen, fun m hm => ?_⟩
  obtain ⟨φ, xs, x, is, u, hk, hy, hf, ht, hu⟩ := h m hm
  have his : (is : ℕ) < RT.slots (RT.letterSort xs) := (RT.readerCount_eq_slots xs) ▸ is.isLt
  obtain ⟨hlt, e⟩ := hf is his
  have hlt' : φ is < RT.readerCount x := (RT.readerCount_eq_slots x).symm ▸ hlt
  refine ⟨u, x, ⟨φ is, hlt'⟩, ht, hu, fun e' he' => (by rw [hlit m] at he'; cases he'), fun _ _ => ⟨xs, is, hk, hy, ?_⟩⟩
  rw [RT.readerSlot_eq_cast, RT.readerSlot_eq_cast]
  exact e.symm

/-- **Following depends only on the sorts of the two letters.** -/
theorem Follows.congr_sort {φ : Equiv.Perm ℕ} {Φ : Equiv.Perm (Σ s, Fin (RT.slots s))} {x x' y y' : Fin RT.letters}
    (h : Follows φ Φ x x') (hx : RT.letterSort x = RT.letterSort y) (hx' : RT.letterSort x' = RT.letterSort y') :
    Follows φ Φ y y' := by
  unfold Follows at h ⊢
  rw [← hx, ← hx']
  exact h

end SymPlGH.Paper.Section14Record
