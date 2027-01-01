module

public import SymPlGH.Evaluation.Odd.Record.GlobalSlotTwist
public import SymPlGH.Evaluation.Odd.Record.TwistSupportData

/-!
# Lifts and names (Section 14.10, Lemma 14.45)

Section 14.10 of the paper names a number independently of its place. The strings of the program permute the
wires of the family; the *shift* of a string is the bijection of the numbers that it induces. Every gap of a
disc carries a *lift*, computed from the right: the gap at the right end of the root has the identity, and the
gap to the left of a part `S` of a front or a port ending at a gap of lift `ς` has the lift `S⁻¹ ς`. The *name*
of a number `ν` at a gap of lift `ς` is `ς⁻¹ ν`, and the *list* of a disc, whose edge carries the renumbering
`g` between the left end of its port (lift `ς⁻`) and the left end of its front (lift `ς⁺`), is the same
bijection in names, `(ς⁺)⁻¹ g ς⁻`.

The library works in the same terms: the lifts are the elements of a group `H`, a letter acts on the lift on
its left by `σ`, the left lift of a word ending at the lift `ρ` is `leftLift σ w ρ = (wordPerm σ w)⁻¹ ρ`, and
the list of a node is its renumbering read through the twist `nodeTwist σ u v ρ`, the quotient of the left lifts
of its output and its input. Its numbers are the global slots, on which the lifts act by a `SlotTwist`.

This file proves Lemma 14.45 in these terms, for a group of shifts acting on the numbers:

* (NR1) `names_N1`: the name of a number does not change where it passes a string: the number `ν` at the left
  of a word is the number `wordPerm σ w • ν` at its right, and both have one name; `names_lift_root`,
  `names_lift_append`: the lifts computed from the right;
* (NR2) `names_N2`: across the edge of a disc the name `x` on the side of the port becomes `𝐠 x` on the side of
  the front, `𝐠 = (ς⁺)⁻¹ g ς⁻` (`discList`); `names_N2_place`: the list does not depend on the place at which
  the edge meets the letters, an edge led through a word arriving with the conjugate renumbering;
* (NR3) `names_N3`: the lists of the discs of a composite multiply, consecutive discs meeting at one gap;
  `names_N3_root`: the list of the root is the identity; `nodeTwist_mul_nodeTwist`: the twists of the library
  compose in the same way;
* the list of a node of the library is its renumbering in names (`twSlotList_nodeTwist`): with the twist of the
  node, the stored list is `(τ a)⁻¹ g' (τ b)` for the lifts `a`, `b` of its output and input;
* (NR4) `names_N4`: the slot read by a letter at a gap of lift `l` is the image, under the twist of the lifts,
  of the slot read by that letter at the exterior gap of lift `1`, and in general at any other lift: a label
  leg taken at a gap and led to the exterior reads the number moved by the lift of the gap, whatever the way.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Names

open SymPlGH.Evaluation.Odd.Record

/-! ## Names of numbers at gaps -/

section Abstract

variable {n : ℕ} {H : Type} [Group H] (σ : Fin n → H) {X : Type} [MulAction H X]

/-- **The name of a number at a gap** of lift `ς`: the number `ς⁻¹ ν`. -/
def name (ς : H) (ν : X) : X := ς⁻¹ • ν

/-- **The lift at the right end of the root is the identity**, and an empty part does not change a lift. -/
theorem names_lift_root : leftLift σ [] (1 : H) = 1 := leftLift_nil σ 1

/-- **The lifts are computed along the program from the right**: the lift to the left of `u v` is the lift to
the left of `u` at the gap to the left of `v`. -/
theorem names_lift_append (u v : List (Fin n)) (ρ : H) :
    leftLift σ (u ++ v) ρ = leftLift σ u (leftLift σ v ρ) :=
  leftLift_append σ u v ρ

/-- **(NR1): a name does not change along a string**: the number `ν` at the gap to the left of a word `w` ending
at a gap of lift `ς` is the number `wordPerm σ w • ν` at that gap, and the two have the same name. -/
theorem names_N1 (w : List (Fin n)) (ς : H) (ν : X) :
    name (leftLift σ w ς) ν = name ς (wordPerm σ w • ν) := by
  unfold name leftLift
  rw [mul_inv_rev, inv_inv, mul_smul]

/-- **The list of a disc**: the renumbering `g` of its edge in names, `(ς⁺)⁻¹ g ς⁻`, for the lifts `ς⁺` at the
left end of its front and `ς⁻` at the left end of its port. -/
def discList (ςp g ςm : H) : H := ςp⁻¹ * g * ςm

/-- **(NR2): the edge of a disc moves names by its list**: the name `x` on the side of the port (the number
`ς⁻ x`) is carried by the renumbering `g` to the number whose name on the side of the front is `𝐠 x`. -/
theorem names_N2 (ςp g ςm : H) (x : X) : name ςp (g • ςm • x) = discList ςp g ςm • x := by
  unfold name discList
  rw [mul_smul, mul_smul]

/-- **(NR2), whatever the place**: an edge led to the left through a word `w` arrives with the conjugate
renumbering, the lifts on both sides moving by the word, and its list is unchanged. -/
theorem names_N2_place (w : List (Fin n)) (ςp g ςm : H) :
    discList (leftLift σ w ςp) ((wordPerm σ w)⁻¹ * g * wordPerm σ w) (leftLift σ w ςm) = discList ςp g ςm := by
  unfold discList leftLift
  group

/-- **(NR3): the lists of consecutive discs multiply**: when the disc `j` relates the gaps of lifts `l j` and
`l (j + 1)`, the product of the lists is the list of the product of the renumberings between the two outer
gaps. -/
theorem names_N3 : ∀ (m : ℕ) (l : Fin (m + 1) → H) (g : Fin m → H),
    (List.ofFn fun j => discList (l j.castSucc) (g j) (l j.succ)).prod =
      discList (l 0) (List.ofFn g).prod (l (Fin.last m))
  | 0, l, g => by simp [discList]
  | m + 1, l, g => by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      have ih := names_N3 m (fun j => l j.succ) (fun j => g j.succ)
      simp only [Fin.succ_castSucc] at ih
      rw [ih]
      simp only [discList, Fin.castSucc_zero, Fin.succ_last]
      group

/-- **(NR3), the root**: a disc whose two left ends are one gap and whose renumbering is the identity has the
identity as its list. -/
theorem names_N3_root (ρ : H) : discList ρ 1 ρ = 1 := by
  simp [discList]

/-- **The twist of a node is the list of the identity renumbering** between its output and input lifts. -/
theorem nodeTwist_eq_discList (u v : List (Fin n)) (ρ : H) :
    nodeTwist σ u v ρ = discList (leftLift σ v ρ) 1 (leftLift σ u ρ) := by
  simp [nodeTwist, discList]

/-- **The twists of consecutive nodes compose** (N3 for the twists of the library). -/
theorem nodeTwist_mul_nodeTwist (u v w : List (Fin n)) (ρ : H) :
    nodeTwist σ v w ρ * nodeTwist σ u v ρ = nodeTwist σ u w ρ := by
  simp only [nodeTwist]
  group

end Abstract

/-! ## The lists of the library in names -/

section Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms}
  {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (R.slots s))}

/-- **The stored list of a node is its renumbering in names**: at the twist of the node `u → v` at the right lift
`ρ`, the stored list of the slot permutation `g` is `(τ a)⁻¹ (act a g) (τ b)` on the global slots, `a` and `b`
the left lifts of the output and the input, `act a g` the renumbering read at the place of the edge. -/
theorem twSlotList_nodeTwist (hτ : SlotTwist T A act readers hreaders τ) (g : R.Perms) (u v : List (Fin n))
    (ρ : H) :
    twSlotList τ g (nodeTwist T.σ u v ρ) =
      (τ (leftLift T.σ v ρ))⁻¹ * R.slotSigma (act (leftLift T.σ v ρ) g) * τ (leftLift T.σ u ρ) := by
  have hdef : twSlotList τ g (nodeTwist T.σ u v ρ) = R.slotSigma g * τ (nodeTwist T.σ u v ρ) := by
    ext x <;> rfl
  rw [hdef, nodeTwist, hτ.mul, hτ.inv]
  have hc : R.slotSigma (act (leftLift T.σ v ρ) g) =
      τ (leftLift T.σ v ρ) * R.slotSigma g * (τ (leftLift T.σ v ρ))⁻¹ := by
    rw [hτ.act (leftLift T.σ v ρ) g]
    group
  rw [hc]
  group

/-- The slot read by a reader at a lift, transported along an equality of lifts. -/
theorem readSlot_congr {l₀ l₁ l₂ : H} (e : l₁ = l₂) (a : Fin n) (i : Fin (R.readerCount (T.lo l₀ a)))
    (h₁ : R.readerCount (T.lo l₀ a) = R.readerCount (T.lo l₁ a))
    (h₂ : R.readerCount (T.lo l₀ a) = R.readerCount (T.lo l₂ a)) :
    (⟨R.letterSort (T.lo l₁ a), R.readerSlot (T.lo l₁ a) (Fin.cast h₁ i)⟩ : Σ s, Fin (R.slots s)) =
      ⟨R.letterSort (T.lo l₂ a), R.readerSlot (T.lo l₂ a) (Fin.cast h₂ i)⟩ := by
  subst e
  rfl

/-- **(NR4): label legs follow the lifts**: the slot read by the reader `i` of the letter `a` at a gap of lift
`l'` is the image under the twist `τ (l'⁻¹ l)` of the slot read by that reader at a gap of lift `l`; at the
exterior, of lift `1`, the twist is `τ l'⁻¹`. -/
theorem names_N4 (hτ : SlotTwist T A act readers hreaders τ) (l l' : H) (a : Fin n)
    (i : Fin (R.readerCount (T.lo l a))) :
    τ (l'⁻¹ * l) ⟨R.letterSort (T.lo l a), R.readerSlot (T.lo l a) i⟩ =
      ⟨R.letterSort (T.lo l' a),
        R.readerSlot (T.lo l' a) (Fin.cast ((hreaders l a).trans (hreaders l' a).symm) i)⟩ := by
  rw [hτ.letter (l'⁻¹ * l) l a i]
  exact readSlot_congr (by group) a i _ _

/-- **(NR4) at the exterior**: the slot read at a gap of lift `l` is the slot read at the exterior moved by
`τ l⁻¹`. -/
theorem names_N4_exterior (hτ : SlotTwist T A act readers hreaders τ) (l : H) (a : Fin n)
    (i : Fin (R.readerCount (T.lo 1 a))) :
    τ l⁻¹ ⟨R.letterSort (T.lo 1 a), R.readerSlot (T.lo 1 a) i⟩ =
      ⟨R.letterSort (T.lo l a),
        R.readerSlot (T.lo l a) (Fin.cast ((hreaders 1 a).trans (hreaders l a).symm) i)⟩ := by
  have h := names_N4 hτ 1 l a i
  rw [mul_one] at h
  exact h

end Record

end SymPlGH.Paper.Names
