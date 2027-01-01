module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.Relabel

@[expose] public section

attribute [local simp] Function.swap

/-!
# Reversed spinors

See Lemma 10.8.

The reversed spinor of a spinor on the sites `t_1, …, t_n` lives on `t_n, …, t_1` with the
coordinate `ψ^r(ℓ) = (-1)^{∑_{i<j} p_i p_j} ψ(ℓ reversed)`, the Koszul sign of reversing the
order of the sites (`reversedSpinors`, indices `m + k`). A block of a pair spinor read with its two
positions reversed and its spinor reversed is the same product state (`productValueL_flip`): the
Koszul exponent of the positions changes by `p_u p_v`, and so does the coordinate.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- `∑_{i<j} p_i p_j`. -/
def pairProd : List (ZMod 2) → ZMod 2
  | [] => 0
  | a :: l => a * l.sum + pairProd l

/-- The spinor list with the reversed spinors appended (index `m + k`). -/
abbrev reversedSpinors (spinors : SpinorList L S) : SpinorList L S where
  size := spinors.size + spinors.size
  sites := Fin.addCases spinors.sites fun k => (spinors.sites k).reverse
  coeff := Fin.addCases spinors.coeff fun k ℓ =>
    signOf L (pairProd (letterParities S (spinors.sites k).reverse ℓ)) * spinors.coeff k ℓ.reverse

/-- A block read with its original spinor, or reversed with the reversed spinor. -/
def flipBlock {m : ℕ} (flip : Bool) (β : Block m) : Block (m + m) :=
  if flip then (Fin.natAdd m β.1, β.2.reverse) else (Fin.castAdd m β.1, β.2)

/-- Reversing a pair of distinct positions changes the Koszul sign by the product of their
    parities. -/
theorem kz_pair_reverse (q : ℕ → ZMod 2) {u v : ℕ} (h : u ≠ v) :
    kz q [v, u] = kz q [u, v] + q u * q v := by
  simp only [kz, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · simp [h', Nat.lt_asymm h', mul_comm]
  · simp only [h', Nat.lt_asymm h', ↓reduceIte]
    rw [CharTwo.add_self_eq_zero]

/-- The parity at a position with letter `t` is the parity of `t` at the index there. -/
theorem parL_of_fit {u : List (Fin S.types)} (y : List ℕ) {p : ℕ} {t : Fin S.types}
    (h : u[p]? = some t) : parL u y p = S.parity t (y.getD p 0) := by
  have hp : p < u.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; exact absurd h (by simp)
  rw [List.getElem?_eq_getElem hp] at h
  simp [parL, hp, Option.some.inj h]

/-- The coordinate of a flipped pair block is the original coordinate times `(-1)^{p_u p_v}`. -/
theorem coeff_flip (spinors : SpinorList L S) {u : List (Fin S.types)} (y : List ℕ)
    (β : Block spinors.size) (hfit : β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some)
    {a b : ℕ} (hβ : β.2 = [a, b]) :
    Fin.addCases (motive := fun _ => List ℕ → L.K) spinors.coeff
      (fun k ℓ => signOf L (pairProd (letterParities S (spinors.sites k).reverse ℓ)) *
        spinors.coeff k ℓ.reverse)
      (Fin.natAdd spinors.size β.1) (β.2.reverse.map fun p => y.getD p 0) =
      signOf L (parL u y a * parL u y b) * spinors.coeff β.1 (β.2.map fun p => y.getD p 0) := by
  rw [hβ] at hfit ⊢
  obtain ⟨f, f', hs⟩ : ∃ f f', spinors.sites β.1 = [f, f'] := by
    have hl := congrArg List.length hfit
    simp only [List.length_map, List.length_cons, List.length_nil] at hl
    match h : spinors.sites β.1, hl with
    | [f, f'], _ => exact ⟨f, f', rfl⟩
  rw [hs] at hfit
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfit
  obtain ⟨ha, hb⟩ := hfit
  simp only [Fin.addCases_right, hs, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil]
  congr 2
  rw [parL_of_fit y ha, parL_of_fit y hb]
  simp [letterParities, pairProd, mul_comm]

/-- **Flipping pair blocks does not change the product state.** -/
theorem productValueL_flip (spinors : SpinorList L S) {u : List (Fin S.types)}
    (A : List (Block spinors.size)) (flips : Block spinors.size → Bool) (fit : BlocksFit spinors u A)
    (two : ∀ β ∈ A, β.2.length = 2) (y : List ℕ) :
    productValueL (reversedSpinors spinors) u (A.map fun β => flipBlock (flips β) β) y =
      productValueL spinors u A y := by
  unfold productValueL
  have hnd := fit.1
  set q := parL u y
  -- the change of the Koszul exponent and of the coordinates, block by block
  have key : ∀ B : List (Block spinors.size), (∀ β ∈ B, β ∈ A) → (positions B).Nodup →
      kz q (positions (B.map fun β => flipBlock (flips β) β)) =
        kz q (positions B) + (B.map fun β => if flips β then
          q (β.2.getD 0 0) * q (β.2.getD 1 0) else 0).sum ∧
      (B.map fun β => (reversedSpinors spinors).coeff (flipBlock (flips β) β).1
        ((flipBlock (flips β) β).2.map fun p => y.getD p 0)).prod =
        signOf L ((B.map fun β => if flips β then
          q (β.2.getD 0 0) * q (β.2.getD 1 0) else 0).sum) *
        (B.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod := by
    intro B hB nd
    induction B with
    | nil => simp [positions, kz, signOf]
    | cons β B ih =>
      have hβA := hB β (by simp)
      have nd' : (β.2 ++ positions B).Nodup := nd
      obtain ⟨ih1, ih2⟩ := ih (fun γ hγ => hB γ (List.mem_cons_of_mem _ hγ))
        (List.nodup_append.mp nd').2.1
      obtain ⟨a, b, hab⟩ : ∃ a b, β.2 = [a, b] := by
        have := two β hβA
        match h : β.2, this with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hne : a ≠ b := by
        have := (List.nodup_append.mp nd').1
        rw [hab] at this
        simpa using this
      have hpos : (flipBlock (flips β) β).2.Perm β.2 := by
        unfold flipBlock; split_ifs
        · exact List.reverse_perm _
        · exact List.Perm.refl _
      have hrest : ((B.map fun γ => flipBlock (flips γ) γ).flatMap Prod.snd).Perm
          (B.flatMap Prod.snd) := by
        rw [List.flatMap_map]
        apply List.Perm.flatMap_left
        intro γ _
        unfold flipBlock; split_ifs
        · exact List.reverse_perm _
        · exact List.Perm.refl _
      constructor
      · simp only [List.map_cons, positions, List.flatMap_cons] at ih1 ⊢
        rw [kz_append, kz_append, ih1, crossR_perm q hpos hrest]
        unfold flipBlock
        by_cases hf : flips β
        · simp only [hf, ↓reduceIte, List.sum_cons]
          rw [hab, show ([a, b] : List ℕ).reverse = [b, a] from rfl, kz_pair_reverse q hne]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          ring
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, List.sum_cons, zero_add]
          ring
      · simp only [List.map_cons, List.prod_cons, List.sum_cons, Doubling.signOf_add]
        rw [ih2]
        unfold flipBlock
        by_cases hf : flips β
        · simp only [hf, ↓reduceIte]
          have hcf := coeff_flip spinors y β (fit.2 β hβA) hab
          rw [hcf, hab]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          ring
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, signOf, Fin.addCases_left]
          simp
  obtain ⟨k1, k2⟩ := key A (fun β h => h) hnd
  rw [k1, List.map_map]
  simp only [Function.comp_def]
  rw [k2, Doubling.signOf_add]
  have hsq : ∀ e : ZMod 2, signOf L e * signOf L e = 1 := by
    intro e; unfold signOf; split_ifs <;> simp
  calc _ = signOf L (kz q (positions A)) *
        (signOf L ((A.map fun β => if flips β then q (β.2.getD 0 0) * q (β.2.getD 1 0) else 0).sum) *
          signOf L ((A.map fun β => if flips β then q (β.2.getD 0 0) * q (β.2.getD 1 0) else 0).sum)) *
        (A.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod := by ring
    _ = _ := by rw [hsq, mul_one]

end SymPlGH.Evaluation.Odd.Overlap
