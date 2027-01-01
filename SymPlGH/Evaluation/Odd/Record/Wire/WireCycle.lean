module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireFactor
public import SymPlGH.Evaluation.Odd.Record.Wire.WireSplit

/-!
# A three-cycle crossing a cut, carried by moving wires

See Section 14.

For a word `A ++ B` and a three-cycle `g` of its positions moving equal letters, the moved positions in `B` are
selected (`cycSel`); their letters form the wires `W`, the other letters of `B` the rest. The routing `selRoute`
of `B` from `W ++ rest`, behind the identity of `A`, conjugates the three-cycle `g'` of `A ++ W` on the images of
the moved positions, with the units on the rest, into `g` (`cycRoute_identity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Equiv Equiv.Perm

namespace VerificationData
open VerShared (mem_selIdx restWord routeValid_selRoute selIdx selInv selInv_selRoute selRoute selWord)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws}

variable (A B : List (Fin V.pieces)) (g : Perm (Fin (A ++ B).length))

/-- The position in `A ++ B` of a position of `B`. -/
def posB (b : Fin B.length) : Fin (A ++ B).length := ⟨A.length + b.val, by simp⟩

/-- The positions of `B` moved by `g`. -/
def cycSel : Fin B.length → Bool := fun b => decide (g (posB A B b) ≠ posB A B b)

/-- The route of the identity of `A` and the routing of `B` from its moved letters and the rest. -/
def cycF (p : ℕ) : ℕ := appendFun A.length (fun p => p) (selRoute B (cycSel A B g)) p

/-- Its inverse. -/
def cycFinv (q : ℕ) : ℕ := appendFun A.length (fun p => p) (selInv B (cycSel A B g)) q

/-- The length of `A ++ B` is the sum of the lengths. -/
theorem length_append_AB : (A ++ B).length = A.length + B.length := List.length_append

/-- The inverse cyclic route undoes the cyclic route. -/
theorem cycFinv_cycF (p : ℕ) (hp : p < (A ++ B).length) : cycFinv A B g (cycF A B g p) = p := by
  rw [length_append_AB] at hp
  unfold cycF cycFinv appendFun
  by_cases h : p < A.length
  · simp [h]
  · simp only [h, ite_false, Nat.add_sub_cancel_left, show ¬ (A.length + selRoute B (cycSel A B g) (p - A.length) <
      A.length) by omega]
    rw [selInv_selRoute B _ _ (by omega)]
    omega

/-- A position is selected by the cycle exactly when the permutation moves it. -/
theorem cycSel_iff (p : ℕ) (hp : p < (A ++ B).length) (hpn : A.length ≤ p) :
    cycSel A B g ⟨p - A.length, by rw [length_append_AB] at hp; omega⟩ = true ↔ g ⟨p, hp⟩ ≠ ⟨p, hp⟩ := by
  have e : posB A B ⟨p - A.length, by rw [length_append_AB] at hp; omega⟩ = ⟨p, hp⟩ := by
    apply Fin.ext
    simp only [posB]
    omega
  simp [cycSel, e]

/-- The number of moved positions of `B`. -/
abbrev cycK : ℕ := (selIdx B (cycSel A B g)).length

/-- **A moved position goes into `A ++ W`.** -/
theorem cycF_lt_of_moved (p : ℕ) (hp : p < (A ++ B).length) (hm : g ⟨p, hp⟩ ≠ ⟨p, hp⟩) :
    cycF A B g p < A.length + cycK A B g := by
  unfold cycF appendFun
  by_cases h : p < A.length
  · simp only [h, ite_true]
    omega
  · simp only [h, ite_false]
    have hb : p - A.length < B.length := by rw [length_append_AB] at hp; omega
    have hs := (cycSel_iff A B g p hp (by omega)).2 hm
    unfold selRoute
    rw [dite_eq_left hb, ite_eq_left hs]
    have := List.idxOf_lt_length_iff.2 ((mem_selIdx B _ ⟨p - A.length, hb⟩).2 hs)
    simp only [cycK]
    omega

/-- **An unmoved position of `B` goes into the rest.** -/
theorem cycF_ge_of_fixed (p : ℕ) (hp : p < (A ++ B).length) (hpn : A.length ≤ p) (hm : g ⟨p, hp⟩ = ⟨p, hp⟩) :
    A.length + cycK A B g ≤ cycF A B g p := by
  unfold cycF appendFun
  simp only [show ¬ p < A.length by omega, ite_false]
  have hb : p - A.length < B.length := by rw [length_append_AB] at hp; omega
  have hs : cycSel A B g ⟨p - A.length, hb⟩ = false := by
    have := cycSel_iff A B g p hp hpn
    simpa [hm] using this
  unfold selRoute
  rw [dite_eq_left hb, ite_eq_right (by simp [hs])]
  simp only [cycK]
  omega

/-- The cyclic route fixes the positions of `A`. -/
theorem cycF_of_lt (p : ℕ) (hp : p < A.length) : cycF A B g p = p := by
  simp [cycF, appendFun, hp]

/-- The cyclic route is injective on positions. -/
theorem cycF_inj (p p' : ℕ) (hp : p < (A ++ B).length) (hp' : p' < (A ++ B).length)
    (h : cycF A B g p = cycF A B g p') : p = p' := by
  rw [← cycFinv_cycF A B g p hp, ← cycFinv_cycF A B g p' hp', h]

/-- **The moved positions keep their letters in `A ++ W`.** -/
theorem cycF_letter (p : ℕ) (hp : p < (A ++ B).length) (hm : g ⟨p, hp⟩ ≠ ⟨p, hp⟩) :
    (A ++ selWord B (cycSel A B g))[cycF A B g p]? = (A ++ B)[p]? := by
  by_cases h : p < A.length
  · rw [cycF_of_lt A B g p h, List.getElem?_append_left h, List.getElem?_append_left h]
  · have hb : p - A.length < B.length := by rw [length_append_AB] at hp; omega
    have hlt := cycF_lt_of_moved A B g p hp hm
    have e : cycF A B g p = A.length + selRoute B (cycSel A B g) (p - A.length) := by
      simp [cycF, appendFun, h]
    have hj : selRoute B (cycSel A B g) (p - A.length) < (selWord B (cycSel A B g)).length := by
      rw [e] at hlt
      simp only [cycK] at hlt
      simp only [List.length_map]
      omega
    rw [e, List.getElem?_append_right (show A.length ≤ A.length + selRoute B (cycSel A B g) (p - A.length) by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_right (show A.length ≤ p by omega),
      ← List.getElem?_append_left (l₂ := restWord B (cycSel A B g)) hj,
      (routeValid_selRoute B (cycSel A B g)).letter _ hb]

/-- **The route identity of the carried three-cycle** (Section 15): conjugating the three-cycle of `A ++ W` on
the images of the moved positions, extended by the identity on the rest, by the routing `cycF` gives the inverse
of `g` on positions. -/
theorem cycRoute_identity (x₁ x₂ x₃ : Fin (A ++ B).length) (h12 : g x₁ = x₂) (h23 : g x₂ = x₃) (h31 : g x₃ = x₁)
    (hd12 : x₁ ≠ x₂) (hd13 : x₁ ≠ x₃) (hd23 : x₂ ≠ x₃)
    (hsupp : ∀ y, g y ≠ y → y = x₁ ∨ y = x₂ ∨ y = x₃)
    (X Y Z : Fin (A ++ selWord B (cycSel A B g)).length) (hX : X.val = cycF A B g x₁) (hY : Y.val = cycF A B g x₂)
    (hZ : Z.val = cycF A B g x₃) :
    ∀ p (hp : p < (A ++ B).length),
      cycFinv A B g (appendFun (A ++ selWord B (cycSel A B g)).length
        (fun q => if h : q < (A ++ selWord B (cycSel A B g)).length then
          ((swap X Z * swap X Y)⁻¹ ⟨q, h⟩).val else q) (fun q => q) (cycF A B g p)) = (g⁻¹ ⟨p, hp⟩).val := by
  have hm₁ : g x₁ ≠ x₁ := by rw [h12]; exact fun e => hd12 e.symm
  have hm₂ : g x₂ ≠ x₂ := by rw [h23]; exact fun e => hd23 e.symm
  have hm₃ : g x₃ ≠ x₃ := by rw [h31]; exact hd13
  have hlen : (A ++ selWord B (cycSel A B g)).length = A.length + cycK A B g := by simp
  have hinj : ∀ a b : Fin (A ++ B).length, cycF A B g a = cycF A B g b → a = b :=
    fun a b h => Fin.ext (cycF_inj A B g a b a.isLt b.isLt h)
  have hXY : X ≠ Y := fun e => hd12 (hinj _ _ (by rw [← hX, ← hY, e]))
  have hXZ : X ≠ Z := fun e => hd13 (hinj _ _ (by rw [← hX, ← hZ, e]))
  have hYZ : Y ≠ Z := fun e => hd23 (hinj _ _ (by rw [← hY, ← hZ, e]))
  have hinv : (swap X Z * swap X Y)⁻¹ = swap X Y * swap X Z := by
    rw [mul_inv_rev, swap_inv, swap_inv]
  -- the inverse of the routed three-cycle at a point of `A ++ W`
  have hG : ∀ q (hq : q < A.length + cycK A B g), appendFun (A ++ selWord B (cycSel A B g)).length
      (fun q => if h : q < (A ++ selWord B (cycSel A B g)).length then
        ((swap X Z * swap X Y)⁻¹ ⟨q, h⟩).val else q) (fun q => q) q =
      ((swap X Y * swap X Z) ⟨q, hlen ▸ hq⟩).val := by
    intro q hq
    simp only [appendFun, hlen, hq, ite_true, dite_true, hinv]
  intro p hp
  by_cases hmv : g ⟨p, hp⟩ = ⟨p, hp⟩
  · -- a fixed position
    have hgi : g⁻¹ ⟨p, hp⟩ = ⟨p, hp⟩ := by rw [Perm.inv_eq_iff_eq, hmv]
    rw [hgi]
    by_cases hpn : p < A.length
    · have hne : ∀ (x : Fin (A ++ B).length), g x ≠ x → (⟨p, by rw [hlen]; omega⟩ :
          Fin (A ++ selWord B (cycSel A B g)).length).val ≠ cycF A B g x := by
        intro x hx e
        simp only at e
        by_cases hxn : x.val < A.length
        · rw [cycF_of_lt A B g x hxn] at e
          exact hx (by rw [show x = ⟨p, hp⟩ from Fin.ext e.symm]; exact hmv)
        · have := cycF_lt_of_moved A B g x x.isLt hx
          have h2 : A.length ≤ cycF A B g x := by
            simp only [cycF, appendFun, hxn, ite_false]
            omega
          omega
      rw [cycF_of_lt A B g p hpn, hG p (by omega)]
      have h1 : (⟨p, by rw [hlen]; omega⟩ : Fin (A ++ selWord B (cycSel A B g)).length) ≠ X :=
        fun e => hne x₁ hm₁ (by rw [e, hX])
      have h2 : (⟨p, by rw [hlen]; omega⟩ : Fin (A ++ selWord B (cycSel A B g)).length) ≠ Y :=
        fun e => hne x₂ hm₂ (by rw [e, hY])
      have h3 : (⟨p, by rw [hlen]; omega⟩ : Fin (A ++ selWord B (cycSel A B g)).length) ≠ Z :=
        fun e => hne x₃ hm₃ (by rw [e, hZ])
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h1 h2]
      simp [cycFinv, appendFun, hpn]
    · have hge := cycF_ge_of_fixed A B g p hp (by omega) hmv
      have e : appendFun (A ++ selWord B (cycSel A B g)).length
          (fun q => if h : q < (A ++ selWord B (cycSel A B g)).length then
            ((swap X Z * swap X Y)⁻¹ ⟨q, h⟩).val else q) (fun q => q) (cycF A B g p) = cycF A B g p := by
        simp only [appendFun, hlen, show ¬ cycF A B g p < A.length + cycK A B g by omega, ite_false]
        omega
      rw [e, cycFinv_cycF A B g p hp]
  · -- a moved position
    have hx := hsupp ⟨p, hp⟩ hmv
    have hval : ∀ (W' : Fin (A ++ selWord B (cycSel A B g)).length), W'.val = cycF A B g p →
        ∀ (w : Fin (A ++ B).length) (Wv : Fin (A ++ selWord B (cycSel A B g)).length),
        Wv.val = cycF A B g w → (swap X Y * swap X Z) W' = Wv → g⁻¹ ⟨p, hp⟩ = w →
          cycFinv A B g (appendFun (A ++ selWord B (cycSel A B g)).length
            (fun q => if h : q < (A ++ selWord B (cycSel A B g)).length then
              ((swap X Z * swap X Y)⁻¹ ⟨q, h⟩).val else q) (fun q => q) (cycF A B g p)) = (g⁻¹ ⟨p, hp⟩).val := by
      intro W' hW' w Wv hWv hsw hgw
      have hl := cycF_lt_of_moved A B g p hp hmv
      rw [hG _ hl, show (⟨cycF A B g p, hlen ▸ hl⟩ : Fin (A ++ selWord B (cycSel A B g)).length) = W' from
        Fin.ext hW'.symm, hsw, hWv, cycFinv_cycF A B g w w.isLt, hgw]
    rcases hx with e | e | e
    · refine hval X (by rw [hX, ← e]) x₃ Z hZ ?_ (by rw [e, Perm.inv_eq_iff_eq, h31])
      rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hXZ.symm hYZ.symm]
    · refine hval Y (by rw [hY, ← e]) x₁ X hX ?_ (by rw [e, Perm.inv_eq_iff_eq, h12])
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hXY.symm hYZ, swap_apply_right]
    · refine hval Z (by rw [hZ, ← e]) x₂ Y hY ?_ (by rw [e, Perm.inv_eq_iff_eq, h23])
      rw [Perm.mul_apply, swap_apply_right, swap_apply_left]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
