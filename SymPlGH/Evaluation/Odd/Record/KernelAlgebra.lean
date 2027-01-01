module

public import SymPlGH.Evaluation.Odd.Record.KernelKoszul

/-!
# The sign of the kernel test

Theorem 15.22 (the parity bits of the wires of the doubled diagram).

The Koszul exponent of the overlap of four copies computing the kernel of two partial overlaps (`kernelRaw`), read in
the order of the positions of the original word with the four copies of each position side by side, differs from the
Koszul exponents of the four partial overlaps by the cross terms of the eight placed states, the bit of the twist and
the cross exponents of the partial overlaps. With the parity functions of the eight parts of the letters (the
covered letters, the free letters and the letters of the window of the two copies of each word, and the covered
letters of the two copies of the covered positions), this difference is a constant determined by the degrees of the
four states (`kernel_sign_const`): the free letters on either side of the window enter only through the parity of
the window, which the homogeneity of the states makes the same on both copies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace KernelSign

open scoped BigOperators

variable (n : ℕ)

local notation "Lo" => lowForm n

/-- The lower form vanishes when its second argument is zero. -/
theorem lowForm_zero_right (a : ℕ → ZMod 2) : lowForm n a 0 = 0 := by
  simp [lowForm]

/-- The regrouping of the cross terms of the kernel test, by bilinearity alone. -/
theorem kernel_regroup (ac fA dc fD b g eB eG : ℕ → ZMod 2) :
    (Lo (ac + fA) b + Lo (ac + fA) g + Lo (ac + fA) (dc + fD) + Lo b g + Lo b (dc + fD) + Lo g (dc + fD)) +
      (Lo ac (b + eB) + Lo ac (g + eG) + Lo ac dc + Lo (b + eB) (g + eG) + Lo (b + eB) dc + Lo (g + eG) dc) +
      (Lo ac fA + Lo b eB + Lo g eG + Lo dc fD) =
    Lo ac (fD + eB + eG + fA) + (Lo (fA + eB + eG) dc + Lo dc fD) + (Lo fA b + Lo b (fD + eG + eB)) +
      (Lo (fA + eB) g + Lo g (fD + eG)) + (Lo fA fD + Lo eB eG) := by
  simp only [lowForm_add_left, lowForm_add_right]
  ring_nf
  reduce_mod_char

/-- The total of `a` is the sum of the totals of its parts on and off a side. -/
theorem tot_split (a : ℕ → ZMod 2) (side : ℕ → Prop) [DecidablePred side] :
    tot n (fun x => if side x then a x else 0) + tot n (fun x => if side x then 0 else a x) = tot n a := by
  unfold tot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- The cross terms of the free letters of the two copies. -/
theorem kernel_free (aw ay dw dy : ℕ → ZMod 2) :
    Lo (aw + ay) (dw + dy) + Lo (dw + ay) (aw + dy) =
      tot n aw * tot n dw + dot n aw dw + Lo (aw + dw) dy + Lo ay (aw + dw) := by
  rw [← lowForm_add_swap n aw dw]
  simp only [lowForm_add_left, lowForm_add_right]
  ring_nf
  reduce_mod_char

/-- **The sign of the kernel test is constant on the support** (Theorem 15.22): the cross terms of the four placed kets
(the tree of the first word, the caps of the second, the caps of the first, the tree of the second) and of the four
placed bras (the caps of the first word, the tree of the second, the tree of the first, the caps of the second), the
diagonal term of the two placed trees among the bras, the bit of the twist of the window, and the cross exponents of
the four partial overlaps add up to a constant of the degrees of the four states. Here `ac, aw, ay` are the parities
of the covered, free and window letters of the first copy of the first word, `dc, dw, dy` those of the first copy
of the second word, `g` and `b` those of the copies of the covered letters of the first and of the second word, and
the free letters lie on the side `side` of the window or on the other side. -/
theorem kernel_sign_const (ac aw ay dc dw dy b g : ℕ → ZMod 2) (side : ℕ → Prop) [DecidablePred side]
    (dCa dCb dTa dTb : ZMod 2)
    (htac : tot n ac = dCa) (htg : tot n g = dCa) (htdc : tot n dc = dCb) (htb : tot n b = dCb)
    (hTa : tot n ac + tot n aw + tot n ay = dTa) (hTa' : tot n g + tot n aw + tot n dy = dTa)
    (hTb : tot n dc + tot n dw + tot n dy = dTb)
    (hd1 : dot n (dw + dy) dc = 0) (hd2 : dot n (aw + ay) b = 0) (hd3 : dot n (aw + dw) g = 0)
    (hc1 : Lo (aw + dw) dy = tot n (fun x => if side x then (aw + dw) x else 0) * tot n dy)
    (hc2 : Lo ay (aw + dw) = tot n ay * tot n (fun x => if side x then 0 else (aw + dw) x)) :
    (Lo (ac + (aw + ay)) b + Lo (ac + (aw + ay)) g + Lo (ac + (aw + ay)) (dc + (dw + dy)) + Lo b g +
        Lo b (dc + (dw + dy)) + Lo g (dc + (dw + dy))) +
      (Lo ac (b + (dw + ay)) + Lo ac (g + (aw + dy)) + Lo ac dc + Lo (b + (dw + ay)) (g + (aw + dy)) +
        Lo (b + (dw + ay)) dc + Lo (g + (aw + dy)) dc) +
      (Lo ac (aw + ay) + Lo b (dw + ay) + Lo g (aw + dy) + Lo dc (dw + dy)) +
      (dot n dw aw + tot n ay) =
    (dCa + dCb) * (dTa + dCa + dTb + dCb) + (dTa + dCa) * (dTb + dCb) := by
  rw [kernel_regroup n ac (aw + ay) dc (dw + dy) b g (dw + ay) (aw + dy)]
  have e1 : (dw + dy) + (dw + ay) + (aw + dy) + (aw + ay) = 0 := by
    funext x; simp only [Pi.add_apply, Pi.zero_apply]; ring_nf; reduce_mod_char
  have e2 : (aw + ay) + (dw + ay) + (aw + dy) = dw + dy := by
    funext x; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  have e3 : (dw + dy) + (aw + dy) + (dw + ay) = aw + ay := by
    funext x; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  have e4 : (aw + ay) + (dw + ay) = aw + dw := by
    funext x; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  have e5 : (dw + dy) + (aw + dy) = aw + dw := by
    funext x; simp only [Pi.add_apply]; ring_nf; reduce_mod_char
  rw [e1, e2, e3, e4, e5, lowForm_zero_right, kernel_free n aw ay dw dy, hc1, hc2,
    lowForm_add_swap, lowForm_add_swap, lowForm_add_swap, hd1, hd2, hd3,
    dot_comm n dw aw, tot_add, tot_add, tot_add, htdc, htb, htg]
  have hη : tot n dy = tot n ay := by
    have := hTa.trans hTa'.symm
    rw [htac, htg] at this
    linear_combination (norm := (ring_nf; reduce_mod_char)) this
  have hT : tot n aw = dTa + dCa + tot n ay := by
    rw [← hTa, htac]; ring_nf; reduce_mod_char
  have hD : tot n dw = dTb + dCb + tot n ay := by
    rw [← hTb, htdc, hη]; ring_nf; reduce_mod_char
  have hs := tot_split n (aw + dw) side
  rw [tot_add, hT, hD] at hs
  rw [hη, hT, hD]
  generalize tot n (fun x => if side x then (aw + dw) x else 0) = s₁ at *
  generalize tot n (fun x => if side x then 0 else (aw + dw) x) = s₂ at *
  generalize tot n ay = η at *
  generalize dot n aw dw = δ at *
  obtain rfl : s₂ = s₁ + (dTa + dCa + η + (dTb + dCb + η)) := by
    rw [← hs]; ring_nf; reduce_mod_char
  clear hs hT hD hη hTa hTa' hTb hc1 hc2 hd1 hd2 hd3 htac htg htdc htb e1 e2 e3 e4 e5
  revert dCa dCb dTa dTb η s₁ δ
  decide

end KernelSign

end SymPlGH.Evaluation.Odd.Record
