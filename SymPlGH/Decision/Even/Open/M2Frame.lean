module

public import SymPlGH.Decision.Even.Open.M2Local

/-!
# M2 on the integrand of a state

Lemma 14.8 (the contraction): the single corner of the unmarked degree-two vertex, including all its grafts,
is a fringe when read from its host, and the corner law on `P_i F P_j` leaves one copy of `F` next to the
retained `P_j` and a passage from `i` to `j` on its whole input; the two distinct roots become one and the
interval is now a single graft.

The vertex `z` lies on the shore `sz` and its neighbours `x`, `x'` on the other shore; the corners of `x` and `x'` are
the corners `C` of that shore (`P` when `z` lies on `R`, `Q` when `z` lies on `L`), the corner of `z` the corner `C'`
of the shore `sz` (both shore versions of the checks, Section 42; the exchanged cases use the corner law with `Q`,
Lemma 14.6).

`m2_pointwise`: at fixed colours of the other names and fixed indices of the old legs, the sum over the colours of
the corner names `nx` (the corner `C_x` of the neighbour `x`) and `nz` (the corner `C'_z` of the vertex `z`) of the
old integrand equals the sum over the indices of the new legs of the new integrand, when the two integrands have the
forms of the move:

* old: the root tree `Tx` at the colour of `C_x`, the root tree `Tz` at the colour of `C'_z`, the host trace
  `Tr(A C_x F_b C'_z F_c C_j B)`, and a rest;
* new: the strip of the strand of `x` through the word of the interval `F = F_b j_{sz}(Tz) F_c` from the colour `j` to
  `Tx`, the indicator joining the new legs, the host trace `Tr(A F' C_j B)` with the renamed interval `F'`, and the
  same rest.

With `sumVars_surgery` this gives the identity of the values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Matrix
open scoped BigOperators

variable {Kt : OpenKit}

/-- The interval of an M2 move: the fringes of the first edge, the root tree of `z` as a leaf of its shore `sz`, the
fringes of the second edge. -/
def m2Interval (sz : Bool) (Fb Fc : List (Bool × CTree)) (Tz : CTree) : List (Bool × CTree) :=
  Fb ++ [(sz, Tz)] ++ Fc

/-- The fringe matrix of the M2 interval is the first fringe, the strand leaf of the tree and the
    second fringe. -/
theorem fringeMat_m2Interval (sz : Bool) (Fb Fc : List (Bool × CTree)) (Tz : CTree) (κ ℓ : ℕ → ℕ) :
    fringeMat Kt (m2Interval sz Fb Fc Tz) κ ℓ =
      fringeMat Kt Fb κ ℓ * jLeaf Kt.H sz (fun x => Tz.val (Kt.strand sz) x κ ℓ) * fringeMat Kt Fc κ ℓ := by
  simp only [m2Interval, fringeMat, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

/-- **M2 at fixed colours and indices** (Section 14). -/
theorem m2_pointwise (hH : Kt.H.IsHadamard) (hn : (Kt.q : ℂ) ≠ 0) {letters : List ℕ} {ltr : ℕ → Letter}
    (sz : Bool) (Fb Fc : List (Bool × CTree)) (Tz Tx : CTree)
    (hgood : GoodFringes Kt letters (m2Interval sz Fb Fc Tz))
    (hpass : LeavesPass (H := Kt.H) (!sz) Kt.dim (Kt.pass (!sz)) ((m2Interval sz Fb Fc Tz).map (toFringe Kt)))
    (nm : M2Names Kt ltr (m2Interval sz Fb Fc Tz) Tx) (nx nz : ℕ)
    (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (A B : (ℕ → ℕ) → (ℕ → ℕ) → Matrix (Fin Kt.q) (Fin Kt.q) ℂ)
    (Rest : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (jf : (ℕ → ℕ) → Fin Kt.q) (κ ℓ : ℕ → ℕ)
    (hold : ∀ cx cz : Fin Kt.q, I (Function.update (Function.update κ nx cx.val) nz cz.val) ℓ =
      Tx.val (Kt.strand (!sz)) cx.val κ ℓ * Tz.val (Kt.strand sz) cz.val κ ℓ *
        Matrix.trace (A κ ℓ * corner Kt.H (!sz) cx * fringeMat Kt Fb κ ℓ * corner Kt.H sz cz * fringeMat Kt Fc κ ℓ *
          corner Kt.H (!sz) (jf κ) * B κ ℓ) * Rest κ ℓ)
    (hnew : ∀ ℓ', (∀ n, n ∉ nm.yf ++ nm.ys → ℓ' n = ℓ n) →
      I' κ ℓ' =
        (CTree.strip ((m2Interval sz Fb Fc Tz).flatMap fun f => f.2.word (Kt.strand f.1)) nm.ys.reverse
            (intervalLegs (m2Interval sz Fb Fc Tz)) Tx).val (Kt.strand (!sz)) (jf κ).val κ ℓ' *
          joinVal nm.yf nm.ys ℓ' *
          Matrix.trace (A κ ℓ * fringeMat Kt ((m2Interval sz Fb Fc Tz).map fun f =>
            (f.1, f.2.mapLegs (renameTo (intervalLegs (m2Interval sz Fb Fc Tz)) nm.yf))) κ ℓ' *
            corner Kt.H (!sz) (jf κ) * B κ ℓ) *
          Rest κ ℓ)
    (hv : Valid Kt.dim ((m2Interval sz Fb Fc Tz).flatMap fun f => f.2.word (Kt.strand f.1))
      ((intervalLegs (m2Interval sz Fb Fc Tz)).map ℓ)) :
    sumVars (fun _ => Kt.q) [nx, nz] (fun κ₁ => I κ₁ ℓ) κ =
      sumVars (fun n => Kt.dim (ltr n).1) (nm.yf ++ nm.ys) (I' κ) ℓ := by
  -- the new side: the rest moves out
  rw [sumVars_congr_on _ _ _ _ ℓ fun ℓ' hv' => hnew ℓ' fun n hn => hv'.2 n hn, sumVars_mul_right,
    ← trace_M2_named hH hn (!sz) hgood hpass nm (A κ ℓ) (B κ ℓ) (jf κ) κ ℓ hv]
  -- the old side: the two corner sums
  simp only [sumVars]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun cx _ => ?_
  simp only [hold]
  have e : ∀ cz : Fin Kt.q,
      Tx.val (Kt.strand (!sz)) cx.val κ ℓ * Tz.val (Kt.strand sz) cz.val κ ℓ *
          Matrix.trace (A κ ℓ * corner Kt.H (!sz) cx * fringeMat Kt Fb κ ℓ * corner Kt.H sz cz *
            fringeMat Kt Fc κ ℓ * corner Kt.H (!sz) (jf κ) * B κ ℓ) * Rest κ ℓ =
        Tx.val (Kt.strand (!sz)) cx.val κ ℓ * Rest κ ℓ *
          (Tz.val (Kt.strand sz) cz.val κ ℓ *
            Matrix.trace ((A κ ℓ * corner Kt.H (!sz) cx * fringeMat Kt Fb κ ℓ) * corner Kt.H sz cz *
              (fringeMat Kt Fc κ ℓ * corner Kt.H (!sz) (jf κ) * B κ ℓ))) := by
    intro cz
    simp only [Matrix.mul_assoc]
    ring
  simp only [e, ← Finset.mul_sum]
  rw [trace_jLeaf (H := Kt.H) sz (fun x => Tz.val (Kt.strand sz) x κ ℓ) _ _, fringeMat_m2Interval]
  simp only [Matrix.mul_assoc]
  ring

end SymPlGH.Decision.Even.Open
