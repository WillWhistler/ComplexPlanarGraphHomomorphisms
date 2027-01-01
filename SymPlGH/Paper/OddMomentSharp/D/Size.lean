module

public import SymPlGH.Paper.OddMomentSharp.D.StableBound
public import SymPlGH.Paper.OddMomentSharp.A.PowOrder
public import SymPlGH.Decision.Branch.PrimProg

/-!
# The size of the certificate of Theorem 43.9

The certificate of a nonzero moment at an odd degree is formed at the integers of Theorem 43.9 read from the code:
one generator, the colour wire, of dimension the order `m = powOrder c` of the power; central letters of dimension
`m²`; no numbering (`k = 1`); the prescribed length `d_G = l_pre = preLen T m` for the period `T = powPeriod c`; and
the count, literal and extension budgets `cnt`, `litN`, `extraN` of the listed data. Its size bound
`ordSizePaperOf cnt litN extraN c` is the norm of the shapes of `pair_shapeDataC_paper` at these integers, with the
stable index bounded by `ϱ + β` (`paperIdx`); it is computable for computable budgets
(`ordSizePaperOf_computable`).

The numbers of Theorem 43.9 that bound the certificate are within `oddMomentShapeBound T m β`, `β` the height of the
tree (`le_oddMomentShapeBound_paper`), and so within the bound at the first empty level `βpaper = β + 1`
(`le_oddMomentShapeBound_βpaper`): the representatives and their lengths, the prescribed length, the exchangeable
letters within `dim exw`, the four remainders other than the unit and their dimensions, `ϱ`, the stable length
`len_(ϱ+β)` and `n_cmp = 3`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Paper.OddMomentSharp

open SymPlGH.Decision.Bounded SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open SymPlGH.Paper.OddMomentBounds

/-! ### The integers -/

/-- **The integers `(n, p, k, d_G, cnt, litN, extraN)` of Theorem 43.9** for the period `T` and the order `m`: one
generator of dimension `m`, no numbering, the prescribed length `l_pre`, and the budgets. -/
def paperInts (T m cnt litN extraN : ℕ) : PairInts := (1, m, 1, preLen T m, cnt, litN, extraN)

/-- **The integers of Theorem 43.9 read from a code**, at the period `powPeriod c` and the order `powOrder c`. -/
def ordIntsPaperOf (cnt litN extraN : SheetCode → ℕ) (c : SheetCode) : PairInts :=
  paperInts (powPeriod c) (powOrder c) (cnt c) (litN c) (extraN c)

/-- **The shape parameters of the certificate of Theorem 43.9**: the index bound of the shapes at the stable index
`ϱ + β`, the literal budget and the extension budget. -/
def paperShapeParams (cnt litN extraN : SheetCode → ℕ) (c : SheetCode) : ShapeParams :=
  ⟨pairBndDimsAt (paperIdx (ordIntsPaperOf cnt litN extraN c).skel) (squareDims (ordIntsPaperOf cnt litN extraN c)),
    litN c, extraN c⟩

/-- **The size bound of the certificate of Theorem 43.9.** -/
def ordSizePaperOf (cnt litN extraN : SheetCode → ℕ) (c : SheetCode) : ℕ :=
  shapeNorm (paperShapeParams cnt litN extraN c)

/-- The size bound is the size bound of `pair_shapeDataC_paper` at the integers of Theorem 43.9. -/
theorem ordSizePaperOf_eq (cnt litN extraN : SheetCode → ℕ) (c : SheetCode) :
    ordSizePaperOf cnt litN extraN c = pairNormAtIdx paperIdx (ordIntsPaperOf cnt litN extraN c) := rfl

/-- At the integers of Theorem 43.9 the stable index is bounded by `ϱ + β`. -/
theorem paperIdx_paperInts {T m : ℕ} (hm : 1 ≤ m) (cnt litN extraN : ℕ) :
    paperIdx (paperInts T m cnt litN extraN).skel = rhoBound m + oddMomentβ T m :=
  paperIdx_eq hm cnt

/-- The dimensions of the certificate of Theorem 43.9: one generator, a generator of dimension `m`, central letters
of dimension `m²`, no numbering, the prescribed length `l_pre`. -/
theorem squareDims_paperInts {T m : ℕ} (hm : 1 ≤ m) (cnt litN extraN : ℕ) :
    squareDims (paperInts T m cnt litN extraN) = (1, m, m * m, 1, preLen T m, cnt, litN, extraN) := by
  have h2 : 1 ≤ m * m := Nat.one_le_iff_ne_zero.2 (by positivity)
  simp only [squareDims, paperInts, max_eq_right hm, max_eq_right h2]

/-! ### Computability -/

section Comp

open SymPlGH.Algorithm

theorem preLen_computable : Computable₂ preLen := by
  have hpow := primrec₂_natPow.to_comp
  have hrep : Computable₂ repCount := by
    unfold repCount
    exact (hpow.comp (Computable.const 3) (Primrec.nat_mul.to_comp.comp
      (SymPlGH.Decision.Branch.totient_computable.comp Computable.fst)
      (hpow.comp Computable.snd (Computable.const 4)))).to₂
  unfold preLen repLen givenLen
  exact (Primrec.nat_mul.to_comp.comp (Computable.const 3) (Primrec.nat_mul.to_comp.comp (Computable.const 5)
    (hpow.comp (Computable.const 2) hrep))).to₂

theorem ordIntsPaperOf_computable {cnt litN extraN : SheetCode → ℕ} (hc : Computable cnt) (hl : Computable litN)
    (he : Computable extraN) : Computable (ordIntsPaperOf cnt litN extraN) :=
  (Computable.const 1).pair (powOrder_computable.pair ((Computable.const 1).pair
    ((preLen_computable.comp powPeriod_computable powOrder_computable).pair (hc.pair (hl.pair he)))))

/-- **The size bound of the certificate of Theorem 43.9 is computable** for computable budgets. -/
theorem ordSizePaperOf_computable {cnt litN extraN : SheetCode → ℕ} (hc : Computable cnt) (hl : Computable litN)
    (he : Computable extraN) : Computable (ordSizePaperOf cnt litN extraN) :=
  ((pairNormAtIdx_computable paperIdx_computable).comp (ordIntsPaperOf_computable hc hl he)).of_eq fun _ => rfl

theorem paperIdx_βpaper_computable : Computable fun c : SheetCode => rhoBound (powOrder c) + βpaper (powPeriod c)
    (powOrder c) :=
  Primrec.nat_add.to_comp.comp (rhoBound_primrec.to_comp.comp powOrder_computable)
    (βpaper_computable (preLen_computable.comp powPeriod_computable powOrder_computable) powOrder_computable)

end Comp

/-! ### The numbers of Theorem 43.9 -/

/-- The prescribed length is at most every length `len_j` with `j ≥ 1`. -/
theorem le_oddMomentLen {p j : ℕ} (hj : 1 ≤ j) : p ≤ oddMomentLen p j :=
  calc p ≤ oddMomentLen p 1 := by rw [oddMomentLen_succ, oddMomentLen_zero]; omega
    _ ≤ oddMomentLen p j := oddMomentLen_mono p hj

theorem one_le_rhoBound {m : ℕ} (hm : 1 ≤ m) : 1 ≤ rhoBound m := by
  unfold rhoBound remCount remDim zDim
  have : 1 ≤ m * (2 * m ^ 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The exchangeable letters at one generator with central letters of dimension `m²` fit the exchangeable wire:
`2 m⁴ ≤ 1 + n_Z + n_Z²`. -/
theorem dDl_one_le_exwDim (m : ℕ) : dDl 1 (m * m) ≤ exwDim m := by
  unfold dDl exwDim zDim
  have h : (2 * m ^ 2) ^ 2 = 4 * (m * m * (m * m)) := by ring
  rw [h]; omega

/-- A remainder at one generator of dimension `m`, central letters of dimension `m²` and no numbering has dimension
at most `m n_Z`. -/
theorem dRm_one_le_remDim {m : ℕ} (hm : 1 ≤ m) : dRm 1 m (m * m) 1 ≤ remDim m := by
  have h := dRm_le_cube (c := 1) (k := 1) le_rfl le_rfl hm
  unfold dRm
  refine h.trans ?_
  unfold remDim zDim
  have : m * (2 * m ^ 2) = 2 * (m * m * m) := by ring
  rw [this]; omega

/-- **The numbers of the certificate of Theorem 43.9 are within the function of the theorem** at the height `β` of
the tree: for the integers `x = (1, m, m², 1, l_pre, …)` of the certificate, the number `n_rep` of representatives
and their length `l_rep`, the prescribed length `l_pre`, the bound `dDl` of the exchangeable letters (within
`dim exw`), the four remainders `L^ε P_S` and the bound `dRm` of their dimensions (within `m n_Z`), the count `ϱ`, the
stable length `len_A` at the index bound `A = ϱ + β` of the shapes, and the letters `n_cmp = 3` of a comparison word
are all at most `oddMomentShapeBound T m β`. -/
theorem le_oddMomentShapeBound_paper {T m : ℕ} (hm : 1 ≤ m) (cnt litN extraN : ℕ) :
    let x := squareDims (paperInts T m cnt litN extraN)
    let A := paperIdx (paperInts T m cnt litN extraN).skel
    let B := oddMomentShapeBound T m (oddMomentβ T m)
    repCount T m ≤ B ∧ repLen T m ≤ B ∧ x.2.2.2.2.1 ≤ B ∧
      dDl x.1 x.2.2.1 ≤ exwDim m ∧ exwDim m ≤ B ∧
      2 ^ x.1 * 2 = remCount ∧ remCount ≤ B ∧
      dRm x.1 x.2.1 x.2.2.1 x.2.2.2.1 ≤ remDim m ∧ remDim m ≤ B ∧
      A = rhoBound m + oddMomentβ T m ∧ rhoBound m ≤ B ∧
      dM x.1 x.2.2.2.2.1 A = oddMomentLen (preLen T m) (rhoBound m + oddMomentβ T m) ∧ dM x.1 x.2.2.2.2.1 A ≤ B ∧
      cmpLen x.1 = cmpWires ∧ cmpWires ≤ B := by
  intro x A B
  have hx : x = (1, m, m * m, 1, preLen T m, cnt, litN, extraN) := squareDims_paperInts hm cnt litN extraN
  have hA : A = rhoBound m + oddMomentβ T m := paperIdx_paperInts hm cnt litN extraN
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := le_oddMomentShapeBound T m (oddMomentβ T m)
  have hlen : dM x.1 x.2.2.2.2.1 A = oddMomentLen (preLen T m) (rhoBound m + oddMomentβ T m) := by
    rw [hx, hA]; exact dM_one _ _
  have hpre : preLen T m ≤ B :=
    (le_oddMomentLen (le_add_right (one_le_rhoBound hm))).trans h7
  rw [hx]
  exact ⟨h1, h2, hpre, dDl_one_le_exwDim m, h3, rfl, h4, dRm_one_le_remDim hm, h5, hA, h6, by rw [← hx]; exact hlen,
    by rw [← hx, hlen]; exact h7, rfl, h8⟩

/-- **The numbers of the certificate of Theorem 43.9 at the first empty level `βpaper` of the tree**: the function
of the theorem at `β` is at most its value at `βpaper = β + 1`. -/
theorem le_oddMomentShapeBound_βpaper (T m : ℕ) :
    oddMomentShapeBound T m (oddMomentβ T m) ≤ oddMomentShapeBound T m (βpaper T m) :=
  oddMomentShapeBound_mono (by rw [βpaper_eq_oddMomentβ_succ]; omega)

/-- **The numbers of the certificate read from a code** on the branch of a nonzero moment at an odd degree: with
`T = powPeriod c` and `m = powOrder c ≥ 1`, the stable index is bounded by `ϱ + β` and the stable length is
`len_(ϱ+β)`, within `oddMomentShapeBound T m βpaper`. -/
theorem ordIntsPaperOf_numbers {cnt litN extraN : SheetCode → ℕ} {c : SheetCode} (hm : 1 ≤ powOrder c) :
    paperIdx (ordIntsPaperOf cnt litN extraN c).skel = rhoBound (powOrder c) + oddMomentβ (powPeriod c) (powOrder c) ∧
      squareDims (ordIntsPaperOf cnt litN extraN c) =
        (1, powOrder c, powOrder c * powOrder c, 1, preLen (powPeriod c) (powOrder c), cnt c, litN c, extraN c) ∧
      oddMomentLen (preLen (powPeriod c) (powOrder c)) (rhoBound (powOrder c) + oddMomentβ (powPeriod c) (powOrder c))
        ≤ oddMomentShapeBound (powPeriod c) (powOrder c) (βpaper (powPeriod c) (powOrder c)) :=
  ⟨paperIdx_paperInts hm _ _ _, squareDims_paperInts hm _ _ _,
    (le_oddMomentShapeBound _ _ _).2.2.2.2.2.2.1.trans (le_oddMomentShapeBound_βpaper _ _)⟩

end SymPlGH.Paper.OddMomentSharp
