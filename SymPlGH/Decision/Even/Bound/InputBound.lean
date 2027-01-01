module

public import SymPlGH.Decision.Branch.PrimCands
public import SymPlGH.Decision.Even.Bound.Params
public import Mathlib.Data.Nat.Totient
public import SymPlGH.Util.SharedFacts

/-!
# The input parameters of the even test

Theorem 42.2, read from a certificate of Lemma 45.1.

At a certificate `w` the cyclic datum has two-power order `n = w.n` and exponent `t = w.t`; its tag period is
`h = 2^(t+1)`, the mixed replica of Lemma 41.2 has four digits (`3 ∤ h`, digit exponents `(1,1,1,3)`) and order
`q = n^4` (`qOf`, `hOf`), the degree of `ℚ(ζ_h)` is `φ(h) = 2^t` (`totient_hOf`), a bank has at most
`P = 3^(2^t q⁴)` currents (`bankOf`), and the names number at most `B_* = nameBound q h P P` (`namesOf`). These are
primitive recursive in the certificate (`qOf_primrec`, …).

A bound read from the certificates is turned into a bound read from the code by the largest value over the
candidates of Theorem 11.1 (`overCands`, computable, `le_overCands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.Decision.Branch SymPlGH.Decision.Run

/-- The tag period `h = 2^(t+1)` of the cyclic datum of a certificate. -/
def hOf (w : PrimCert) : ℕ := 2 ^ (w.t + 1)

/-- The order `q = n^4` of the mixed replica at a certificate (four digits at the dyadic period). -/
def qOf (w : PrimCert) : ℕ := w.n ^ 4

/-- The bank bound `P = 3^(φ(h) q⁴)` at a certificate, `φ(h) = 2^t`. -/
def bankOf (w : PrimCert) : ℕ := 3 ^ (2 ^ w.t * qOf w ^ 4)

/-- The name bound `B_*` at a certificate. -/
def namesOf (w : PrimCert) : ℕ := nameBound (qOf w) (hOf w) (bankOf w) (bankOf w)

/-- **`φ(2^(t+1)) = 2^t`**: the degree of `ℚ(ζ_h)` at the tag period. -/
theorem totient_hOf (w : PrimCert) : Nat.totient (hOf w) = 2 ^ w.t := by
  unfold hOf
  rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _)]
  simp

/-- The function `PrimCert.t` is primitive recursive. -/
theorem t_primrec : Primrec PrimCert.t :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- The function `PrimCert.n` is primitive recursive. -/
theorem n_primrec : Primrec PrimCert.n :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))

/-- The power `a ^ b` of natural numbers is primitive recursive in `a` and `b`. -/
theorem pow_primrec : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h := Primrec.nat_iterate (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 1) (h := fun p y => p.1 * y)
    Primrec.snd (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.to₂.of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

/-- The function `hOf` is primitive recursive. -/
theorem hOf_primrec : Primrec hOf :=
  pow_primrec.comp (Primrec.const 2) (Primrec.succ.comp t_primrec)

/-- The function `qOf` is primitive recursive. -/
theorem qOf_primrec : Primrec qOf :=
  pow_primrec.comp n_primrec (Primrec.const 4)

/-- The function `bankOf` is primitive recursive. -/
theorem bankOf_primrec : Primrec bankOf :=
  pow_primrec.comp (Primrec.const 3) (Primrec.nat_mul.comp (pow_primrec.comp (Primrec.const 2) t_primrec)
    (pow_primrec.comp qOf_primrec (Primrec.const 4)))

/-- The function `Nat.factorial` is primitive recursive. -/
alias factorial_primrec := SymPlGH.Shared.primrec_factorial

/-- The geometric sum `∑ j ≤ q, x ^ j` is primitive recursive in `x` and `q`. -/
theorem geomSum_primrec : Primrec₂ (fun x q : ℕ => ∑ j ∈ Finset.range (q + 1), x ^ j) := by
  have h := Primrec.nat_rec (f := fun _ : ℕ => (1 : ℕ)) (g := fun x (p : ℕ × ℕ) => p.2 + x ^ (p.1 + 1))
    (Primrec.const 1)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (pow_primrec.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))).to₂
  refine h.of_eq fun x q => ?_
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ← ih]

/-- The function `shoreBound` is primitive recursive. -/
theorem shoreBound_primrec : Primrec₂ shoreBound :=
  (Primrec.nat_mul.comp (factorial_primrec.comp Primrec.fst)
    (geomSum_primrec.comp (Primrec.nat_mul.comp Primrec.snd Primrec.fst) Primrec.fst)).to₂.of_eq
    fun _ _ => rfl

/-- The function `namesOf` is primitive recursive. -/
theorem namesOf_primrec : Primrec namesOf := by
  have hq := qOf_primrec
  have hg := pow_primrec.comp (Primrec.const 2) t_primrec
  have hb := bankOf_primrec
  have hk := factorial_primrec.comp hq
  have hs := shoreBound_primrec.comp hq hb
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hg
    (pow_primrec.comp hk (Primrec.const 2))) hq) hs) hs).of_eq fun w => by
      unfold namesOf nameBound hOf
      rw [squareGrades_pow]

/-! ### Bounds over the candidates of Theorem 11.1 -/

/-- **The largest value of a bound over the candidates of Theorem 11.1.** -/
def overCands (G : PrimCert → ℕ) (c : SheetCode) : ℕ := ((primCands c).map G).foldr max 0

/-- Every member of a list of naturals is at most the maximum of the list. -/
theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The value of `G` at every candidate certificate of Theorem 11.1 is at most its maximum `overCands
    G c` over the candidates. -/
theorem le_overCands (G : PrimCert → ℕ) {c : SheetCode} {w : PrimCert} (hw : w ∈ primCands c) :
    G w ≤ overCands G c :=
  le_foldr_max (List.mem_map.2 ⟨w, hw, rfl⟩)

/-- **The largest value over the candidates of a primitive recursive bound is computable.** -/
theorem overCands_computable {G : PrimCert → ℕ} (hG : Primrec G) : Computable (overCands G) := by
  have h : Primrec fun l : List PrimCert => (l.map G).foldr max 0 :=
    Primrec.list_foldr (Primrec.list_map Primrec.id (hG.comp Primrec.snd).to₂) (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact (h.to_comp.comp primCands_computable).of_eq fun c => rfl

end SymPlGH.Decision.Even.Bound
