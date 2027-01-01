module

public import SymPlGH.Decision.Even.Bound.EvenBound

/-!
# The sharper input bound of the even test

The input bound of the even test (`evenBound`) is read from the counts of the frame at `N = 2^(t+1)` grades, with
the name bound `namesOf w` and a bound of the letters. Here the grades, the names and the letters are bounded by
arbitrary primitive recursive functions of the certificate (`evenBoundAt`, computable by `evenBoundAt_computable`,
and bounding the code of the parts by `encode_parts_le_evenBoundAt`).

The sharper bound of Theorem 42.2: with the period `ℓ = 2^t` of a certificate and `n' = n^4`, the frame has
`h = ℓ/2` grades (one grade when `t = 0`, `hSharp`), the names are bounded by `namesOf w` as before, and every letter
has dimension at most `n'^ℓ` (`letterDimSharp`). The bound `evenBoundSharp` is computable
(`evenBoundSharp_computable`) and bounds the code of the parts of such a frame (`encode_parts_le_evenBoundSharp`).
The period `ℓ` divides twice the number of grades (`two_pow_t_dvd_two_mul_hSharp`), and the number of grades is at
most `2^(t+1)` (`hSharp_le_hOf`). The counts of a frame are monotone in the bounds (`FrameCounts.mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.Decision.Even.Exist SymPlGH.Decision.Even.Cert SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH.Decision.Branch SymPlGH.Decision.Run

/-- **The counts of a frame are monotone in the bank, name and letter bounds.** -/
theorem FrameCounts.mono {F : CertFrame} {d : CycCode} {P B L P' B' L' : ℕ} (FC : FrameCounts F d P B L)
    (hP : P ≤ P') (hB : B ≤ B') (hL : L ≤ L') : FrameCounts F d P' B' L' where
  nN := FC.nN.trans hB
  ndim i hi := (FC.ndim i hi).trans hB
  ldim x hx := (FC.ldim x hx).trans hL
  nC := FC.nC.trans (Nat.mul_le_mul_left 4 hP)
  nL := FC.nL.trans (by omega)
  nP := FC.nP
  nT := FC.nT
  nV := FC.nV
  bm := FC.bm
  pathLen := FC.pathLen
  pathIdx := FC.pathIdx
  nG := FC.nG
  terms := FC.terms

/-! ### The input bound at given bounds of the grades, the names and the letters -/

/-- The bound of the numbers of the frame at a certificate, at bounds `gb` of the grades, `nb` of the names and
`lb` of the dimensions of the letters. -/
def frameBoundAt (gb nb lb : PrimCert → ℕ) (w : PrimCert) : ℕ :=
  frameBound w.n (qOf w) (gb w) (bankOf w) (nb w) (lb w) (fieldPairsOf w)

theorem frameBoundAt_primrec {gb nb lb : PrimCert → ℕ} (hg : Primrec gb) (hn : Primrec nb) (hl : Primrec lb) :
    Primrec (frameBoundAt gb nb lb) :=
  frameBound_primrec n_primrec qOf_primrec hg bankOf_primrec hn hl fieldPairsOf_primrec

/-- **The input bound of the even test at bounds of the grades, the names and the letters**: the largest bound
of the code of the parts over the candidates of Lemma 45.1. -/
def evenBoundAt (gb nb lb : PrimCert → ℕ) (c : SheetCode) : ℕ :=
  overCands (fun w => partsBound (frameBoundAt gb nb lb w)) c

/-- **The input bound at primitive recursive bounds of the grades, the names and the letters is computable.** -/
theorem evenBoundAt_computable {gb nb lb : PrimCert → ℕ} (hg : Primrec gb) (hn : Primrec nb) (hl : Primrec lb) :
    Computable (evenBoundAt gb nb lb) :=
  overCands_computable (partsBound_primrec.comp (frameBoundAt_primrec hg hn hl))

/-- **The code of the parts of the even certificate is at most the input bound at bounds of the grades, the
names and the letters**: at a candidate `w` of Lemma 45.1 with cyclic datum `d`, a well-formed frame at `d` with at
most `gb w` grades and the counts of the construction at the bank bound `bankOf w`, the name bound `nb w` and the
letter bound `lb w`. -/
theorem encode_parts_le_evenBoundAt {gb nb lb : PrimCert → ℕ} {c : SheetCode} {w : PrimCert}
    (hw : w ∈ primCands c) {d : CycCode} (hd : cycOf c w = some d) {F : CertFrame} (FO : F.FrameOK d)
    (hN : F.N ≤ gb w) (FC : FrameCounts F d (bankOf w) (nb w) (lb w)) :
    Encodable.encode F.parts ≤ evenBoundAt gb nb lb c := by
  have hd' : cycData w.couponExponent w.period w.t w.n w.cExp w.moments = d := Option.some.inj hd
  have hq₀ : F.q₀ = w.n := by rw [← FO.labels, ← hd']; rfl
  have hq : F.q = qOf w := by rw [← FO.replica, hq₀]; rfl
  have hS := frameSize_of_counts FO FC hq₀.le hq.le hN (shorePairs_le hd)
  exact (hS.encode_parts_le FO).trans (le_overCands (fun w => partsBound (frameBoundAt gb nb lb w)) hw)

/-- **The input bound of the even test is the input bound at `2^(t+1)` grades and the name bound `namesOf w`.** -/
theorem evenBound_eq_evenBoundAt (lb : PrimCert → ℕ) : evenBound lb = evenBoundAt hOf namesOf lb := rfl

/-! ### The sharper bound -/

/-- **The number of grades of the sharper certificate**: half the period `ℓ = 2^t`, and one grade at `t = 0`. -/
def hSharp (w : PrimCert) : ℕ := max 1 (2 ^ w.t / 2)

/-- **The bound `n'^ℓ` of the dimensions of the letters**, with `n' = n^4` and the period `ℓ = 2^t`. -/
def letterDimSharp (w : PrimCert) : ℕ := qOf w ^ 2 ^ w.t

theorem hSharp_primrec : Primrec hSharp :=
  Primrec.nat_max.comp (Primrec.const 1)
    (Primrec.nat_div.comp (pow_primrec.comp (Primrec.const 2) t_primrec) (Primrec.const 2))

theorem letterDimSharp_primrec : Primrec letterDimSharp :=
  pow_primrec.comp qOf_primrec (pow_primrec.comp (Primrec.const 2) t_primrec)

theorem hSharp_pos (w : PrimCert) : 0 < hSharp w := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

/-- **The sharper certificate has half as many grades as the period**, for `t ≥ 1`. -/
theorem two_mul_hSharp {w : PrimCert} (ht : 1 ≤ w.t) : 2 * hSharp w = 2 ^ w.t := by
  obtain ⟨s, hs⟩ : ∃ s, w.t = s + 1 := ⟨w.t - 1, by omega⟩
  have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  unfold hSharp
  rw [hs, pow_succ, Nat.mul_div_cancel _ two_pos, max_eq_right h1, mul_comm]

/-- **The period divides twice the number of grades of the sharper certificate.** -/
theorem two_pow_t_dvd_two_mul_hSharp (w : PrimCert) : 2 ^ w.t ∣ 2 * hSharp w := by
  rcases Nat.eq_zero_or_pos w.t with h0 | hpos
  · rw [h0, pow_zero]; exact one_dvd _
  · rw [two_mul_hSharp hpos]

/-- **The sharper certificate has at most `2^(t+1)` grades.** -/
theorem hSharp_le_hOf (w : PrimCert) : hSharp w ≤ hOf w := by
  unfold hSharp hOf
  have h1 : 1 ≤ 2 ^ w.t := Nat.one_le_two_pow
  have h2 : 2 ^ w.t ≤ 2 ^ (w.t + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ _)
  refine max_le (h1.trans h2) ((Nat.div_le_self _ _).trans h2)

/-- **The sharper input bound of the even test** (Theorem 42.2): the input bound at `ℓ/2` grades, the name bound
`namesOf w` and letters of dimension at most `n'^ℓ`. -/
def evenBoundSharp : SheetCode → ℕ := evenBoundAt hSharp namesOf letterDimSharp

/-- **The sharper input bound of the even test is computable.** -/
theorem evenBoundSharp_computable : Computable evenBoundSharp :=
  evenBoundAt_computable hSharp_primrec namesOf_primrec letterDimSharp_primrec

/-- **The code of the parts of the even certificate is at most the sharper input bound**: at a candidate `w` of
Lemma 45.1 with cyclic datum `d`, a well-formed frame at `d` with `ℓ/2` grades and the counts of the construction
at the bank bound `bankOf w`, the name bound `namesOf w` and the letter bound `n'^ℓ`. -/
theorem encode_parts_le_evenBoundSharp {c : SheetCode} {w : PrimCert} (hw : w ∈ primCands c) {d : CycCode}
    (hd : cycOf c w = some d) {F : CertFrame} (FO : F.FrameOK d) (hN : F.N = hSharp w)
    (FC : FrameCounts F d (bankOf w) (namesOf w) (letterDimSharp w)) :
    Encodable.encode F.parts ≤ evenBoundSharp c :=
  encode_parts_le_evenBoundAt hw hd FO hN.le FC

end SymPlGH.Decision.Even.Bound
