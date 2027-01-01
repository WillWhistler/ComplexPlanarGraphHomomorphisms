module

public import SymPlGH.Decision.Compile.Bal.RowsSpec
public import SymPlGH.Decision.Branch.CycCode
public import Mathlib.Data.Nat.Totient
public import SymPlGH.Decision.Rational

/-!
# The coordinate pairs and the table bounds of the odd cyclic branch

Section 44: the two carrier letters are `V = V_{L,1}` and `V^∨ = V_{L,-1}`. Each original letter is
encoded in `V^k` by `ι_{L,u} e_x = e_x^{⊗k}` (`k ≡ u mod h`), and the test is made only
at `V_{L,0} V_{L,0}`, encoded by `2h` copies of `V`, with the replica of four digits of Lemma 41.2, used even on the
odd-tag branch. The periods and charge alphabets do not shrink,
and Theorem 44.4 bounds the table.

* `oddPlaces`, `oddPairs`: the coordinate pairs of the linear tests `L_{x,y}` on the encoded word `V^{2h}` in a
  replica of degree `h + 2` of identical copies. The assignment `(x₁, x₂)` of `V_{L,0} V_{L,0}` is
  encoded by `x₁` on the first `h` letters and `x₂` on the last `h` (`ι_{L,0} e_x = e_x^{⊗h}`); on every
  letter the replica places are `(x^{h+1}, y)` or `(x, y^{h+1})`.
* The tested word of the row form is the two literal letters `V_{L,0} V_{L,0}` of size `n^4`, each
  with the encoding `ι_{L,0}` as its encoding slot (as `X` on the ordinary branch, Theorem 43.4); its decoded
  coordinates are those of `V_{L,0} V_{L,0}`, and its coordinate pairs are `mixedPairs n 3`, the head tuple
  `(x, x, x, y)` and the tail tuple `(y, y, y, x)` of the four digits (Lemma 41.2).
* `cycPeriod`: the cyclic period `h = 2^{t+1}` of the datum of Theorem 11.1 (its tag period).
* `oddTable*`: the integers of Theorem 44.4 as functions of the order `q_in` of the core, the period `h` and
  the maximal encoded leaf length `w`: `q = q_in^4`, the order of the replicated core, `k = q^{2q}`, `p = (kq)^3`,
  `t = k p^2`, `n = (q!)^2 2^k 3^{4 q φ(h) t^2}`, `u = 2^n w`.
-/

@[expose] public section

namespace SymPlGH.Decision.Compile.Bal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch

/-! ### The integers of Theorem 44.4 -/

/-- `q!` as a fold. -/
def factF (q : ℕ) : ℕ := (List.range q).foldl (fun acc i => acc * (i + 1)) 1

/-- Euler's function as a count. -/
def phiC (h : ℕ) : ℕ := ((List.range h).filter fun k => Nat.gcd k h = 1).length

/-- `q = q_in^4`, the order of the replicated Hadamard matrix at the four digits of the sorted data (Lemma 41.2),
at every period `h`. -/
def oddTableQ (qin _h : ℕ) : ℕ := qin ^ 4
/-- `k = q^{2q}`. -/
def oddTableK (q : ℕ) : ℕ := q ^ (2 * q)
/-- `p = (kq)^3`. -/
def oddTableP (q : ℕ) : ℕ := (oddTableK q * q) ^ 3
/-- `t = k p^2`. -/
def oddTableT (q : ℕ) : ℕ := oddTableK q * oddTableP q ^ 2
/-- `n = (q!)^2 2^k 3^{4 q φ(h) t^2}`, the number of tuples of Theorem 44.4. -/
def oddTableN (q h : ℕ) : ℕ := factF q ^ 2 * 2 ^ oddTableK q * 3 ^ (4 * q * phiC h * oddTableT q ^ 2)
/-- `u = 2^n w`, the bound of the representative lengths of Theorem 44.4. -/
def oddTableU (q h w : ℕ) : ℕ := 2 ^ oddTableN q h * w

/-- The function `factF` is the factorial. -/
theorem factF_eq (q : ℕ) : factF q = q.factorial := by
  unfold factF
  induction q with
  | zero => rfl
  | succ q ih => rw [List.range_succ, List.foldl_append, ih]; simp [Nat.factorial_succ, mul_comm]

/-- The function `phiC` is Euler's totient. -/
theorem phiC_eq (h : ℕ) : phiC h = h.totient := by
  rw [Nat.totient, phiC, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_range, Nat.Coprime]
  rw [Nat.gcd_comm]

/-! ### Computability -/

/-- The coordinate of a letter: the first component on the first `h` letters, the second after. -/
def oddCoord (a h x j : ℕ) : ℕ := if j < h then x / a else x % a

/-- The function `factF` is primitive recursive. -/
theorem factF_primrec : Primrec factF :=
  (Primrec.list_foldl (Primrec.list_range) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq
    fun _ => rfl

/-- The function `phiC` is primitive recursive. -/
theorem phiC_primrec : Primrec phiC := by
  have hp : PrimrecPred fun z : ℕ × ℕ => Nat.gcd z.2 z.1 = 1 :=
    Primrec.eq.comp (SymPlGH.Decision.natGcd_primrec.comp Primrec.snd Primrec.fst) (Primrec.const 1)
  have hg : Primrec₂ fun (h k : ℕ) => if Nat.gcd k h = 1 then some k else none :=
    Primrec.ite hp (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  refine (Primrec.list_length.comp (Primrec.listFilterMap Primrec.list_range hg)).of_eq fun h => ?_
  unfold phiC
  congr 1
  induction (List.range h) with
  | nil => rfl
  | cons k L ih =>
    by_cases hk : Nat.gcd k h = 1 <;> simp [hk, ih]

/-- The function `oddTableK` is primitive recursive. -/
theorem oddTableK_primrec : Primrec oddTableK :=
  Primrec.nat_pow.comp Primrec.id (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

/-- The function `oddTableP` is primitive recursive. -/
theorem oddTableP_primrec : Primrec oddTableP :=
  Primrec.nat_pow.comp (Primrec.nat_mul.comp oddTableK_primrec Primrec.id) (Primrec.const 3)

/-- The function `oddTableT` is primitive recursive. -/
theorem oddTableT_primrec : Primrec oddTableT :=
  Primrec.nat_mul.comp oddTableK_primrec (Primrec.nat_pow.comp oddTableP_primrec (Primrec.const 2))

/-- The function `oddTableN` is primitive recursive. -/
theorem oddTableN_primrec : Primrec₂ oddTableN := by
  have q : Primrec fun x : ℕ × ℕ => x.1 := Primrec.fst
  have h : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_pow.comp (factF_primrec.comp q) (Primrec.const 2))
      (Primrec.nat_pow.comp (Primrec.const 2) (oddTableK_primrec.comp q)))
    (Primrec.nat_pow.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) q) (phiC_primrec.comp h))
      (Primrec.nat_pow.comp (oddTableT_primrec.comp q) (Primrec.const 2))))

/-- **The bound `u` of Theorem 44.4 is computable** from `(q, h, w)`. -/
theorem oddTableU_primrec : Primrec fun x : ℕ × ℕ × ℕ => oddTableU x.1 x.2.1 x.2.2 :=
  Primrec.nat_mul.comp (Primrec.nat_pow.comp (Primrec.const 2)
    (oddTableN_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp Primrec.snd)

end SymPlGH.Decision.Compile.Bal
