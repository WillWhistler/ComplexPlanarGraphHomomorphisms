module

public import SymPlGH.Decision.Even.CertMoreSound
public import SymPlGH.Decision.Even.CertGalois
public import SymPlGH.Decision.Branch.CycDenote

/-!
# The Hadamard matrix of the table and the cyclic datum

Theorem 42.1, test 1 (`H_{xy}² = β_x β_y K_{I(x),J(y)}` and `U = H/√q`
unitary), with Lemma 41.2 (the matrix `H_λ = ⊗_i σ_{λ_i}(H)` of the mixed replica, `λ = (1,1,1,3)`) and
Section 42 (for digit exponents `a_i` of a nonzero matrix or field entry, `Z^{(Σ_i λ_i a_i) mod m}` is used,
with **one** `Z` throughout), with Theorem 11.1 (the edge of the cyclic datum is `ζ^{cExp}` with
`ζ = exp(2πi/2^t)`). The certificate carries a `1 × 1` slot `Z` for a primitive `2^t`-th root of unity
(`Z^{2^{t-1}} = -1`, `Z = 1` when `t = 0`) and requires every entry of the Hadamard slot to be the power of `Z`
given by the weighted sum of the edge exponents of the cyclic datum at the four digits of the replica colours
(`hExp`, `zetaIds`, `zeta_of_ids`).

The slot `Z` is then a primitive `2^t`-th root of unity (`ZetaLaws.primitive`), a Galois conjugate of
`ζ = exp(2πi/2^t)`: for every outcome `P` of Theorem 11.1 that the certificate describes there is one embedding
`ι` of the field of the cyclic datum into `ℂ` with `H_{xy} = ι(∏_i C(x_i, y_i)^{λ_i})` at the digits `x_i`, `y_i`
of the replica colours (`exists_embedding_replica`; the powers are combined after `map_pow`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Arithmetic (sortedWeight)

/-- The `i`-th digit of a replica colour in base `n`. -/
def digit (n x i : ℕ) : ℕ := x / n ^ i % n

/-- **The exponent of `ζ` at the entry `(x, y)` of the mixed replica** of the edge `ζ^{cExp}` of order `n`: the
sum of the edge exponents at the four digits weighted by the digit exponents `(1,1,1,3)`, modulo `2^t`. -/
def hExp (t n : ℕ) (cExp : List (List ℕ)) (x y : ℕ) : ℕ :=
  ((List.range 4).map fun i => sortedWeight i * (cExp.getD (digit n x i) []).getD (digit n y i) 0).sum % 2 ^ t

/-- The tokens of `X^e` for a `1 × 1` token expression `X`. -/
def powT (X : List MTok) : ℕ → List MTok
  | 0 => [(1, 1, 0)]
  | e + 1 => bin (powT X e) X 2

/-- `-1` as a `1 × 1` token expression. -/
def negOne : List MTok := [(1, 1, 0), (6, 0, 0)]

/-- **The identities of `ζ` and of the Hadamard matrix**: `Z^{2^{t-1}} = -1` (`Z = 1` for `t = 0`) and
`H_{xy} = Z^{hExp(x, y)}` for the colours of the replica. -/
def zetaIds (t n P H Z : ℕ) (cExp : List (List ℕ)) (u : ℕ → ℕ) : List (List MTok × List MTok) :=
  (if t = 0 then (slotTok Z, [(1, 1, 0)]) else (powT (slotTok Z) (2 ^ (t - 1)), negOne)) ::
  ((List.range P).flatMap fun x => (List.range P).map fun y =>
    (entX u (slotTok H) x y, powT (slotTok Z) (hExp t n cExp x y)))

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ}

/-- If `X` evaluates to a `1 × 1` matrix, every power token `powT X e` evaluates to a `1 × 1`
    matrix holding the `e`-th power. -/
theorem ev_powT {X : List MTok} {F : FM} (hX : Ev (fOps mat) rows cols X (1, 1, F)) :
    ∀ e, ∃ Y : FM, Ev (fOps mat) rows cols (powT X e) (1, 1, Y) ∧ Boxed 1 1 Y ∧ Y 0 0 = F 0 0 ^ e
  | 0 => ⟨fid 1, ev_id 1, boxed_fid 1, by simp [fid]⟩
  | e + 1 => by
    obtain ⟨Y, eY, bY, vY⟩ := ev_powT hX e
    refine ⟨_, Ev.mul eY hX rfl, boxed_fmul _ _ _ _ _, ?_⟩
    simp only [fOps, fmul11, vY, pow_succ]

/-- The token `negOne` evaluates to the `1 × 1` matrix `-1`. -/
theorem ev_negOne : Ev (fOps mat) rows cols negOne (1, 1, fbox 1 1 (-(fid 1))) := fun _ => rfl

/-- **The laws of `ζ` and of the Hadamard matrix.** -/
structure ZetaLaws (t n P : ℕ) (cExp : List (List ℕ)) (z : ℂ) (H : FM) : Prop where
  root : t = 0 → z = 1
  prim : 0 < t → z ^ 2 ^ (t - 1) = -1
  entry : ∀ x y, x < P → y < P → H x y = z ^ hExp t n cExp x y

/-- **The identities of `ζ` give its laws.** -/
theorem zeta_of_ids {t n P H Z : ℕ} {cExp : List (List ℕ)} {u : ℕ → ℕ}
    (hu : ∀ a < P, rows (u a) = P ∧ cols (u a) = 1 ∧ mat (u a) = unitCol P a) (hH : rows H = P ∧ cols H = P)
    (hZ : rows Z = 1 ∧ cols Z = 1)
    (h : ∀ e ∈ zetaIds t n P H Z cExp u, PairAt mat rows cols e) : ZetaLaws t n P cExp (mat Z 0 0) (mat H) := by
  have eZ : Ev (fOps mat) rows cols (slotTok Z) (1, 1, mat Z) := by
    have := ev_slot (o := fOps mat) (rows := rows) (cols := cols) Z
    rwa [hZ.1, hZ.2] at this
  have h0 := h _ List.mem_cons_self
  refine ⟨fun ht => ?_, fun ht => ?_, fun x y hx hy => ?_⟩
  · simp only [ht, ↓reduceIte] at h0
    have := pairAt_eq eZ (ev_id 1) h0
    have e := congrFun (congrFun this 0) 0
    simpa [fbox, fid, fOps] using e
  · simp only [ht.ne', ↓reduceIte] at h0
    obtain ⟨X, eX, bX, vX⟩ := ev_powT eZ (2 ^ (t - 1))
    have := pairAt_eq eX ev_negOne h0
    have e := congrFun (congrFun this 0) 0
    simp only [fbox, zero_lt_one, and_self, ↓reduceIte, Pi.neg_apply, fid] at e
    rw [← vX, e]
  · obtain ⟨X, eX, bX, vX⟩ := ev_powT eZ (hExp t n cExp x y)
    obtain ⟨Y, eY, bY, vY⟩ := ev_entX hu (ev_slotH hH) hx hy
    have hm : (entX u (slotTok H) x y, powT (slotTok Z) (hExp t n cExp x y)) ∈ zetaIds t n P H Z cExp u :=
      List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 hx,
        List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩)
    have := pairAt_eq eY eX (h _ hm)
    rw [fbox_of_boxed bY, fbox_of_boxed bX] at this
    rw [← vY, ← vX, this]

/-- **The slot `Z` is a primitive `2^t`-th root of unity.** -/
theorem ZetaLaws.primitive {t n P : ℕ} {cExp : List (List ℕ)} {z : ℂ} {H : FM} (h : ZetaLaws t n P cExp z H) :
    IsPrimitiveRoot z (2 ^ t) := by
  rcases Nat.eq_zero_or_pos t with ht | ht
  · rw [h.root ht, ht, pow_zero]; exact IsPrimitiveRoot.one
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hk := h.prim ht
    simp only [Nat.add_sub_cancel] at hk
    have ho : orderOf z = 2 ^ (k + 1) := by
      refine orderOf_eq_prime_pow (fun h1 => ?_) ?_
      · rw [hk] at h1; norm_num at h1
      · rw [pow_succ, pow_mul, hk]; norm_num
    rw [← ho]
    exact IsPrimitiveRoot.orderOf z

/-- `ζ = exp(2πi/2^t)` is a primitive `2^t`-th root of unity. -/
theorem zetaTwo_primitive (t : ℕ) : IsPrimitiveRoot (zetaTwo t) (2 ^ t) :=
  Complex.isPrimitiveRoot_exp (2 ^ t) (pow_ne_zero _ two_ne_zero)

section Replica

variable {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- The entry of the edge `C` of the cyclic datum at two labels, in the field of the datum (`0` outside the
labels). -/
def cEntry (P : PrimaryData F B) (a b : ℕ) : P.cyclic.field.K :=
  if h : a < P.n ∧ b < P.n then P.cyclic.embed (P.C ⟨a, h.1⟩ ⟨b, h.2⟩) else 0

/-- **The mixed replica block** of the edge of the cyclic datum: the product of the entries of `C` at the four
digits of the two colours in base `n`, raised to the digit exponents `(1,1,1,3)` (on the roots of unity of the
datum these are the twists `σ_{λ_i}`). -/
def replicaBlock (P : PrimaryData F B) (x y : ℕ) : P.cyclic.field.K :=
  ((List.range 4).map fun i => cEntry P (digit P.n x i) (digit P.n y i) ^ sortedWeight i).prod

/-- A product of powers of `z` is `z` to the sum of the exponents. -/
theorem list_prod_pow_eq {M : Type*} [CommMonoid M] (z : M) (f : ℕ → ℕ) (L : List ℕ) :
    (L.map fun i => z ^ f i).prod = z ^ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]

end Replica

end SymPlGH.Decision.Even.Cert
