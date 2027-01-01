module

public import SymPlGH.Paper.Example.TwinSum
public import SymPlGH.Paper.RealHadamard.PaleyMatrix

@[expose] public section

attribute [local simp] Function.swap

noncomputable section

/-!
# Real Hadamard cores: two examples and the group condition

Two real Hadamard matrices for the appendix on real Hadamard cores on even graphs:

* the twist of order sixteen, indexed on each shore by two pairs of bits,
  `H((i,x),(j,y)) = (-1)^(i·y + x·j + Q(x) Q(y))` with `Q(x) = x₁ x₂` over `𝔽₂`;
* the Paley matrix `paley` of order twelve, built from the quadratic residues
  `{1, 3, 4, 5, 9}` of `𝔽₁₁`, with a distinguished all-ones row and column.

Both are real Hadamard, and both fail the group condition of Goldberg, Grohe,
Jerrum and Thurley (sets of entrywise row products independent of the row): the
twist through its row `(0,01)`, the Paley matrix because a Hadamard matrix
satisfying the condition has order a power of two. Finally, for any matrix `H`
summing the twin bits of the twinned double gives
`Z_{M(H)}(G) = 2^|V| Z_{M_H,I,0}(G)`, with `M_H` the bipartisation of `H` and
`Z_{A,D,O}` the parity-distinguishing partition function. With the
`#P`-hardness of `Z_{M_H,I,0}` for Hadamard `H` failing the group condition,
which is a cited result, this makes both twinned doubles `#P`-hard on
unrestricted graphs (Section 49).
-/

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example

/-! ## The group condition -/

section GroupCondition

variable {q : ℕ}

/-- The set `G(H, l) = {± H_{i*} ∘ H_{l*} : i}` of entrywise products of the
rows of `H` with the row `l`, with both signs. -/
def rowProducts (H : Matrix (Fin q) (Fin q) ℤ) (l : Fin q) : Set (Fin q → ℤ) :=
  {v | ∃ i, v = (fun c => H i c * H l c) ∨ v = (fun c => -(H i c * H l c))}

/-- The group condition of Goldberg, Grohe, Jerrum and Thurley: the sets of
entrywise row products `G(H, l)` do not depend on the row `l`, and likewise for
`Hᵀ`. -/
def GroupCondition (H : Matrix (Fin q) (Fin q) ℤ) : Prop :=
  (∀ l l', rowProducts H l = rowProducts H l') ∧
    ∀ l l', rowProducts H.transpose l = rowProducts H.transpose l'

/-- The units of `ℤ` given by the entries of a sign matrix. -/
def rowUnit (H : Matrix (Fin q) (Fin q) ℤ) (i : Fin q) : Fin q → ℤˣ := fun c =>
  if H i c = 1 then 1 else -1

theorem rowUnit_val {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) (i c : Fin q) :
    ((rowUnit H i c : ℤˣ) : ℤ) = H i c := by
  unfold rowUnit
  split_ifs with h
  · exact h.symm
  · rcases hH.entry i c with h' | h'
    · exact absurd h' h
    · simp [h']

/-- Row products of a real Hadamard matrix have entries `±1`. -/
theorem rowProducts_entry {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    {l : Fin q} {v : Fin q → ℤ} (hv : v ∈ rowProducts H l) (c : Fin q) :
    v c = 1 ∨ v c = -1 := by
  obtain ⟨i, rfl | rfl⟩ := hv <;>
    rcases hH.entry i c with h1 | h1 <;> rcases hH.entry l c with h2 | h2 <;>
    simp [h1, h2]

/-- The group `G(H, l)` inside `(ℤˣ)^q`, for a row `l` at which the sets of
row products agree with every other row. -/
def rowProductGroup {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H) (l : Fin q)
    (hgc : ∀ l', rowProducts H l = rowProducts H l') : Subgroup (Fin q → ℤˣ) where
  carrier := {g | (fun c => ((g c : ℤˣ) : ℤ)) ∈ rowProducts H l}
  one_mem' := ⟨l, Or.inl (funext fun c => by simp [hH.mul_self l c])⟩
  mul_mem' := by
    intro g h hg hh
    obtain ⟨i, hi⟩ := hg
    have hh' : (fun c => ((h c : ℤˣ) : ℤ)) ∈ rowProducts H i := hgc i ▸ hh
    obtain ⟨k, hk⟩ := hh'
    have key : ∀ c, H k c * H i c * (H i c * H l c) = H k c * H l c := fun c => by
      have := hH.mul_self i c
      linear_combination (H k c * H l c) * this
    refine ⟨k, ?_⟩
    simp only [Pi.mul_apply, Units.val_mul]
    rcases hi with hi | hi <;> rcases hk with hk | hk
    · left; funext c; rw [← key c, congrFun hi c, congrFun hk c]; ring
    · right; funext c; rw [← key c, congrFun hi c, congrFun hk c]; ring
    · right; funext c; rw [← key c, congrFun hi c, congrFun hk c]; ring
    · left; funext c; rw [← key c, congrFun hi c, congrFun hk c]; ring
  inv_mem' := by
    intro g hg
    have : g⁻¹ = g := by
      funext c
      simp only [Pi.inv_apply]
      exact Int.units_inv_eq_self (g c)
    rw [this]
    exact hg

/-- For `q > 0`, the signed rows `(s, i) ↦ ± H_{i*} ∘ H_{l*}` are distinct. -/
theorem signedProduct_injective {H : Matrix (Fin q) (Fin q) ℤ} (hH : IsRealHadamard H)
    (l : Fin q) :
    Function.Injective fun p : Bool × Fin q =>
      fun c => (if p.1 then -1 else 1) * (H p.2 c * H l c) := by
  rintro ⟨s, i⟩ ⟨t, k⟩ h
  have hc : ∀ c, (if s then (-1 : ℤ) else 1) * H i c = (if t then -1 else 1) * H k c := by
    intro c
    have h1 := congrFun h c
    have h2 := hH.mul_self l c
    simp only at h1
    linear_combination (H l c) * h1 -
      ((if s then (-1 : ℤ) else 1) * H i c - (if t then (-1 : ℤ) else 1) * H k c) * h2
  have hrow := hH.sum_row i k
  have hsum : ∑ c, H i c * H k c =
      (if s then (-1 : ℤ) else 1) * (if t then -1 else 1) * q := by
    have : ∀ c, H i c * H k c = (if s then (-1 : ℤ) else 1) * (if t then -1 else 1) := by
      intro c
      have e := hc c
      have hs2 : (if s then (-1 : ℤ) else 1) * (if s then -1 else 1) = 1 := by
        cases s <;> simp
      have hk2 := hH.mul_self k c
      linear_combination ((if s then (-1 : ℤ) else 1) * H k c) * e +
        ((if s then (-1 : ℤ) else 1) * (if t then (-1 : ℤ) else 1)) * hk2 - (H i c * H k c) * hs2
    rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hq : 0 < q := Fin.pos i
  have hik : i = k := by
    by_contra hne
    rw [hrow] at hsum
    simp only [hne, ↓reduceIte] at hsum
    have : ((if s then (-1 : ℤ) else 1) * (if t then -1 else 1)) * q ≠ 0 := by
      apply mul_ne_zero
      · cases s <;> cases t <;> simp
      · exact_mod_cast hq.ne'
    exact this hsum.symm
  subst hik
  have e := hc i
  have hne : H i i ≠ 0 := by rcases hH.entry i i with h' | h' <;> simp [h']
  have hst : (if s then (-1 : ℤ) else 1) = if t then -1 else 1 := mul_right_cancel₀ hne e
  have : s = t := by cases s <;> cases t <;> simp_all
  rw [this]

/-- A real Hadamard matrix satisfying the row half of the group condition has
order a power of two: the row products `G(H, l)` form a group of exponent two
with `2q` elements (Goldberg, Grohe, Jerrum and Thurley, Lemma 2.1). -/
theorem exists_pow_two_of_rowProducts {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hq : 0 < q) (hgc : ∀ l l', rowProducts H l = rowProducts H l') :
    ∃ n, q = 2 ^ n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let l : Fin q := ⟨0, hq⟩
  let K := rowProductGroup hH l (hgc l)
  have hp : IsPGroup 2 K := by
    intro g
    refine ⟨1, Subtype.ext (funext fun c => ?_)⟩
    simp only [pow_one, Subgroup.coe_pow, Pi.pow_apply, Subgroup.coe_one, Pi.one_apply]
    exact Int.units_sq (g.1 c)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hp
  -- the group has `2q` elements
  let f : Bool × Fin q → K := fun p =>
    ⟨fun c => (if p.1 then -1 else 1) * (rowUnit H p.2 c * rowUnit H l c), by
      refine ⟨p.2, ?_⟩
      rcases p with ⟨_ | _, i⟩ <;> simp [rowUnit_val hH]⟩
  have hval : ∀ p c, (((f p).1 c : ℤˣ) : ℤ) = (if p.1 then -1 else 1) * (H p.2 c * H l c) := by
    rintro ⟨_ | _, i⟩ c <;> simp [f, rowUnit_val hH]
  have hinj : Function.Injective f := by
    intro p p' h
    apply signedProduct_injective hH l
    funext c
    show (if p.1 then -1 else 1) * (H p.2 c * H l c) = (if p'.1 then -1 else 1) * (H p'.2 c * H l c)
    rw [← hval, ← hval, h]
  have hsurj : Function.Surjective f := by
    rintro ⟨g, ⟨i, hi⟩⟩
    rcases hi with hi | hi
    · refine ⟨(false, i), Subtype.ext (funext fun c => Units.ext ?_)⟩
      rw [hval]; simpa using (congrFun hi c).symm
    · refine ⟨(true, i), Subtype.ext (funext fun c => Units.ext ?_)⟩
      rw [hval]; simpa using (congrFun hi c).symm
  have hcard : Nat.card K = 2 * q := by
    rw [← Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hn
  rcases n with _ | n
  · omega
  · exact ⟨n, by rw [pow_succ] at hn; omega⟩

/-- A real Hadamard matrix of positive order satisfying the group condition has
order a power of two (Goldberg, Grohe, Jerrum and Thurley, Lemma 2.1). -/
theorem exists_pow_two_of_groupCondition {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) (hq : 0 < q) (hgc : GroupCondition H) : ∃ n, q = 2 ^ n :=
  exists_pow_two_of_rowProducts hH hq hgc.1

end GroupCondition

/-! ## The twist of order sixteen -/

/-- A pair of bits, a point of `𝔽₂²`. -/
abbrev Bits := Bool × Bool

/-- The dot product `a · b` over `𝔽₂`. -/
def bitsDot (a b : Bits) : Bool := (a.1 && b.1) ^^ (a.2 && b.2)

/-- The quadratic form `Q(x) = x₁ x₂` over `𝔽₂`. -/
def bitsQ (x : Bits) : Bool := x.1 && x.2

/-- The exponent `i·y + x·j + Q(x) Q(y)` of the twist. -/
def twistPhase (i x j y : Bits) : Bool := bitsDot i y ^^ bitsDot x j ^^ (bitsQ x && bitsQ y)

/-- The index of `(i, x)` among the sixteen rows: `i` gives the high bits. -/
def twistIndex (i x : Bits) : Fin 16 :=
  ⟨8 * i.1.toNat + 4 * i.2.toNat + 2 * x.1.toNat + x.2.toNat, by
    rcases i with ⟨_ | _, _ | _⟩ <;> rcases x with ⟨_ | _, _ | _⟩ <;> simp⟩

/-- The frequency part `i` of the index `r = (i, x)`. -/
def twistFreq (r : Fin 16) : Bits := (r.val.testBit 3, r.val.testBit 2)

/-- The label part `x` of the index `r = (i, x)`. -/
def twistLabel (r : Fin 16) : Bits := (r.val.testBit 1, r.val.testBit 0)

/-- The twist of order sixteen, `H((i,x),(j,y)) = (-1)^(i·y + x·j + Q(x) Q(y))`. -/
def twist16 : Matrix (Fin 16) (Fin 16) ℤ := fun r c =>
  if twistPhase (twistFreq r) (twistLabel r) (twistFreq c) (twistLabel c) then -1 else 1

theorem twistFreq_twistIndex (i x : Bits) : twistFreq (twistIndex i x) = i := by
  revert i x; decide

theorem twistLabel_twistIndex (i x : Bits) : twistLabel (twistIndex i x) = x := by
  revert i x; decide

theorem twistIndex_surjective (r : Fin 16) : twistIndex (twistFreq r) (twistLabel r) = r := by
  revert r; decide

theorem twist16_twistIndex (i x j y : Bits) :
    twist16 (twistIndex i x) (twistIndex j y) = if twistPhase i x j y then -1 else 1 := by
  simp only [twist16, twistFreq_twistIndex, twistLabel_twistIndex]

/-- The row and the column of index `(0, 0)` of the twist are all ones. -/
theorem twist16_zero (r : Fin 16) :
    twist16 (twistIndex (false, false) (false, false)) r = 1 ∧
      twist16 r (twistIndex (false, false) (false, false)) = 1 := by
  revert r; decide

/-- The twist of order sixteen is a real Hadamard matrix. -/
theorem isRealHadamard_twist16 : IsRealHadamard twist16 where
  entry a b := by unfold twist16; split <;> simp
  mul_transpose := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply]
    revert a b
    decide

/-- The product of the rows `(0,10)` and `(0,01)` of the twist, the function
`(j, y) ↦ (-1)^(j₁ + j₂)`, lies in `G(H, (0,01))` but is not `±` a row of the
twist: so `G(H, (0,01)) ≠ G(H, (0,00))`, the latter being `±` the rows. -/
theorem twist16_rowProduct_not_mem :
    (fun c => twist16 (twistIndex (false, false) (true, false)) c *
        twist16 (twistIndex (false, false) (false, true)) c) ∈
      rowProducts twist16 (twistIndex (false, false) (false, true)) ∧
    (fun c => twist16 (twistIndex (false, false) (true, false)) c *
        twist16 (twistIndex (false, false) (false, true)) c) ∉
      rowProducts twist16 (twistIndex (false, false) (false, false)) := by
  refine ⟨⟨_, Or.inl rfl⟩, ?_⟩
  rintro ⟨i, h | h⟩ <;> revert i h <;> decide

/-- The twist of order sixteen fails the group condition. -/
theorem not_groupCondition_twist16 : ¬ GroupCondition twist16 := fun h =>
  twist16_rowProduct_not_mem.2
    (h.1 (twistIndex (false, false) (false, true)) (twistIndex (false, false) (false, false)) ▸
      twist16_rowProduct_not_mem.1)

/-! ## The Paley matrix of order twelve -/

/-- The Paley matrix of order twelve fails the group condition, since `12` is
not a power of two. -/
theorem not_groupCondition_paley : ¬ GroupCondition paley := by
  intro h
  obtain ⟨n, hn⟩ := exists_pow_two_of_groupCondition paley_isRealHadamard (by norm_num) h
  have h4 : n < 4 := by
    by_contra h4
    have : 2 ^ 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases n <;> norm_num at hn

/-! ## Summing the twin bits: the parity-distinguishing partition function -/

section Parity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {q : ℕ}

/-- The bipartisation `M_H = [[0, H], [Hᵀ, 0]]` of a matrix `H`: colours are a
shore and an index, with the index on the shore `false` read first. -/
def bipartisation (H : Matrix (Fin q) (Fin q) ℤ) :
    Matrix (Bool × Fin q) (Bool × Fin q) ℤ := fun x y =>
  if x.1 = y.1 then 0 else if x.1 = false then H x.2 y.2 else H y.2 x.2

/-- The parity-distinguishing partition function of Goldberg, Grohe, Jerrum and
Thurley: `Z_{A,D,O}(G) = ∑_σ ∏_e A(σ(src e), σ(dst e)) ∏_v w_v(σ v)` with
`w_v = D` at a vertex of even degree and `w_v = O` at odd degree, the diagonal
matrices `D`, `O` given by their diagonals. -/
def parityPartitionFunction {C R : Type} [Fintype C] [CommRing R] (G : MultiGraph V E)
    (A : Matrix C C R) (D O : C → R) : R :=
  ∑ σ : V → C, (∏ e, A (σ (G.src e)) (σ (G.dst e))) *
    ∏ v, if Even (degree G v) then D (σ v) else O (σ v)

/-- `Z_{A,I,0}(G)` is `Z_A(G)` when every degree is even and `0` otherwise. -/
theorem parityPartitionFunction_one_zero {C R : Type} [Fintype C] [CommRing R]
    (G : MultiGraph V E) (A : Matrix C C R) :
    parityPartitionFunction G A 1 0 =
      if ∀ v, Even (degree G v) then partitionFunction G A else 0 := by
  unfold parityPartitionFunction partitionFunction
  split_ifs with h
  · refine Finset.sum_congr rfl fun σ _ => ?_
    have hw : (∏ v, if Even (degree G v) then (1 : C → R) (σ v) else (0 : C → R) (σ v)) = 1 :=
      Finset.prod_eq_one fun v _ => by simp [h v]
    rw [hw, mul_one]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hw : (∏ v, if Even (degree G v) then (1 : C → R) (σ v) else (0 : C → R) (σ v)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])
    rw [hw, mul_zero]

/-- The colourings of `M_H` split into shores and indices. -/
def shoreSplit (V : Type) (q : ℕ) : (V → Bool × Fin q) ≃ (V → Bool) × (V → Fin q) :=
  Equiv.arrowProdEquivProdArrow V (fun _ => Bool) (fun _ => Fin q)

/-- `Z_{M_H}(G)` is the sum over proper shore assignments of the sum over indices
of `∏_e H(a_left, a_right)`. -/
theorem partitionFunction_bipartisation (G : MultiGraph V E) (H : Matrix (Fin q) (Fin q) ℤ) :
    partitionFunction G (bipartisation H) =
      ∑ side : V → Bool, if G.ProperSide side then sidedValue G H side else 0 := by
  rw [partitionFunction, Fintype.sum_equiv (shoreSplit V q)
    (fun σ => ∏ e, bipartisation H (σ (G.src e)) (σ (G.dst e)))
    (fun t => ∏ e, bipartisation H (t.1 (G.src e), t.2 (G.src e))
      (t.1 (G.dst e), t.2 (G.dst e))) (fun σ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun side _ => ?_
  split_ifs with hside
  · refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun e _ => ?_
    simp only [bipartisation, ite_eq_right (hside e), sidedFactor]
  · simp only [MultiGraph.ProperSide, not_forall, not_not] at hside
    obtain ⟨e, he⟩ := hside
    refine Finset.sum_eq_zero fun a _ => Finset.prod_eq_zero (Finset.mem_univ e) ?_
    simp [bipartisation, he]

/-- Summing the twin bits of the twinned double: for every matrix `H` and every
multigraph `G`, loops and parallel edges allowed,
`Z_{M(H)}(G) = 2^|V| Z_{M_H,I,0}(G)`. -/
theorem partitionFunction_twinnedDouble_eq_parity (G : MultiGraph V E)
    (H : Matrix (Fin q) (Fin q) ℤ) :
    partitionFunction G (twinnedDouble H) =
      2 ^ Fintype.card V * parityPartitionFunction G (bipartisation H) 1 0 := by
  rw [partitionFunction_twinnedDouble, parityPartitionFunction_one_zero,
    partitionFunction_bipartisation]
  split_ifs <;> simp

end Parity

end SymPlGH.Paper.RealHadamard
