module

public import SymPlGH.Paper.SharpCounts.Frame

/-!
# The itemised bounds of Theorem 42.2 on the parts of a certificate

The numbers of Theorem 42.2 read from the parts of an even certificate (`EvenParts`), with the bounds of
(42.bounds): `n_dis = 3^(φ(2ℓ) n^16)` (`bankOf`, `bankOf_eq`), `n_sum = ℓ (n'!)² n' (n'! ∑_{a ≤ n'} (n_dis n')^a)²`
(`namesOf`, `namesOf_eq`), `n' = n^4`, and `n_wt` the number of nonzero weights of the two sides (`nWeights`).
The parts list the remainders, the names `S_1, …, S_p` first and then every wire type in both orientations, with
their dimensions; the bank roles list the currents of the displacement wires of both sides, one for each
displacement wire and orientation; the roles of the table list the readouts with their strings; the name roles list
the strings `Z_i` of the summands and the expansions with their terms.

`Itemised D w` says that the parts `D` at a candidate `w` have at most `3^(φ(ℓ) n^16)` displacement wires on each side
(`sideOf`, a number whose square is `n_dis`); at most
`2(ℓ + n_wt + 2 n_dis)` wire types, each of dimension at most `n'^ℓ`; at most `n_wt + 2 n_dis + 2` listed readouts,
each on a string of at most one wire type; at most `n_sum` summands `S_0 = ℂ, S_1, …, S_p`, each of dimension at most
`n_sum`; strings `Z_i` of length at most `n_sum`; and expansions with at most `dim(Z_i X Z_{i'}^∨)` terms. The parts
of the certificate constructed at an outcome of Lemma 45.1 of finite raw type satisfy it (`itemised_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound
open scoped BigOperators

/-- **`n_dis = 3^(φ(2ℓ) n^16)`**, `ℓ = 2^t`. -/
theorem bankOf_eq (w : PrimCert) : bankOf w = 3 ^ (Nat.totient (2 * 2 ^ w.t) * w.n ^ 16) := by
  have h : Nat.totient (2 * 2 ^ w.t) = 2 ^ w.t := by
    rw [← pow_succ', Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos _)]
    simp
  rw [h]
  show 3 ^ (2 ^ w.t * (w.n ^ 4) ^ 4) = _
  ring_nf

/-- **`n_sum = ℓ (n'!)² n' (n'! ∑_{a ≤ n'} (n_dis n')^a)²`**, `ℓ = 2^t`, `n' = n^4`. -/
theorem namesOf_eq (w : PrimCert) : namesOf w =
    2 ^ w.t * (w.n ^ 4).factorial ^ 2 * w.n ^ 4 *
      ((w.n ^ 4).factorial * ∑ a ∈ Finset.range (w.n ^ 4 + 1), (bankOf w * w.n ^ 4) ^ a) ^ 2 := by
  show (squareGrades (2 ^ (w.t + 1)) * (w.n ^ 4).factorial ^ 2 * w.n ^ 4) * shoreBound (w.n ^ 4) (bankOf w) *
    shoreBound (w.n ^ 4) (bankOf w) = _
  rw [squareGrades_pow]
  unfold shoreBound
  ring

/-- The bank roles of parts: the fourth header. -/
def EvenParts.bankRolesOf (D : EvenParts) : BankRoles :=
  (Encodable.decode (α := BankRoles) (D.hdr.getD 3 0)).getD default

/-- The roles of the table of parts: the first header. -/
def EvenParts.rolesOf (D : EvenParts) : EvenRoles := (Encodable.decode (α := EvenRoles) (D.hdr.getD 0 0)).getD default

/-- The name roles of parts: the eighth header. -/
def EvenParts.nRolesOf (D : EvenParts) : NRoles := (Encodable.decode (α := NRoles) (D.hdr.getD 7 0)).getD default

/-- The number of names `S_1, …, S_p` of parts (the first entry of the layout). -/
def EvenParts.nNames (D : EvenParts) : ℕ := D.lay.1

/-- The dimension of an oriented wire type of parts: its remainder after the names. -/
def EvenParts.wireDim (D : EvenParts) (a : ℕ × Bool) : ℕ :=
  D.dims.getD (D.nNames + 2 * a.1 + if a.2 then 1 else 0) 0

/-- **The itemised bounds of Theorem 42.2** for parts `D` at a candidate `w`, `ℓ = 2^t`, `n' = n^4`. -/
def Itemised (D : EvenParts) (w : PrimCert) : Prop :=
  -- at most `3^(φ(ℓ) n^16)` displacement wires on each side
  (∀ s : Bool, (D.bankRolesOf.1.filter fun m => decide (m.1 = s ∧ m.2.1.2 = false)).length ≤ sideOf w) ∧
  -- at most `2(ℓ + n_wt + 2 n_dis)` wire types, each of dimension at most `n'^ℓ`
  D.dims.length - D.nNames ≤
    2 * (2 ^ w.t + nWeights (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) + 2 * bankOf w) ∧
  (∀ i, D.nNames ≤ i → i < D.dims.length → D.dims.getD i 0 ≤ (w.n ^ 4) ^ 2 ^ w.t) ∧
  -- at most `n_wt + 2 n_dis + 2` listed readouts, each on a string of at most one wire type
  D.rolesOf.decoders.length ≤ nWeights (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) + 2 * bankOf w + 2 ∧
  (∀ k ∈ D.rolesOf.decoders, k.2.2.1.length ≤ 1) ∧
  -- at most `n_sum` summands, each of dimension at most `n_sum`
  D.nNames + 1 ≤ namesOf w ∧ (∀ i < D.nNames, D.dims.getD i 0 ≤ namesOf w) ∧
  -- strings `Z_i` of length at most `n_sum`
  (∀ z ∈ D.nRolesOf.1, z.length ≤ namesOf w) ∧
  -- expansions with at most `dim(Z_i X Z_{i'}^∨)` terms
  ∀ g ∈ D.nRolesOf.2, g.2.2.2.length ≤ (g.2.1.map D.wireDim).prod

/-! ### The parts of a frame -/

theorem length_filter_odd_range (m : ℕ) :
    ((List.range (2 * m)).filter fun i => decide (i % 2 = 1) = false).length = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, ih]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    simp [h1, h2]

/-- The even indices below `2m` whose half satisfies `p` are as many as the indices below `m` satisfying `p`. -/
theorem length_filter_even_half (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((List.range (2 * m)).filter fun i => decide (p (i / 2) ∧ decide (i % 2 = 1) = false)).length =
      ((List.range m).filter fun k => decide (p k)).length := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.range_succ, List.range_succ, List.filter_append,
      List.filter_append, List.length_append, List.length_append, ih, List.range_succ, List.filter_append,
      List.length_append]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have h3 : 2 * m / 2 = m := by omega
    have h4 : (2 * m + 1) / 2 = m := by omega
    by_cases hp : p m <;> simp [List.filter_cons, hp, h1, h2, h3, h4]

/-- Below `a + b`, the indices `k` with `a ≤ k` are `b`, and the others `a`. -/
theorem length_filter_side (a b : ℕ) (s : Bool) :
    ((List.range (a + b)).filter fun k => decide (decide (a ≤ k) = s)).length = if s then b else a := by
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  cases s
  · rw [List.filter_eq_self.2 (fun k hk => by simp at hk ⊢; omega),
      List.filter_eq_nil_iff.2 (fun k _ => by simp)]
    simp
  · rw [List.filter_eq_nil_iff.2 (fun k hk => by simp at hk ⊢; omega),
      List.filter_eq_self.2 (fun k _ => by simp)]
    simp

theorem dims_getD_names {F : CertFrame} {i : ℕ} (hi : i < F.nN) : F.dims.getD i 0 = F.ndim i := by
  unfold CertFrame.dims
  rw [List.getD_eq_getElem _ _ (by simp [List.length_flatMap]; omega), List.getElem_append_left (by simpa using hi)]
  simp

theorem getD_flatMap_pair (f : ℕ → ℕ) : ∀ (n x : ℕ) (b : Bool), x < n →
    ((List.range n).flatMap fun x => List.replicate 2 (f x)).getD (2 * x + if b then 1 else 0) 0 = f x
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, b, h => by
    have hlen : ((List.range n).flatMap fun x => List.replicate 2 (f x)).length = 2 * n := by
      simp [List.length_flatMap]; ring
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hx : x < n
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; split <;> omega)]
      exact getD_flatMap_pair f n x b hx
    · have hxn : x = n := by omega
      subst hxn
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen]
      cases b <;> simp

theorem dims_getD_letter {F : CertFrame} (x : ℕ) (b : Bool) :
    F.dims.getD (F.nN + 2 * x + if b then 1 else 0) 0 = F.dimL x := by
  unfold CertFrame.dimL CertFrame.dims
  have hl : ((List.range F.nN).map F.ndim).length = F.nN := by simp
  rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl,
    show F.nN + 2 * x + (if b then 1 else 0) - F.nN = 2 * x + (if b then 1 else 0) by omega]
  by_cases hx : x < F.nL
  · rw [ite_eq_left hx]
    exact getD_flatMap_pair F.ldim F.nL x b hx
  · rw [ite_eq_right hx, List.getD_eq_default]
    simp [List.length_flatMap]
    split <;> omega

/-- **The parts of the certificate constructed at an outcome of Lemma 45.1 satisfy the itemised bounds**: a
frame with `ℓ/2` grades, the counts of the input bound with letters of dimension at most `n'^ℓ`, names
and unit at most `n_sum`, two currents for each of at most `n_dis` bank letters of the two shores, and at most `n_wt`
vertex coupons. -/
theorem itemised_parts {w : PrimCert} {Fr : CertFrame} (ht : 1 ≤ w.t) (hN : Fr.N = hSharp w)
    (FC : FrameCounts Fr (cycData w.couponExponent w.period w.t w.n w.cExp w.moments) (bankOf w) (namesOf w)
      (letterDimSharp w)) (hNU : Fr.nN + 1 ≤ namesOf w)
    (hB : ∃ bF bT : ℕ, bF ≤ sideOf w ∧ bT ≤ sideOf w ∧ bF + bT ≤ bankOf w ∧
      Fr.curs = (List.range (2 * (bF + bT))).map (fun i =>
        (decide (bF ≤ i / 2), (2 * Fr.N + i / 2, decide (i % 2 = 1)), if i % 2 = 1 then i - 1 else i + 1)) ∧
      Fr.nL = 2 * Fr.N + (bF + bT) + Fr.nV false + Fr.nV true)
    (hV : Fr.nV false + Fr.nV true ≤ nWeights (cycData w.couponExponent w.period w.t w.n w.cExp w.moments)) :
    Itemised Fr.parts w := by
  classical
  obtain ⟨bF, bT, hbF, hbT, hb, hcurs, hnL⟩ := hB
  have hBR : Fr.parts.bankRolesOf = Fr.bankRoles := by
    simp [EvenParts.bankRolesOf, CertFrame.parts, CertFrame.hdr, Encodable.encodek]
  have hR : Fr.parts.rolesOf = Fr.roles := by
    simp [EvenParts.rolesOf, CertFrame.parts, CertFrame.hdr, Encodable.encodek]
  have hNR : Fr.parts.nRolesOf = Fr.nRoles := by
    simp [EvenParts.nRolesOf, CertFrame.parts, CertFrame.hdr, Encodable.encodek]
  have hnN : Fr.parts.nNames = Fr.nN := rfl
  have hdims : Fr.parts.dims = Fr.dims := rfl
  have hnC : Fr.nC = 2 * (bF + bT) := by
    show Fr.curs.length = _
    rw [hcurs, List.length_map, List.length_range]
  have h2N : 2 * Fr.N = 2 ^ w.t := hN ▸ two_mul_hSharp ht
  have hlen : Fr.dims.length = Fr.nN + 2 * Fr.nL := by rw [CertFrame.length_dims]; rfl
  refine ⟨fun s => ?_, ?_, fun i hi1 hi2 => ?_, ?_, fun k hk => ?_, by rw [hnN]; exact hNU,
    fun i hi => ?_, fun z hz => ?_, fun g hg => ?_⟩
  · -- displacement wires
    rw [hBR]
    show (((List.range Fr.nC).map Fr.curRole).filter _).length ≤ _
    rw [List.filter_map, List.length_map]
    have hcong : (List.range Fr.nC).filter ((fun m : BankCur => decide (m.1 = s ∧ m.2.1.2 = false)) ∘ Fr.curRole) =
        (List.range Fr.nC).filter fun i => decide (decide (bF ≤ i / 2) = s ∧ decide (i % 2 = 1) = false) := by
      refine List.filter_congr fun i hi => ?_
      have hi' : i < 2 * (bF + bT) := hnC ▸ List.mem_range.1 hi
      have hc : Fr.cur i = (decide (bF ≤ i / 2), (2 * Fr.N + i / 2, decide (i % 2 = 1)),
          if i % 2 = 1 then i - 1 else i + 1) := by
        unfold CertFrame.cur
        rw [hcurs, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
      simp only [Function.comp_apply, CertFrame.curRole, hc]
    rw [hcong, hnC, length_filter_even_half (fun k => decide (bF ≤ k) = s), length_filter_side]
    cases s
    · exact hbF
    · exact hbT
  · rw [hdims, hnN, hlen, hnL]; omega
  · rw [hdims] at hi2 ⊢
    rw [hnN] at hi1
    have e : i = Fr.nN + 2 * ((i - Fr.nN) / 2) + if decide ((i - Fr.nN) % 2 = 1) then 1 else 0 := by
      by_cases h : (i - Fr.nN) % 2 = 1 <;> simp [h] <;> omega
    rw [e, dims_getD_letter]
    unfold CertFrame.dimL
    rw [ite_eq_left (by rw [hlen] at hi2; omega)]
    exact FC.ldim _ (by rw [hlen] at hi2; omega)
  · rw [hR, CertFrame.roles_decoders, CertFrame.length_decs]
    unfold CertFrame.nDec
    rw [hnC]; omega
  · rw [hR, CertFrame.roles_decoders] at hk
    unfold CertFrame.decs at hk
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.not_mem_nil] at hk
    rcases hk with ((((rfl | rfl | h) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) <;> simp_all
  · rw [hdims, dims_getD_names (by rw [hnN] at hi; exact hi)]
    exact FC.ndim i (by rw [hnN] at hi; exact hi)
  · rw [hNR] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    have := FC.pathLen k (Nat.lt_succ_iff.1 (List.mem_range.1 hk))
    omega
  · rw [hNR] at hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' := List.mem_range.1 hj
    show ((List.range (Fr.gen j).2.length).map _).length ≤ ((Fr.genW j).map Fr.parts.wireDim).prod
    rw [List.length_map, List.length_range]
    refine (FC.terms j hj').trans (le_of_eq ?_)
    unfold CertFrame.wd dimsOf
    congr 1
    refine List.map_congr_left fun a _ => ?_
    show Fr.dimL a.1 = Fr.dims.getD (Fr.nN + 2 * a.1 + if a.2 then 1 else 0) 0
    rw [dims_getD_letter]

end SymPlGH.Decision.Even.Exist
