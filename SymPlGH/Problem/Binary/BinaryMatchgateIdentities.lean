module

public import SymPlGH.Problem.Binary.BinaryMatchgateAdjacentMinors
public import SymPlGH.Problem.Binary.BinaryAffineSupportOrbit

/-!
# Symmetric consequences of the matchgate identities

The matchgate identities are stated on ordered Boolean ports. For any
two words, the positions at which they differ are listed increasingly;
the alternating sum of the products of the two one-port toggles is
zero. The specialized identity used by Cai–Gorenstein gives the
four-point exchange equation for symmetric tables. Together with a
specified parity, that equation implies the first-order recurrence.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement

/-- Toggle one Boolean port of an assignment. -/
def binaryToggleAt {n : ℕ} (x : Fin n → Fin 2) (port : Fin n) :
    Fin n → Fin 2 :=
  fun i => if i = port then (if x i = 0 then 1 else 0) else x i
/-- Toggling a port leaves the other entries of a word unchanged. -/
theorem binaryToggleAt_apply_ne {n : ℕ}
    (x : Fin n → Fin 2) (port i : Fin n) (hi : i ≠ port) :
    binaryToggleAt x port i = x i := by
  simp [binaryToggleAt, hi]

/-- Toggling a port flips its entry. -/
theorem binaryToggleAt_apply_self {n : ℕ}
    (x : Fin n → Fin 2) (port : Fin n) :
    binaryToggleAt x port port = if x port = 0 then 1 else 0 := by
  simp [binaryToggleAt]


/-- The Matchgate Identities of Cai–Gorenstein, Equation (6), with
the differing positions listed in increasing order. -/
def HasBinaryMatchgateIdentities
    {K : Type} [CommRing K] (g : Statement.Signature K 2) : Prop :=
  ∀ (m : ℕ) (positions : Fin m → Fin g.arity),
    StrictMono positions →
    ∀ α β : Fin g.arity → Fin 2,
      (∀ port : Fin g.arity,
        (∃ t : Fin m, positions t = port) ↔ α port ≠ β port) →
      (∑ t : Fin m,
        (-1 : K) ^ (t.val + 1) *
          g.table (binaryToggleAt α (positions t)) *
          g.table (binaryToggleAt β (positions t))) = 0

/-- Support on one Hamming-weight parity. -/
def HasBinaryMatchgateParity
    {K : Type} [Zero K] (g : Statement.Signature K 2) : Prop :=
  ∃ p : Fin 2, ∀ x : Fin g.arity → Fin 2,
    binaryOneCount x % 2 ≠ p.val → g.table x = 0

/-- The support with a port toggled. -/
def binaryToggleSupport {n : ℕ}
    (S : Finset (Fin n)) (port : Fin n) : Finset (Fin n) :=
  if port ∈ S then S.erase port else insert port S

/-- Toggling a port of the word of a support toggles membership. -/
theorem binaryToggleAt_wordOfSupport {n : ℕ}
    (S : Finset (Fin n)) (port : Fin n) :
    binaryToggleAt (binaryWordOfSupport S) port =
      binaryWordOfSupport (binaryToggleSupport S port) := by
  funext i
  by_cases hp : port ∈ S
  · by_cases hi : i = port
    · subst i
      simp [binaryToggleAt, binaryWordOfSupport, binaryToggleSupport, hp]
    · simp [binaryToggleAt, binaryWordOfSupport, binaryToggleSupport, hp, hi]
  · by_cases hi : i = port
    · subst i
      simp [binaryToggleAt, binaryWordOfSupport, binaryToggleSupport, hp]
    · simp [binaryToggleAt, binaryWordOfSupport, binaryToggleSupport, hp, hi]

/-- Toggling a port changes the size of the support by one, down if the port was in it and up
    otherwise. -/
theorem binaryToggleSupport_card {n : ℕ}
    (S : Finset (Fin n)) (port : Fin n) :
    (binaryToggleSupport S port).card =
      if port ∈ S then S.card - 1 else S.card + 1 := by
  by_cases hp : port ∈ S
  · simp [binaryToggleSupport, hp, Finset.card_erase_of_mem]
  · simp [binaryToggleSupport, hp, Finset.card_insert_of_notMem]

private def binaryPrefix {n : ℕ} (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < k

private theorem binaryPrefix_mem {n k : ℕ} (i : Fin n) :
    i ∈ binaryPrefix k ↔ i.val < k := by
  simp [binaryPrefix]

private theorem binaryPrefix_card {n k : ℕ} (hk : k ≤ n) :
    (binaryPrefix (n := n) k).card = k := by
  by_cases hlt : k < n
  · let z : Fin n := ⟨k, hlt⟩
    have heq : binaryPrefix (n := n) k = Finset.Iio z := by
      ext i
      simp only [binaryPrefix_mem, Finset.mem_Iio]
      change (i.val < k) ↔ (i.val < k)
      rfl
    rw [heq, Fin.card_Iio]
  · have heq : k = n := by omega
    subst k
    simp [binaryPrefix]

private theorem alternating_two_value
    {K : Type} [Field K] (m : ℕ)
    (hm : 0 < m) (heven : Even m) (a b : K)
    (h : (∑ t : Fin m,
      (-1 : K) ^ (t.val + 1) *
        (if t = (⟨0, hm⟩ : Fin m) then a else b)) = 0) :
    a = b := by
  let first : Fin m := ⟨0, hm⟩
  have hsum : (∑ t : Fin m, (-1 : K) ^ (t.val + 1)) = 0 := by
    simp_rw [pow_succ]
    rw [← Finset.sum_mul]
    simp [Fin.sum_neg_one_pow, heven]
  have hpoint (t : Fin m) :
      (-1 : K) ^ (t.val + 1) * (if t = first then a else b) =
        (-1 : K) ^ (t.val + 1) * b +
          (if t = first then b - a else 0) := by
    by_cases ht : t = first
    · subst t
      simp [first]
      ring
    · simp [ht]
  have hrew : (∑ t : Fin m,
      (-1 : K) ^ (t.val + 1) * (if t = first then a else b)) =
      (∑ t : Fin m, (-1 : K) ^ (t.val + 1)) * b + (b - a) := by
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    simp
  change (∑ t : Fin m,
    (-1 : K) ^ (t.val + 1) * (if t = first then a else b)) = 0 at h
  rw [hrew, hsum, zero_mul, zero_add] at h
  exact (sub_eq_zero.mp h).symm

private def exchangePositions {n : ℕ} (u v : ℕ)
    (huv : u + 2 ≤ v) (hv : v ≤ n) :
    Fin (v - u) → Fin n :=
  fun t => ⟨u + t.val, by omega⟩

private theorem exchangePositions_strictMono {n u v : ℕ}
    (huv : u + 2 ≤ v) (hv : v ≤ n) :
    StrictMono (exchangePositions u v huv hv) := by
  intro i j hij
  change u + i.val < u + j.val
  omega

private theorem exchangePositions_range {n u v : ℕ}
    (huv : u + 2 ≤ v) (hv : v ≤ n) (port : Fin n) :
    (∃ t : Fin (v - u), exchangePositions u v huv hv t = port) ↔
      u ≤ port.val ∧ port.val < v := by
  constructor
  · rintro ⟨t, ht⟩
    have hval := congrArg Fin.val ht
    change u + t.val = port.val at hval
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨port.val - u, by omega⟩, ?_⟩
    apply Fin.ext
    change u + (port.val - u) = port.val
    omega

private def exchangeAlphaSupport {n : ℕ} (u : ℕ) : Finset (Fin n) :=
  binaryPrefix (u + 1)

private def exchangeBetaSupport {n : ℕ} (u v : ℕ) (hu : u < n) :
    Finset (Fin n) :=
  (binaryPrefix v).erase ⟨u, hu⟩

private theorem exchangeAlphaSupport_card {n u : ℕ} (hu : u < n) :
    (exchangeAlphaSupport (n := n) u).card = u + 1 := by
  exact binaryPrefix_card (by omega)

private theorem exchangeBetaSupport_card {n u v : ℕ}
    (huv : u < v) (hv : v ≤ n) :
    (exchangeBetaSupport u v (by omega : u < n)).card = v - 1 := by
  have hmem : (⟨u, by omega⟩ : Fin n) ∈ binaryPrefix v := by
    simp [binaryPrefix, huv]
  rw [exchangeBetaSupport, Finset.card_erase_of_mem hmem,
    binaryPrefix_card hv]

private theorem exchangeWords_differ_iff {n u v : ℕ}
    (huv : u + 2 ≤ v) (hv : v ≤ n) (port : Fin n) :
    binaryWordOfSupport (exchangeAlphaSupport (n := n) u) port ≠
      binaryWordOfSupport (exchangeBetaSupport u v (by omega : u < n)) port ↔
      u ≤ port.val ∧ port.val < v := by
  simp only [binaryWordOfSupport, exchangeAlphaSupport,
    exchangeBetaSupport, Finset.mem_erase, binaryPrefix_mem]
  by_cases heq : port.val = u
  · have hport : port = (⟨u, by omega⟩ : Fin n) := Fin.ext heq
    simp [hport, show u < u + 1 by omega, show u < v by omega]
  · have hport : port ≠ (⟨u, by omega⟩ : Fin n) := by
      intro h
      have hval := congrArg Fin.val h
      exact heq hval
    by_cases hlow : port.val < u
    · have hα : port.val < u + 1 := by omega
      have hβ : port.val < v := by omega
      simp [hport, hα, hβ]
      omega
    · by_cases hhi : port.val < v
      · have hα : ¬port.val < u + 1 := by omega
        simp [hport, hα, hhi]
        omega
      · have hα : ¬port.val < u + 1 := by omega
        simp [hport, hα, hhi]

private theorem exchangeAlpha_weight {n u v : ℕ}
    (huv : u + 2 ≤ v) (hv : v ≤ n) (t : Fin (v - u)) :
    binaryOneCount
      (binaryToggleAt
        (binaryWordOfSupport (exchangeAlphaSupport (n := n) u))
        (exchangePositions u v huv hv t)) =
      if t.val = 0 then u else u + 2 := by
  rw [binaryToggleAt_wordOfSupport, binaryOneCount_wordOfSupport,
    binaryToggleSupport_card]
  have hcard : (exchangeAlphaSupport (n := n) u).card = u + 1 :=
    exchangeAlphaSupport_card (by omega)
  by_cases ht : t.val = 0
  · have hmem : exchangePositions u v huv hv t ∈
        exchangeAlphaSupport (n := n) u := by
      simp [exchangeAlphaSupport, binaryPrefix, exchangePositions]
      omega
    simp [hmem, hcard, ht]
  · have hnot : exchangePositions u v huv hv t ∉
        exchangeAlphaSupport (n := n) u := by
      simp [exchangeAlphaSupport, binaryPrefix, exchangePositions]
      omega
    simp [hnot, hcard, ht]

private theorem exchangeBeta_weight {n u v : ℕ}
    (huv : u + 2 ≤ v) (hv : v ≤ n) (t : Fin (v - u)) :
    binaryOneCount
      (binaryToggleAt
        (binaryWordOfSupport
          (exchangeBetaSupport u v (by omega : u < n)))
        (exchangePositions u v huv hv t)) =
      if t.val = 0 then v else v - 2 := by
  rw [binaryToggleAt_wordOfSupport, binaryOneCount_wordOfSupport,
    binaryToggleSupport_card]
  have hcard :
      (exchangeBetaSupport u v (by omega : u < n)).card = v - 1 :=
    exchangeBetaSupport_card (by omega : u < v) hv
  by_cases ht : t.val = 0
  · have hnot : exchangePositions u v huv hv t ∉
        exchangeBetaSupport u v (by omega : u < n) := by
      simp [exchangeBetaSupport, binaryPrefix, exchangePositions, ht]
    simp [hnot, hcard, ht]
    omega
  · have hmem : exchangePositions u v huv hv t ∈
        exchangeBetaSupport u v (by omega : u < n) := by
      simp [exchangeBetaSupport, binaryPrefix, exchangePositions]
      omega
    simp [hmem, hcard, ht]
    omega

/-- The sorted matchgate identity gives the four-point exchange
equation for symmetric coefficients at indices of equal parity. -/
theorem HasBinaryMatchgateIdentities.symmetric_exchange
    {K : Type} [Field K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g)
    (hsym : IsBinarySymmetric g)
    (u v : ℕ)
    (huv : u + 2 ≤ v) (hv : v ≤ g.arity)
    (heven : Even (v - u)) :
    binaryWeightCoefficient g u * binaryWeightCoefficient g v =
      binaryWeightCoefficient g (u + 2) *
        binaryWeightCoefficient g (v - 2) := by
  let α := binaryWordOfSupport (exchangeAlphaSupport (n := g.arity) u)
  let β := binaryWordOfSupport
    (exchangeBetaSupport u v (by omega : u < g.arity))
  let positions := exchangePositions u v huv hv
  have hdiff (port : Fin g.arity) :
      (∃ t : Fin (v - u), positions t = port) ↔ α port ≠ β port := by
    exact (exchangePositions_range huv hv port).trans
      (exchangeWords_differ_iff huv hv port).symm
  have hsum := hMGI (v - u) positions
    (exchangePositions_strictMono huv hv) α β hdiff
  let A := binaryWeightCoefficient g u * binaryWeightCoefficient g v
  let B := binaryWeightCoefficient g (u + 2) *
    binaryWeightCoefficient g (v - 2)
  have hterm (t : Fin (v - u)) :
      g.table (binaryToggleAt α (positions t)) *
        g.table (binaryToggleAt β (positions t)) =
        if t = (⟨0, by omega⟩ : Fin (v - u)) then A else B := by
    rw [hsym.table_eq_weightCoefficient g
      (binaryToggleAt α (positions t)),
      hsym.table_eq_weightCoefficient g
        (binaryToggleAt β (positions t))]
    rw [exchangeAlpha_weight huv hv t, exchangeBeta_weight huv hv t]
    by_cases ht : t.val = 0
    · have hfirst : t = (⟨0, by omega⟩ : Fin (v - u)) := Fin.ext ht
      simp [hfirst, A]
    · have hne : t ≠ (⟨0, by omega⟩ : Fin (v - u)) := by
        intro h
        exact ht (congrArg Fin.val h)
      simp [ht, hne, B]
  have hsum' :
      (∑ t : Fin (v - u), (-1 : K) ^ (t.val + 1) *
        (if t = (⟨0, by omega⟩ : Fin (v - u)) then A else B)) = 0 := by
    calc
      _ = ∑ t : Fin (v - u), (-1 : K) ^ (t.val + 1) *
          g.table (binaryToggleAt α (positions t)) *
          g.table (binaryToggleAt β (positions t)) := by
            apply Finset.sum_congr rfl
            intro t _
            rw [mul_assoc, hterm]
      _ = 0 := hsum
  exact alternating_two_value (v - u) (by omega) heven A B hsum'

private theorem HasBinaryMatchgateIdentities.adjacent_minor_le
    {K : Type} [Field K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g)
    (hsym : IsBinarySymmetric g)
    (p : Fin 2) (i j : ℕ)
    (hij : i ≤ j)
    (hj : j + 1 ≤ (g.arity - p.val) / 2) :
    binaryWeightCoefficient g (p.val + 2 * i) *
      binaryWeightCoefficient g (p.val + 2 * (j + 1)) =
        binaryWeightCoefficient g (p.val + 2 * (i + 1)) *
          binaryWeightCoefficient g (p.val + 2 * j) := by
  let u := p.val + 2 * i
  let v := p.val + 2 * (j + 1)
  have huv : u + 2 ≤ v := by dsimp [u, v]; omega
  have hv : v ≤ g.arity := by dsimp [v]; omega
  have heven : Even (v - u) := by
    refine ⟨j + 1 - i, ?_⟩
    dsimp [u, v]
    omega
  have h := hMGI.symmetric_exchange g hsym u v huv hv heven
  have hidx1 : u + 2 = p.val + 2 * (i + 1) := by dsimp [u]; omega
  have hidx2 : v - 2 = p.val + 2 * j := by dsimp [v]; omega
  simpa only [u, v, hidx1, hidx2] using h

/-- Matchgate identities together with parity imply the published
first-order condition for a symmetric Boolean signature. -/
theorem HasBinaryMatchgateIdentities.hasFirstOrder_of_parity
    {K : Type} [Field K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g)
    (hsym : IsBinarySymmetric g)
    (hparity : HasBinaryMatchgateParity g) :
    HasBinaryMatchgateFirstOrder g := by
  apply (binaryMatchgate_firstOrder_iff_adjacentMinors g).mpr
  obtain ⟨p, hp⟩ := hparity
  refine ⟨hsym, p, hp, ?_⟩
  dsimp only
  intro i j hi hj
  by_cases hij : i ≤ j
  · exact hMGI.adjacent_minor_le g hsym p i j hij hj
  · have hji : j ≤ i := by omega
    have h := hMGI.adjacent_minor_le g hsym p j i hji hi
    calc
      binaryWeightCoefficient g (p.val + 2 * i) *
          binaryWeightCoefficient g (p.val + 2 * (j + 1)) =
        binaryWeightCoefficient g (p.val + 2 * (j + 1)) *
          binaryWeightCoefficient g (p.val + 2 * i) := mul_comm _ _
      _ = binaryWeightCoefficient g (p.val + 2 * j) *
          binaryWeightCoefficient g (p.val + 2 * (i + 1)) := h.symm
      _ = binaryWeightCoefficient g (p.val + 2 * (i + 1)) *
          binaryWeightCoefficient g (p.val + 2 * j) := mul_comm _ _

end SymPlGH.GHStatement
