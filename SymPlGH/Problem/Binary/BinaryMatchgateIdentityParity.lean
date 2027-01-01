module

public import SymPlGH.Problem.Binary.BinaryMatchgateIdentities

/-!
# Parity from the matchgate identities

The ordered matchgate identities imply that a Boolean signature is
supported on one Hamming-weight parity. This is the minimal-support
argument of Cai–Gorenstein, *Matchgates Revisited*, Theorem 2:
translation by an even nonzero word puts a nonzero entry at the zero
word, and the identity at a smallest odd nonzero word then has exactly
one nonvanishing summand.

For symmetric signatures, this parity theorem combines with the
four-point exchange identity to give the first-order recurrence without
an additional parity assumption.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement
open scoped symmDiff
noncomputable section

/-- The coordinatewise sum of two bit vectors. -/
def binaryXor {n : ℕ} (x y : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => x i + y i

private theorem fin2_add_self (a : Fin 2) : a + a = 0 := by
  have h : ∀ z : Fin 2, z + z = 0 := by decide
  exact h a

/-- The XOR of a word with itself is zero. -/
theorem binaryXor_self_zero {n : ℕ} (x : Fin n → Fin 2) :
    binaryXor x x = fun _ => 0 := by
  funext i
  exact fin2_add_self (x i)

/-- XOR with the zero word on the left is the identity. -/
theorem binaryXor_zero_left {n : ℕ} (x : Fin n → Fin 2) :
    binaryXor (fun _ => 0) x = x := by
  funext i
  simp [binaryXor]

/-- XOR of words is associative. -/
theorem binaryXor_assoc {n : ℕ} (x y z : Fin n → Fin 2) :
    binaryXor (binaryXor x y) z = binaryXor x (binaryXor y z) := by
  funext i
  exact add_assoc _ _ _

/-- Exclusive or of words is commutative. -/
theorem binaryXor_comm {n : ℕ} (x y : Fin n → Fin 2) :
    binaryXor x y = binaryXor y x := by
  funext i
  exact add_comm _ _

/-- Exclusive or cancels on the right. -/
theorem binaryXor_cancel_right {n : ℕ}
    (x y z : Fin n → Fin 2) :
    binaryXor x z = binaryXor y z ↔ x = y := by
  constructor
  · intro h
    funext i
    exact add_right_cancel (congrFun h i)
  · intro h
    subst y
    rfl

/-- Toggling a port commutes with taking the exclusive or with another word. -/
theorem binaryXor_toggleAt {n : ℕ}
    (x y : Fin n → Fin 2) (port : Fin n) :
    binaryXor (binaryToggleAt x port) y =
      binaryToggleAt (binaryXor x y) port := by
  have hflip : ∀ a b : Fin 2,
      (if a = 0 then 1 else 0) + b =
        (if a + b = 0 then 1 else 0) := by decide
  funext i
  by_cases hi : i = port
  · subst i
    simp [binaryXor, binaryToggleAt, hflip]
    rfl
  · simp [binaryXor, binaryToggleAt, hi]

/-- The support of an exclusive or is the symmetric difference. -/
theorem binaryOneSupport_xor {n : ℕ}
    (x y : Fin n → Fin 2) :
    binaryOneSupport (binaryXor x y) =
      binaryOneSupport x ∆ binaryOneSupport y := by
  have hbit : ∀ a b : Fin 2,
      a + b = 1 ↔ (a = 1 ∧ b ≠ 1) ∨ (b = 1 ∧ a ≠ 1) := by decide
  ext i
  simp [binaryOneSupport, binaryXor, Finset.mem_symmDiff, hbit]

/-- The parity of the number of ones of an XOR is the sum of the parities. -/
theorem binaryOneCount_xor_mod_two {n : ℕ}
    (x y : Fin n → Fin 2) :
    binaryOneCount (binaryXor x y) % 2 =
      (binaryOneCount x + binaryOneCount y) % 2 := by
  let A := binaryOneSupport x
  let B := binaryOneSupport y
  have hdisj : Disjoint (A \ B) (B \ A) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    intro a ⟨_, hnotB⟩ ⟨hB, _⟩
    exact hnotB hB
  have hdiff : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  have hcard : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
    rw [Finset.inter_comm B A] at hB
    omega
  rw [← binaryOneSupport_card, ← binaryOneSupport_card x,
    ← binaryOneSupport_card y, binaryOneSupport_xor]
  change (A ∆ B).card % 2 = (A.card + B.card) % 2
  omega

/-- Translate every input word by the same Boolean mask. -/
def binaryXorShiftSignature {K : Type}
    (g : Statement.Signature K 2) (mask : Fin g.arity → Fin 2) :
    Statement.Signature K 2 where
  arity := g.arity
  table x := g.table (binaryXor x mask)

/-- The ordered matchgate identities are invariant under simultaneous
translation of all Boolean inputs. -/
theorem HasBinaryMatchgateIdentities.xorShift
    {K : Type} [CommRing K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g)
    (mask : Fin g.arity → Fin 2) :
    HasBinaryMatchgateIdentities (binaryXorShiftSignature g mask) := by
  unfold HasBinaryMatchgateIdentities
  dsimp only [binaryXorShiftSignature]
  intro m positions hmono α β hdiff
  have hdiff' (port : Fin g.arity) :
      (∃ t : Fin m, positions t = port) ↔
        binaryXor α mask port ≠ binaryXor β mask port := by
    rw [hdiff port]
    constructor
    · intro h heq
      exact h (add_right_cancel heq)
    · intro h heq
      exact h (congrArg (fun z : Fin 2 => z + mask port) heq)
  have h := hMGI m positions hmono
    (binaryXor α mask) (binaryXor β mask) hdiff'
  change (∑ t : Fin m, (-1 : K) ^ (t.val + 1) *
      g.table (binaryXor (binaryToggleAt α (positions t)) mask) *
      g.table (binaryXor (binaryToggleAt β (positions t)) mask)) = 0
  simp_rw [binaryXor_toggleAt]
  exact h

/-- Taking the exclusive or with `y` twice gives back `x`. -/
theorem binaryXor_right_self {n : ℕ}
    (x y : Fin n → Fin 2) :
    binaryXor (binaryXor x y) y = x := by
  rw [binaryXor_assoc, binaryXor_self_zero]
  funext i
  simp [binaryXor]

/-- XOR with the zero word on the right is the identity. -/
theorem binaryXor_zero_right {n : ℕ} (x : Fin n → Fin 2) :
    binaryXor x (fun _ => 0) = x := by
  funext i
  simp [binaryXor]

private theorem binaryOneCount_xor_odd_of_opposite {n : ℕ}
    (x y : Fin n → Fin 2)
    (hodd : binaryOneCount x % 2 = 1)
    (heven : binaryOneCount y % 2 = 0) :
    (binaryOneCount (binaryXor x y)) % 2 = 1 := by
  rw [binaryOneCount_xor_mod_two, Nat.add_mod]
  omega

/-- An ordered matchgate-identity table has support on one parity. -/
theorem HasBinaryMatchgateIdentities.parity
    {K : Type} [Field K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g) :
    HasBinaryMatchgateParity g := by
  classical
  by_contra hparity
  have hnone (p : Fin 2) :
      ∃ x : Fin g.arity → Fin 2,
        binaryOneCount x % 2 ≠ p.val ∧ g.table x ≠ 0 := by
    by_contra h
    apply hparity
    refine ⟨p, ?_⟩
    intro x hx
    by_contra hne
    exact h ⟨x, hx, hne⟩
  have hoddword : ∃ x : Fin g.arity → Fin 2,
      binaryOneCount x % 2 = 1 ∧ g.table x ≠ 0 := by
    have h := hnone (⟨0, by omega⟩ : Fin 2)
    obtain ⟨x, hx, hn⟩ := h
    change binaryOneCount x % 2 ≠ 0 at hx
    refine ⟨x, ?_, hn⟩
    have hmod := Nat.mod_lt (binaryOneCount x) (by omega : 0 < 2)
    omega
  have hevenword : ∃ x : Fin g.arity → Fin 2,
      binaryOneCount x % 2 = 0 ∧ g.table x ≠ 0 := by
    have h := hnone (⟨1, by omega⟩ : Fin 2)
    obtain ⟨x, hx, hn⟩ := h
    change binaryOneCount x % 2 ≠ 1 at hx
    refine ⟨x, ?_, hn⟩
    have hmod := Nat.mod_lt (binaryOneCount x) (by omega : 0 < 2)
    omega
  obtain ⟨oddWord, hoddWeight, hoddNonzero⟩ := hoddword
  obtain ⟨evenWord, hevenWeight, hevenNonzero⟩ := hevenword
  let shifted := binaryXorShiftSignature g evenWord
  have hshiftMGI : HasBinaryMatchgateIdentities shifted :=
    hMGI.xorShift g evenWord
  have hzeroNonzero : shifted.table (fun _ => 0) ≠ 0 := by
    simpa [shifted, binaryXorShiftSignature, binaryXor_zero_left]
      using hevenNonzero
  let oddShift := binaryXor oddWord evenWord
  have hoddShift : binaryOneCount oddShift % 2 = 1 :=
    binaryOneCount_xor_odd_of_opposite oddWord evenWord
      hoddWeight hevenWeight
  have hoddShiftNonzero : shifted.table oddShift ≠ 0 := by
    simpa [shifted, binaryXorShiftSignature, oddShift,
      binaryXor_right_self] using hoddNonzero
  let words : Finset (Fin g.arity → Fin 2) :=
    Finset.univ.filter fun x =>
      binaryOneCount x % 2 = 1 ∧ shifted.table x ≠ 0
  have hwords : words.Nonempty := by
    refine ⟨oddShift, ?_⟩
    simp [words, hoddShift, hoddShiftNonzero]
  obtain ⟨z, hzwords, hminimal⟩ :=
    Finset.exists_min_image words binaryOneCount hwords
  simp only [words, Finset.mem_filter, Finset.mem_univ, true_and] at hzwords
  have hzOdd : binaryOneCount z % 2 = 1 := by
    exact hzwords.1
  have hzNonzero : shifted.table z ≠ 0 := by
    exact hzwords.2
  let T := binaryOneSupport z
  have hTcard : T.card = binaryOneCount z := binaryOneSupport_card z
  have hTpos : 0 < T.card := by omega
  let e := T.orderEmbOfFin rfl
  let first : Fin T.card := ⟨0, hTpos⟩
  let p : Fin g.arity := e first
  have hp : p ∈ T := T.orderEmbOfFin_mem rfl first
  let α := binaryWordOfSupport ({p} : Finset (Fin g.arity))
  let β := binaryWordOfSupport (T.erase p)
  have hdiff (port : Fin g.arity) :
      (∃ t : Fin T.card, e t = port) ↔ α port ≠ β port := by
    have hrange : Set.range e = T := Finset.range_orderEmbOfFin T rfl
    change port ∈ Set.range e ↔ α port ≠ β port
    rw [hrange]
    by_cases hq : port = p
    · subst port
      simp [α, β, binaryWordOfSupport, hp]
    · simp [α, β, binaryWordOfSupport, hq, Finset.mem_erase]
  have hsum := hshiftMGI T.card e e.strictMono α β hdiff
  have hzword : binaryWordOfSupport T = z :=
    (binarySupportEquiv g.arity).left_inv z
  have hαfirst : binaryToggleAt α p = (fun _ => 0) := by
    change binaryToggleAt
      (binaryWordOfSupport ({p} : Finset (Fin g.arity))) p = _
    rw [binaryToggleAt_wordOfSupport]
    simp [binaryToggleSupport]
    funext q
    simp [binaryWordOfSupport]
  have hβfirst : binaryToggleAt β p = z := by
    change binaryToggleAt (binaryWordOfSupport (T.erase p)) p = z
    rw [binaryToggleAt_wordOfSupport]
    have hpnot : p ∉ T.erase p := by simp
    rw [show binaryToggleSupport (T.erase p) p = T by
      simp [binaryToggleSupport, hpnot, Finset.insert_erase hp]]
    exact hzword
  have hsingle :
      (∑ t : Fin T.card, (-1 : K) ^ (t.val + 1) *
        shifted.table (binaryToggleAt α (e t)) *
        shifted.table (binaryToggleAt β (e t))) =
      (-1 : K) ^ (first.val + 1) *
        shifted.table (binaryToggleAt α (e first)) *
        shifted.table (binaryToggleAt β (e first)) := by
    apply Finset.sum_eq_single first
    · intro t _ ht
      have hq : e t ∈ T := T.orderEmbOfFin_mem rfl t
      have hqne : e t ≠ p := by
        intro h
        exact ht (e.injective h)
      have hqmem : e t ∈ T.erase p := by
        simp [hqne, hq]
      have hβword : binaryToggleAt β (e t) =
          binaryWordOfSupport ((T.erase p).erase (e t)) := by
        change binaryToggleAt (binaryWordOfSupport (T.erase p)) (e t) = _
        rw [binaryToggleAt_wordOfSupport]
        simp [binaryToggleSupport, hqmem]
      have hcardβ : ((T.erase p).erase (e t)).card = T.card - 2 := by
        rw [Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem hp]
        omega
      have hcard3 : 3 ≤ T.card := by
        have hne0 : t.val ≠ 0 := by
          intro h
          exact ht (Fin.ext h)
        have hlt := t.isLt
        omega
      have hoddβ :
          binaryOneCount (binaryToggleAt β (e t)) % 2 = 1 := by
        rw [hβword, binaryOneCount_wordOfSupport, hcardβ]
        omega
      have hlessβ :
          binaryOneCount (binaryToggleAt β (e t)) < binaryOneCount z := by
        rw [hβword, binaryOneCount_wordOfSupport, hcardβ, ← hTcard]
        omega
      have hzeroβ : shifted.table (binaryToggleAt β (e t)) = 0 := by
        by_contra hne
        have hmem : binaryToggleAt β (e t) ∈ words := by
          simp only [words, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hoddβ, hne⟩
        have hmin := hminimal _ hmem
        omega
      simp [hzeroβ]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ first))
  rw [hsingle] at hsum
  have hprod : shifted.table (fun _ => 0) * shifted.table z ≠ 0 :=
    mul_ne_zero hzeroNonzero hzNonzero
  have hpow : (-1 : K) ^ (first.val + 1) = -1 := by
    simp [first]
  rw [show e first = p by rfl] at hsum
  dsimp only [shifted, binaryXorShiftSignature] at hsum
  rw [hαfirst, hβfirst, hpow] at hsum
  have hzero : shifted.table (fun _ => 0) * shifted.table z = 0 := by
    change g.table (binaryXor (fun _ => 0) evenWord) *
      g.table (binaryXor z evenWord) = 0
    simpa only [neg_one_mul, neg_mul, neg_eq_zero, one_mul] using hsum
  exact hprod hzero

/-- The ordered identities force the published first-order recurrence
for a symmetric Boolean signature. -/
theorem HasBinaryMatchgateIdentities.has_first_order
    {K : Type} [Field K]
    (g : Statement.Signature K 2)
    (hMGI : HasBinaryMatchgateIdentities g)
    (hsym : IsBinarySymmetric g) :
    HasBinaryMatchgateFirstOrder g :=
  hMGI.hasFirstOrder_of_parity g hsym (hMGI.parity g)

end
end SymPlGH.GHStatement
