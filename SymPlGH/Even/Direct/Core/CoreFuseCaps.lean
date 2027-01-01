module

public import SymPlGH.Even.Direct.Core.CoreFuseSize
public import SymPlGH.Even.Direct.Core.CoreFuseProgBasic

/-!
# The size caps of the folds of the fusion

Lemmas 14.23 and 14.34: the rotation of a node, the greedy
elimination and the closing are folds whose states stay polynomial in the encoded size of their input. Every number
of the input of size at most `s` is below `2 ^ s` (`nodeBounds_of_size`, `ctxNums_of_size`), so every number written
is at most `2 ^ s` plus a constant of the tables; the constructors grow as in `CoreFuseSize`, and the magnitudes of the
ledgers at most double per step. The size of a node is read off its ports, its constructors and the bounds of its
numbers and of its ledger (`nodeSize_le`); so, with `capT` the bits of the constants of the tables and of their ledgers,
the rotation of a node stays within `4000 · (s + 1) ^ 3 · capT ^ 2` (`rotKL_cap`), the elimination within
`30000 · (s + 1) ^ 5 · capT ^ 2` (`eliminateL_cap`) and the closing within `13300 · (s + 1) ^ 4 · capT ^ 2`
(`closeL_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.CoreProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB)
open scoped Classical

/-! ## Numbers below a power of two -/

/-- A number of bit size at most `m` is below `2 ^ m`. -/
theorem lt_two_pow_of_size_le {v m : ℕ} (h : natBitEncoding.size v ≤ m) : v < 2 ^ m :=
  CompileProg.lt_two_pow_of_size h

/-- The size of `2 ^ s + t` is at most `s + size t + 1`. -/
theorem size_two_pow_add_le (s t : ℕ) : Nat.size (2 ^ s + t) ≤ s + Nat.size t + 1 := by
  apply Nat.size_le.mpr
  have ht := Nat.lt_size_self t
  have h₁ : 2 ^ s ≤ 2 ^ (s + Nat.size t) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 2 ^ Nat.size t ≤ 2 ^ (s + Nat.size t) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  omega

/-- The size of `2 ^ s * a` is at most `s + size a`. -/
theorem size_two_pow_mul_le (s a : ℕ) : Nat.size (2 ^ s * a) ≤ s + Nat.size a := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self a) (by positivity)

/-- Every natural number is below its power of two. -/
theorem self_lt_two_pow (n : ℕ) : n < 2 ^ n := Nat.lt_two_pow_self


/-! ## The bounds of an input from its size -/

/-- A port of bit size at most `m` has address below `2 ^ m`. -/
theorem port_lt_of_size {q : ℕ × Bool} {m : ℕ} (h : PortB.size q ≤ m) : q.1 < 2 ^ m := by
  apply lt_two_pow_of_size_le
  rw [prodBitEncoding_size] at h
  omega

/-- A token of bit size at most `m` has all fields below `2 ^ m`. -/
theorem token_lt_of_size {t : Token} {m : ℕ} (h : tokenBits.size t ≤ m) :
    t.1 < 2 ^ m ∧ t.2.1 < 2 ^ m ∧ t.2.2.1 < 2 ^ m ∧ t.2.2.2 < 2 ^ m := by
  simp only [tokenBits, prodBitEncoding_size] at h
  exact ⟨lt_two_pow_of_size_le (by omega), lt_two_pow_of_size_le (by omega), lt_two_pow_of_size_le (by omega),
    lt_two_pow_of_size_le (by omega)⟩

/-- An expression of bit size at most `m` has all numbers below `2 ^ m`. -/
theorem expr_nums_of_size {e : Expr} {m : ℕ} (h : exprBits.size e ≤ m) : e.NumbersBelow (2 ^ m) := by
  intro t ht
  have ht' : tokenBits.size t ≤ m := by
    have := elementSize_le_listBitEncodingSize tokenBits ht
    exact this.trans (by change (listBitEncoding tokenBits).size e.serialize ≤ m at h; exact h)
  obtain ⟨a, b, c, d⟩ := token_lt_of_size ht'
  exact ⟨a.le, b.le, c.le, d.le⟩

/-- The node count of an expression is at most its bit size. -/
theorem nodeCount_le_exprSize (e : Expr) : e.nodeCount ≤ exprBits.size e := by
  rw [← length_serialize]
  exact length_le_listBitEncodingSize tokenBits e.serialize

/-- An optional number of bit size at most `m` is below `2 ^ m`. -/
theorem optLe_of_size {o : Option ℕ} {m : ℕ} (h : optNB.size o ≤ m) : OptLe (2 ^ m) o := by
  intro ω hω
  subst hω
  rw [optionBitEncoding_size_some] at h
  have e : NB.size ω = natBitEncoding.size ω := rfl
  exact (lt_two_pow_of_size_le (by omega)).le

section Ledger

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- The absolute value of an integer is below two to its bit size. -/
theorem natAbs_lt_two_pow_intSize (z : ℤ) : z.natAbs < 2 ^ intBitEncoding.size z := by
  cases z with
  | ofNat n =>
    rw [intBitEncoding_size_ofNat]
    have h := Nat.lt_size_self n
    have e : (Computability.encodeNat n).length = Nat.size n := by
      rw [← natBitEncoding_size_eq_natSize]; rfl
    rw [e, pow_succ]
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc n =>
    rw [intBitEncoding_size_negSucc]
    have h := Nat.lt_size_self n
    have e : (Computability.encodeNat n).length = Nat.size n := by
      rw [← natBitEncoding_size_eq_natSize]; rfl
    rw [e, pow_succ]
    simp only [Int.natAbs_negSucc]
    omega

/-- The magnitude of a ledger is below two to one more than its bit size. -/
theorem ledgerMagnitude_lt_size (u : ScalarLedger G k) :
    ledgerMagnitude u < 2 ^ ((scalarLedgerBits G k).size u + 1) := by
  have hpos : 0 < 2 ^ ((scalarLedgerBits G k).size u + 1) := by positivity
  have hsup : ledgerMagnitude u ≤ 2 ^ ((scalarLedgerBits G k).size u + 1) - 1 := by
    apply Finset.sup_le
    intro i _
    have hz := natAbs_lt_two_pow_intSize (u.2.toAdd i)
    have hrow : intBitEncoding.size (u.2.toAdd i) ≤ (integerVectorEncoding k).size u.2.toAdd := by
      unfold BitEncoding.size
      rw [integerVector_encode_eq_list]
      change intBitEncoding.size (u.2.toAdd i) ≤ (listBitEncoding intBitEncoding).size (List.ofFn u.2.toAdd)
      exact elementSize_le_listBitEncodingSize intBitEncoding (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hled : (integerVectorEncoding k).size u.2.toAdd ≤ (scalarLedgerBits G k).size u := by
      change (integerVectorEncoding k).size u.2.toAdd ≤
        (prodBitEncoding (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)).size (u.1, u.2.toAdd)
      rw [prodBitEncoding_size]
      dsimp only
      omega
    have : 2 ^ intBitEncoding.size (u.2.toAdd i) ≤ 2 ^ ((scalarLedgerBits G k).size u + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- The bits of the torsion tag of a ledger. -/
def ledC (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] : ℕ :=
  2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) + 1

/-- A ledger of magnitude at most `A` has bit size bounded in terms of the size of `A`. -/
theorem ledgerSize_le (u : ScalarLedger G k) {A : ℕ} (hA : ledgerMagnitude u ≤ A) :
    (scalarLedgerBits G k).size u ≤ ledC G + 2 * (k * (Nat.size A + 2) + 1) := by
  have h := scalarLedgerBits_size_le u
  have hs : Nat.size (ledgerMagnitude u) ≤ Nat.size A := Nat.size_le_size hA
  have : k * (Nat.size (ledgerMagnitude u) + 2) ≤ k * (Nat.size A + 2) := Nat.mul_le_mul_left _ (by omega)
  unfold ledC
  omega

/-- The bit size of a node with a ledger is the sum of the sizes of its components with their
framing bits. -/
theorem nodeLB_size (row : List (ℕ × Bool)) (map : Expr) (fb fa : Option ℕ) (u : ScalarLedger G k) :
    (nodeLB G k).size (row, (map, (fb, (fa, u)))) = 2 * (listBitEncoding PortB).size row + 1 +
      (2 * exprBits.size map + 1 + (2 * optNB.size fb + 1 + (2 * optNB.size fa + 1 +
        (scalarLedgerBits G k).size u))) := by
  simp only [prodBitEncoding_size]

/-- **A node of size at most `m`**: its numbers are below `2 ^ m`, its row, constructors and ledger magnitude below
`2 ^ (m + 1)`. -/
theorem nodeBounds_of_size {x : NodeL G k} {m : ℕ} (h : (nodeLB G k).size x ≤ m) :
    NodeNums (2 ^ m) x ∧ x.1.length ≤ m ∧ x.2.1.nodeCount ≤ m ∧ ledgerMagnitude x.2.2.2.2 < 2 ^ (m + 1) := by
  obtain ⟨row, map, fb, fa, u⟩ := x
  rw [nodeLB_size] at h
  have hrow : (listBitEncoding PortB).size row ≤ m := by omega
  have hmap : exprBits.size map ≤ m := by omega
  have hfb : optNB.size fb ≤ m := by omega
  have hfa : optNB.size fa ≤ m := by omega
  have hu : (scalarLedgerBits G k).size u ≤ m := by omega
  refine ⟨⟨fun q hq => (port_lt_of_size ((elementSize_le_listBitEncodingSize PortB hq).trans hrow)).le,
    expr_nums_of_size hmap, optLe_of_size hfb, optLe_of_size hfa⟩,
    (length_le_listBitEncodingSize PortB row).trans hrow, (nodeCount_le_exprSize map).trans hmap, ?_⟩
  have := ledgerMagnitude_lt_size u
  have : 2 ^ ((scalarLedgerBits G k).size u + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  dsimp only
  omega

end Ledger

/-! ## The bounds of a context from its size -/

section Ctx

variable (tab : FuseTables)

/-- **The constant of the tables**: the letters of the vacua, the transport label, the labels of the adjoint products
and the vacua of the currents. -/
def tabConst : ℕ :=
  tab.vacLetters.length + tab.transportLabel + (tab.productAdjoint.map (·.2)).sum + (tab.vacuumOf.map (·.2)).sum + 5

/-- A context of bit size at most `m` has numbers below `2 ^ m` plus the table constant. -/
theorem ctxNums_of_size {c : FCtx} {m : ℕ} (h : fCtxBits.size c ≤ m) : CtxNums tab (2 ^ m + tabConst tab) c := by
  obtain ⟨n, codes, addrs, ents, tabs, ribs, lens⟩ := c
  simp only [prodBitEncoding_size] at h
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have e : NB.size n = natBitEncoding.size n := rfl
  have hn : natBitEncoding.size n ≤ m := by omega
  have haddrs : nsB.size addrs ≤ m := by omega
  have hribs : ribB.size ribs ≤ m := by omega
  have l₁ : (tab.productAdjoint.map (·.2)).sum ≤ tabConst tab := by unfold tabConst; omega
  have l₂ : (tab.vacuumOf.map (·.2)).sum ≤ tabConst tab := by unfold tabConst; omega
  refine ⟨by unfold tabConst; omega, ?_, fun a ha => ?_, fun r hr => ?_, by unfold tabConst; omega,
    fun r hr => ?_, fun r hr => ?_⟩
  · have := lt_two_pow_of_size_le hn
    dsimp only
    unfold tabConst
    omega
  · have := lt_two_pow_of_size_le ((elementSize_le_listBitEncodingSize NB ha).trans haddrs)
    omega
  · have hr' := (elementSize_le_listBitEncodingSize (prodBitEncoding NB NB) hr).trans hribs
    rw [prodBitEncoding_size] at hr'
    have e2 : NB.size r.2 = natBitEncoding.size r.2 := rfl
    have := lt_two_pow_of_size_le (v := r.2) (m := m) (by omega)
    omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : (ℕ × ℕ) × ℕ => r.2) hr)
    omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : ℕ × ℕ => r.2) hr)
    omega

end Ctx

/-! ## The size of a node -/

section NodeSize

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- A port with address at most `B` has bit size at most `2 size B + 2`. -/
theorem portSize_le {q : ℕ × Bool} {B : ℕ} (h : q.1 ≤ B) : PortB.size q ≤ 2 * Nat.size B + 2 := by
  rw [prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size]
  have := Nat.size_le_size h
  omega

/-- An optional number at most `B` has bit size at most `size B + 1`. -/
theorem optSize_le {o : Option ℕ} {B : ℕ} (h : OptLe B o) : optNB.size o ≤ Nat.size B + 1 := by
  cases o with
  | none => rw [optionBitEncoding_size_none]; omega
  | some ω =>
    rw [optionBitEncoding_size_some, natBitEncoding_size_eq_natSize]
    have := Nat.size_le_size (h ω rfl)
    omega

/-- **The size of a node** from its ports, its constructors, the bound of its numbers and of its ledger. -/
theorem nodeSize_le {x : NodeL G k} {B R N A : ℕ} (hn : NodeNums B x) (hR : x.1.length ≤ R)
    (hN : x.2.1.nodeCount ≤ N) (hA : ledgerMagnitude x.2.2.2.2 ≤ A) :
    (nodeLB G k).size x ≤ 2 * (2 * (R * (2 * Nat.size B + 3) + 1)) + 1 +
      (2 * (2 * (N * (7 * Nat.size B + 4) + 1)) + 1 +
        (2 * (Nat.size B + 1) + 1 + (2 * (Nat.size B + 1) + 1 + (ledC G + 2 * (k * (Nat.size A + 2) + 1))))) := by
  obtain ⟨row, map, fb, fa, u⟩ := x
  obtain ⟨hp, hm, hb, ha⟩ := hn
  rw [nodeLB_size]
  have hrow := listBitEncoding_size_le PortB row (2 * Nat.size B + 2) fun q hq => portSize_le (hp q hq)
  have hrow' : row.length * (2 * Nat.size B + 2 + 1) ≤ R * (2 * Nat.size B + 3) :=
    Nat.mul_le_mul hR (by omega)
  have hmap := expr_size_le map hm
  have hmap' : map.nodeCount * (7 * Nat.size B + 4) ≤ N * (7 * Nat.size B + 4) := Nat.mul_le_mul_right _ hN
  have hfb := optSize_le hb
  have hfa := optSize_le ha
  have hu := ledgerSize_le u hA
  dsimp only at hrow hR hN hA hu hfb hfa ⊢
  omega

end NodeSize

/-! ## The cap of the rotation -/

section RotCap

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- **The constant of the caps**: the bits of the constant of the tables and of the ledgers of the tables, the rank of
the ledgers and the bits of their torsion tags. -/
def capT : ℕ := Nat.size (tabConst tab) + Nat.size (20 * ltMag lt + 1) + k + ledC G + 4

omit [Fintype (CommGroup.torsion G)] in
/-- A number bound on a node holds for every larger bound. -/
theorem NodeNums.mono {B B' : ℕ} {x : NodeL G k} (h : NodeNums B x) (hB : B ≤ B') : NodeNums B' x :=
  ⟨fun q hq => (h.1 q hq).trans hB, fun t ht => ⟨(h.2.1 t ht).1.trans hB, (h.2.1 t ht).2.1.trans hB,
    (h.2.1 t ht).2.2.1.trans hB, (h.2.1 t ht).2.2.2.trans hB⟩,
    fun ω hω => (h.2.2.1 ω hω).trans hB, fun ω hω => (h.2.2.2 ω hω).trans hB⟩

/-- An arithmetic bound used for the size cap of a step. -/
theorem cap_arith {S T b a R N L kk : ℕ} (hS : 1 ≤ S) (hT : 1 ≤ T) (hb : b ≤ S * T) (ha : a ≤ S * T) (hR : R ≤ S)
    (hN : N ≤ 67 * S ^ 2) (hL : L ≤ T) (hk : kk ≤ T) :
    2 * (2 * (R * (2 * b + 3) + 1)) + 1 + (2 * (2 * (N * (7 * b + 4) + 1)) + 1 +
      (2 * (b + 1) + 1 + (2 * (b + 1) + 1 + (L + 2 * (kk * (a + 2) + 1))))) ≤ 4000 * (S ^ 3 * T ^ 2) := by
  have hST : 1 ≤ S * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p₁ : R * (2 * b + 3) ≤ 5 * (S ^ 2 * T) := by
    calc R * (2 * b + 3) ≤ S * (2 * (S * T) + 3) := Nat.mul_le_mul hR (by omega)
      _ = 2 * (S ^ 2 * T) + 3 * S := by ring
      _ ≤ 5 * (S ^ 2 * T) := by
        have : S ≤ S ^ 2 * T := by
          calc S = S * 1 * 1 := by ring
            _ ≤ S * S * T := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) hT
            _ = S ^ 2 * T := by ring
        omega
  have p₂ : N * (7 * b + 4) ≤ 737 * (S ^ 3 * T) := by
    calc N * (7 * b + 4) ≤ 67 * S ^ 2 * (7 * (S * T) + 4) := Nat.mul_le_mul hN (by omega)
      _ ≤ 67 * S ^ 2 * (11 * (S * T)) := Nat.mul_le_mul_left _ (by omega)
      _ = 737 * (S ^ 3 * T) := by ring
  have p₃ : kk * (a + 2) ≤ 3 * (S * T ^ 2) := by
    calc kk * (a + 2) ≤ T * (S * T + 2) := Nat.mul_le_mul hk (by omega)
      _ ≤ T * (3 * (S * T)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3 * (S * T ^ 2) := by ring
  have m₁ : S ^ 2 * T ≤ S ^ 3 * T ^ 2 := by
    calc S ^ 2 * T = S ^ 2 * T * 1 := by ring
      _ ≤ S ^ 2 * T * (S * T) := Nat.mul_le_mul_left _ hST
      _ = S ^ 3 * T ^ 2 := by ring
  have m₂ : S ^ 3 * T ≤ S ^ 3 * T ^ 2 := by
    calc S ^ 3 * T = S ^ 3 * T * 1 := by ring
      _ ≤ S ^ 3 * T * T := Nat.mul_le_mul_left _ hT
      _ = S ^ 3 * T ^ 2 := by ring
  have m₃ : S * T ≤ S ^ 2 * T := by
    calc S * T = S * T * 1 := by ring
      _ ≤ S * T * S := Nat.mul_le_mul_left _ hS
      _ = S ^ 2 * T := by ring
  have m₄ : S * T ^ 2 ≤ S ^ 3 * T ^ 2 := by
    calc S * T ^ 2 = S * T ^ 2 * 1 := by ring
      _ ≤ S * T ^ 2 * S ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hS)
      _ = S ^ 3 * T ^ 2 := by ring
  have m₅ : T ≤ S * T := Nat.le_mul_of_pos_left T hS
  have one : 1 ≤ S ^ 3 * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- A size bound in terms of `s` gives a bound by `(s + 1)` times the cap. -/
theorem size_le_mul_capT {s : ℕ} {B : ℕ} (hB : Nat.size B ≤ s + Nat.size (tabConst tab) + 1) :
    Nat.size B ≤ (s + 1) * capT tab lt := by
  unfold capT
  nlinarith

/-- **The cap of the rotation**: the node after `j ≤ s` rotations of a node of size at most `s` in a context of size at
most `s` has size at most a constant of the tables times `(s + 1) ^ 3`. -/
theorem rotKL_cap (c : FCtx) (x : NodeL G k) (j s : ℕ) (hx : (nodeLB G k).size x ≤ s) (hc : fCtxBits.size c ≤ s)
    (hj : j ≤ s) : (nodeLB G k).size (rotKL tab lt c j x) ≤ 4000 * ((s + 1) ^ 3 * capT tab lt ^ 2) := by
  obtain ⟨nums, hR, hN, hA⟩ := nodeBounds_of_size hx
  have hcn := ctxNums_of_size tab hc
  have numsB : NodeNums (2 ^ s + tabConst tab) x := nums.mono (by omega)
  have nums' := hcn.rotKL_nums lt j x numsB
  have R' : (rotKL tab lt c j x).1.length ≤ s + 1 := by rw [rotKL_length]; omega
  have N' := rotKL_size tab lt c j x
  have N'' : (rotKL tab lt c j x).2.1.nodeCount ≤ 67 * (s + 1) ^ 2 := by
    have : j * (2 * x.1.length + 64) ≤ s * (2 * s + 64) := Nat.mul_le_mul hj (by omega)
    nlinarith
  have A' := rotKL_mag tab lt c j x
  have hjL : 4 * ltMag lt * j ≤ 2 ^ (s + 1) * (4 * ltMag lt) := by
    have h₁ := self_lt_two_pow s
    have h₂ : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have : j ≤ 2 ^ (s + 1) := by omega
    nlinarith
  have A'' : ledgerMagnitude (rotKL tab lt c j x).2.2.2.2 ≤ 2 ^ (s + 1) * (4 * ltMag lt + 1) := by
    have : 2 ^ (s + 1) * (4 * ltMag lt + 1) = 2 ^ (s + 1) * (4 * ltMag lt) + 2 ^ (s + 1) := by ring
    omega
  have hsize := nodeSize_le nums' R' N'' A''
  have hb : Nat.size (2 ^ s + tabConst tab) ≤ (s + 1) * capT tab lt :=
    size_le_mul_capT tab lt (size_two_pow_add_le s (tabConst tab))
  have ha : Nat.size (2 ^ (s + 1) * (4 * ltMag lt + 1)) ≤ (s + 1) * capT tab lt := by
    have h₁ := size_two_pow_mul_le (s + 1) (4 * ltMag lt + 1)
    have h₂ : Nat.size (4 * ltMag lt + 1) ≤ Nat.size (20 * ltMag lt + 1) := Nat.size_le_size (by omega)
    unfold capT
    nlinarith
  have hL : ledC G ≤ capT tab lt := by unfold capT; omega
  have hk : k ≤ capT tab lt := by unfold capT; omega
  have hT : 1 ≤ capT tab lt := by unfold capT; omega
  have key := cap_arith (S := s + 1) (by omega) hT hb ha (le_refl _) (le_refl _) hL hk
  omega

end RotCap

/-! ## The caps of the elimination and of the closing -/

section ListCaps

variable (tab : FuseTables) {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (lt : ScaleLedgers G k)

/-- An arithmetic bound used for the size cap of a step with cubic node count. -/
theorem cap_arith4 {S T b a R N L kk : ℕ} (hS : 1 ≤ S) (hT : 1 ≤ T) (hb : b ≤ S * T) (ha : a ≤ 3 * (S * T))
    (hR : R ≤ S) (hN : N ≤ 301 * S ^ 3) (hL : L ≤ T) (hk : kk ≤ T) :
    2 * (2 * (R * (2 * b + 3) + 1)) + 1 + (2 * (2 * (N * (7 * b + 4) + 1)) + 1 +
      (2 * (b + 1) + 1 + (2 * (b + 1) + 1 + (L + 2 * (kk * (a + 2) + 1))))) ≤ 13300 * (S ^ 4 * T ^ 2) := by
  have hST : 1 ≤ S * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p₁ : R * (2 * b + 3) ≤ 5 * (S ^ 2 * T) := by
    calc R * (2 * b + 3) ≤ S * (2 * (S * T) + 3) := Nat.mul_le_mul hR (by omega)
      _ = 2 * (S ^ 2 * T) + 3 * S := by ring
      _ ≤ 5 * (S ^ 2 * T) := by
        have : S ≤ S ^ 2 * T := by
          calc S = S * 1 * 1 := by ring
            _ ≤ S * S * T := Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) hT
            _ = S ^ 2 * T := by ring
        omega
  have p₂ : N * (7 * b + 4) ≤ 3311 * (S ^ 4 * T) := by
    calc N * (7 * b + 4) ≤ 301 * S ^ 3 * (7 * (S * T) + 4) := Nat.mul_le_mul hN (by omega)
      _ ≤ 301 * S ^ 3 * (11 * (S * T)) := Nat.mul_le_mul_left _ (by omega)
      _ = 3311 * (S ^ 4 * T) := by ring
  have p₃ : kk * (a + 2) ≤ 5 * (S * T ^ 2) := by
    calc kk * (a + 2) ≤ T * (3 * (S * T) + 2) := Nat.mul_le_mul hk (by omega)
      _ ≤ T * (5 * (S * T)) := Nat.mul_le_mul_left _ (by omega)
      _ = 5 * (S * T ^ 2) := by ring
  have one : 1 ≤ S ^ 4 * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have m₁ : S ^ 2 * T ≤ S ^ 4 * T ^ 2 := by
    calc S ^ 2 * T = S ^ 2 * T * 1 := by ring
      _ ≤ S ^ 2 * T * (S ^ 2 * T) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
      _ = S ^ 4 * T ^ 2 := by ring
  have m₂ : S ^ 4 * T ≤ S ^ 4 * T ^ 2 := by
    calc S ^ 4 * T = S ^ 4 * T * 1 := by ring
      _ ≤ S ^ 4 * T * T := Nat.mul_le_mul_left _ hT
      _ = S ^ 4 * T ^ 2 := by ring
  have m₃ : S * T ≤ S ^ 2 * T := by
    calc S * T = S * T * 1 := by ring
      _ ≤ S * T * S := Nat.mul_le_mul_left _ hS
      _ = S ^ 2 * T := by ring
  have m₄ : S * T ^ 2 ≤ S ^ 4 * T ^ 2 := by
    calc S * T ^ 2 = S * T ^ 2 * 1 := by ring
      _ ≤ S * T ^ 2 * S ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hS)
      _ = S ^ 4 * T ^ 2 := by ring
  have m₅ : T ≤ S * T := Nat.le_mul_of_pos_left T hS
  omega

/-- **The cap of the elimination**: the nodes after `j ≤ s` steps of the elimination of nodes of total size at most `s`
in a context of size at most `s` have total size at most a constant of the tables times `(s + 1) ^ 5`. -/
theorem eliminateL_cap (c : FCtx) (start : List (NodeL G k)) (j s : ℕ) (hst : (nodesLB G k).size start ≤ s)
    (hc : fCtxBits.size c ≤ s) (hj : j ≤ s) :
    (nodesLB G k).size (eliminateL tab lt c j start) ≤ 30000 * ((s + 1) ^ 5 * capT tab lt ^ 2) := by
  have hx : ∀ x ∈ start, (nodeLB G k).size x ≤ s := fun x hx =>
    (elementSize_le_listBitEncodingSize (nodeLB G k) hx).trans hst
  have hcn := ctxNums_of_size tab hc
  have numsB : ∀ x ∈ start, NodeNums (2 ^ s + tabConst tab) x := fun x hx' =>
    (nodeBounds_of_size (hx x hx')).1.mono (by omega)
  have nums := hcn.eliminateL_nums lt j start numsB
  have hP : lPorts start ≤ s := by
    have := CompileProg.sum_le_listSize (nodeLB G k) (fun x => x.1.length) (fun x => by
      obtain ⟨row, q⟩ := x
      show row.length ≤ (prodBitEncoding (listBitEncoding PortB) (payLB G k)).size (row, q)
      rw [prodBitEncoding_size]
      have := length_le_listBitEncodingSize PortB row
      dsimp only
      omega) start
    exact (Nat.le_add_right _ _).trans (this.trans hst)
  have hS : lSize start ≤ s := by
    have := CompileProg.sum_le_listSize (nodeLB G k) (fun x => x.2.1.nodeCount) (fun x => by
      obtain ⟨row, map, rest⟩ := x
      show map.nodeCount ≤ (prodBitEncoding (listBitEncoding PortB) (payLB G k)).size (row, (map, rest))
      simp only [prodBitEncoding_size]
      have := nodeCount_le_exprSize map
      omega) start
    exact (Nat.le_add_right _ _).trans (this.trans hst)
  have hlen : start.length ≤ s := (length_le_listBitEncodingSize (nodeLB G k) start).trans hst
  obtain ⟨bp, bs, bl⟩ := eliminateL_bound tab lt c j start
  have hmag : ∀ x ∈ start, ledgerMagnitude x.2.2.2.2 ≤ 2 ^ (s + 1) := fun x hx' =>
    (nodeBounds_of_size (hx x hx')).2.2.2.le
  have mag := eliminateL_mag tab lt c s j start (2 ^ (s + 1)) hP hmag
  set T := capT tab lt with hT
  have T1 : 1 ≤ T := by rw [hT]; unfold capT; omega
  -- the bound of every node
  have node : ∀ x ∈ eliminateL tab lt c j start, (nodeLB G k).size x ≤ 13300 * ((s + 1) ^ 4 * T ^ 2) := by
    intro x hx'
    have xR : x.1.length ≤ s + 1 := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : NodeL G k => x.1.length) hx')
      unfold lPorts at bp hP
      omega
    have xN : x.2.1.nodeCount ≤ 301 * (s + 1) ^ 3 := by
      have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : NodeL G k => x.2.1.nodeCount) hx')
      unfold lSize at bs
      have h2 : j * (300 * (lPorts start + 1) ^ 2) ≤ s * (300 * (s + 1) ^ 2) :=
        Nat.mul_le_mul hj (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
      have h3 : s * (300 * (s + 1) ^ 2) + s ≤ 301 * (s + 1) ^ 3 := by nlinarith
      unfold lSize at hS
      omega
    have xA : ledgerMagnitude x.2.2.2.2 ≤ 2 ^ (3 * s + 2) * (20 * ltMag lt + 1) := by
      have m := mag x hx'
      have st : stepMag lt s ≤ (s + 1) * (20 * ltMag lt) := by unfold stepMag; nlinarith
      have p1 : 2 ^ j ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hj
      have p2 : s + 1 ≤ 2 ^ (s + 1) := (self_lt_two_pow (s + 1)).le
      have p3 : 2 ^ (s + 1) + stepMag lt s ≤ 2 ^ (s + 1) * (20 * ltMag lt + 1) := by
        have : (s + 1) * (20 * ltMag lt) ≤ 2 ^ (s + 1) * (20 * ltMag lt) := Nat.mul_le_mul_right _ p2
        nlinarith
      have p4 : 2 ^ j * (2 ^ (s + 1) + stepMag lt s) ≤ 2 ^ s * (2 ^ (s + 1) * (20 * ltMag lt + 1)) :=
        Nat.mul_le_mul p1 p3
      have p5 : 2 ^ s * (2 ^ (s + 1) * (20 * ltMag lt + 1)) ≤ 2 ^ (3 * s + 2) * (20 * ltMag lt + 1) := by
        have : 2 ^ s * 2 ^ (s + 1) ≤ 2 ^ (3 * s + 2) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      omega
    have hsize := nodeSize_le (nums x hx') xR xN xA
    have hb : Nat.size (2 ^ s + tabConst tab) ≤ (s + 1) * T :=
      size_le_mul_capT tab lt (size_two_pow_add_le s (tabConst tab))
    have ha : Nat.size (2 ^ (3 * s + 2) * (20 * ltMag lt + 1)) ≤ 3 * ((s + 1) * T) := by
      have h₁ := size_two_pow_mul_le (3 * s + 2) (20 * ltMag lt + 1)
      rw [hT]
      unfold capT
      nlinarith
    have hL : ledC G ≤ T := by rw [hT]; unfold capT; omega
    have hk : k ≤ T := by rw [hT]; unfold capT; omega
    have key := cap_arith4 (S := s + 1) (by omega) T1 hb ha (le_refl _) (le_refl _) hL hk
    omega
  have hl := listBitEncoding_size_le (nodeLB G k) _ _ node
  have hlen' : (eliminateL tab lt c j start).length * (13300 * ((s + 1) ^ 4 * T ^ 2) + 1) ≤
      (s + 1) * (13301 * ((s + 1) ^ 4 * T ^ 2)) := by
    have one : 1 ≤ (s + 1) ^ 4 * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact Nat.mul_le_mul (by omega) (by omega)
  have e : (s + 1) * (13301 * ((s + 1) ^ 4 * T ^ 2)) = 13301 * ((s + 1) ^ 5 * T ^ 2) := by ring
  have one : 1 ≤ (s + 1) ^ 5 * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have eN : (nodesLB G k).size (eliminateL tab lt c j start) =
      (listBitEncoding (nodeLB G k)).size (eliminateL tab lt c j start) := rfl
  omega

/-- **The cap of the closing**: the juxtaposition of at most `s` nodes of size at most `s`, with at most `s` ports and
constructors in all, in a context of size at most `s`, has size at most a constant of the tables times `(s + 1) ^ 4`. -/
theorem closeL_cap (c : FCtx) (ys : List (NodeL G k)) (s : ℕ) (hx : ∀ x ∈ ys, (nodeLB G k).size x ≤ s)
    (hP : lPorts ys ≤ s) (hS : lSize ys ≤ s) (hlen : ys.length ≤ s) (hc : fCtxBits.size c ≤ s) :
    (nodeLB G k).size (closeL tab lt c ys) ≤ 13300 * ((s + 1) ^ 4 * capT tab lt ^ 2) := by
  have hcn := ctxNums_of_size tab hc
  have numsB : ∀ x ∈ ys, NodeNums (2 ^ s + tabConst tab) x := fun x hx' =>
    (nodeBounds_of_size (hx x hx')).1.mono (by omega)
  have nums := hcn.closeL_nums lt ys numsB
  have hmag : ∀ x ∈ ys, ledgerMagnitude x.2.2.2.2 ≤ 2 ^ (s + 1) := fun x hx' =>
    (nodeBounds_of_size (hx x hx')).2.2.2.le
  have mag := closeL_mag tab lt c ys (2 ^ (s + 1)) hmag
  set T := capT tab lt with hT
  have T1 : 1 ≤ T := by rw [hT]; unfold capT; omega
  have xR : (closeL tab lt c ys).1.length ≤ s + 1 := by rw [closeL_length]; omega
  have xN : (closeL tab lt c ys).2.1.nodeCount ≤ 301 * (s + 1) ^ 3 := by
    have h1 := closeL_size tab lt c ys
    have h2 : 165 * (s + 1) ≤ 301 * (s + 1) ^ 3 := by
      have := Nat.le_self_pow (n := 3) (by norm_num) (s + 1)
      omega
    omega
  have xA : ledgerMagnitude (closeL tab lt c ys).2.2.2.2 ≤ 2 ^ (2 * s + 1) * (20 * ltMag lt + 1) := by
    have p1 : ys.length * (2 ^ (s + 1) + 12 * ltMag lt) ≤ s * (2 ^ (s + 1) + 12 * ltMag lt) :=
      Nat.mul_le_mul_right _ hlen
    have p2 : s ≤ 2 ^ s := (self_lt_two_pow s).le
    have p3 : s * (2 ^ (s + 1) + 12 * ltMag lt) ≤ 2 ^ s * (2 ^ (s + 1) * (12 * ltMag lt + 1)) := by
      have : 2 ^ (s + 1) + 12 * ltMag lt ≤ 2 ^ (s + 1) * (12 * ltMag lt + 1) := by
        have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
        nlinarith
      exact Nat.mul_le_mul p2 this
    have p4 : 2 ^ s * (2 ^ (s + 1) * (12 * ltMag lt + 1)) ≤ 2 ^ (2 * s + 1) * (20 * ltMag lt + 1) := by
      have e4 : 2 ^ s * (2 ^ (s + 1) * (12 * ltMag lt + 1)) = 2 ^ (2 * s + 1) * (12 * ltMag lt + 1) := by ring
      rw [e4]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hsize := nodeSize_le nums xR xN xA
  have hb : Nat.size (2 ^ s + tabConst tab) ≤ (s + 1) * T :=
    size_le_mul_capT tab lt (size_two_pow_add_le s (tabConst tab))
  have ha : Nat.size (2 ^ (2 * s + 1) * (20 * ltMag lt + 1)) ≤ 3 * ((s + 1) * T) := by
    have h₁ := size_two_pow_mul_le (2 * s + 1) (20 * ltMag lt + 1)
    rw [hT]
    unfold capT
    nlinarith
  have hL : ledC G ≤ T := by rw [hT]; unfold capT; omega
  have hk : k ≤ T := by rw [hT]; unfold capT; omega
  have key := cap_arith4 (S := s + 1) (by omega) T1 hb ha (le_refl _) (le_refl _) hL hk
  omega

end ListCaps

end SymPlGH.Record.Direct.CoreProg
