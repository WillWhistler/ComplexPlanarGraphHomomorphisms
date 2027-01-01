module

public import SymPlGH.Paper.Section14RecordRunSelect
public import SymPlGH.Paper.Section14RecordPlusRunInv
public import SymPlGH.Paper.Section14RecordProgramBitsLower

/-!
# The bits and the fixed scalars of the records of the run (proof of Lemma 14.23)

A move keeps the records of the run small (`MoveSpecSize`): the width grows by at most `a (|G| + 1)²`, and for a
number of bits `b ≥ a (|G| + 1)²` that bounds the program and expression nodes of the record and the bits of its
numbers, the numbers of the new record have at most `b + a (|G| + 1)` bits. A move writes no new fixed scalar beyond
the first `m` (`MoveSpecScalars`). Along the run (`runMoves_size`, `runMoves_scalars`) the program and expression nodes
stay within the counts of the run (`RunState`), every record has width at most the width of the entrance and
`|G| a (|G| + 1)²`, and numbers of at most `|G| a (|G| + 1)` bits more than a bound for the entrance
(`recordRun_small`). With the entrance written by a machine and `|G|` at most its width, the records have polynomially
many bits in the size of the input (`recordRun_size`); their fixed scalars stay among the first `M`
(`recordRun_scalars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Complexity SymPlGH.Complexity.Structured

section Clauses

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} (D : FramedProductData P R)
  (K : RecordKit) (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **A move keeps the records small** with the constant `a`: from a record of the run, the width grows by at most
`a (|G| + 1)²`; and for a number of bits `b ≥ a (|G| + 1)²` that bounds the program and expression nodes of the
record and the bits of its numbers, the numbers of the new record have at most `b + a (|G| + 1)` bits. -/
def MoveSpecSize (kind : MoveKind) (op : Record → ℕ → Option Record) (a : ℕ) : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d → op r d = some r' →
    r'.width ≤ r.width + a * (gsize D x + 1) ^ 2 ∧
      ∀ b, a * (gsize D x + 1) ^ 2 ≤ b → r.programNodes ≤ b → r.exprNodes ≤ b →
        (∀ t ∈ r.tokens, t < 2 ^ b) → ∀ t ∈ r'.tokens, t < 2 ^ (b + a * (gsize D x + 1))

/-- **A move writes no fixed scalar beyond the first `m`**: every node `scalar c a` of the new record is a node of the
old record or has `c < m`. -/
def MoveSpecScalars (kind : MoveKind) (op : Record → ℕ → Option Record) (m : ℕ) : Prop :=
  ∀ (x : Input D) (r r' : Record) (d : ℕ), Holds D K Kt letters decs PM x r → Applies r kind d → op r d = some r' →
    ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → e ∈ r.exprs ∨ c < m

variable {D K Kt letters decs PM}

theorem MoveSpecSize.mono {kind : MoveKind} {op : Record → ℕ → Option Record} {a a' : ℕ}
    (h : MoveSpecSize D K Kt letters decs PM kind op a) (ha : a ≤ a') :
    MoveSpecSize D K Kt letters decs PM kind op a' := by
  intro x r r' d hH hA hop
  obtain ⟨h1, h2⟩ := h x r r' d hH hA hop
  have hle : a * (gsize D x + 1) ^ 2 ≤ a' * (gsize D x + 1) ^ 2 := Nat.mul_le_mul_right _ ha
  have hle' : a * (gsize D x + 1) ≤ a' * (gsize D x + 1) := Nat.mul_le_mul_right _ ha
  refine ⟨by omega, fun b hb hp he ht t htm => ?_⟩
  exact (h2 b (hle.trans hb) hp he ht t htm).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem MoveSpecScalars.mono {kind : MoveKind} {op : Record → ℕ → Option Record} {m m' : ℕ}
    (h : MoveSpecScalars D K Kt letters decs PM kind op m) (hm : m ≤ m') :
    MoveSpecScalars D K Kt letters decs PM kind op m' := by
  intro x r r' d hH hA hop e he c a hea
  rcases h x r r' d hH hA hop e he c a hea with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by omega)

/-- One constant for the five moves. -/
theorem exists_moveSpecSize {ops : MoveKind → Record → ℕ → Option Record}
    (h : ∀ kind, ∃ a, MoveSpecSize D K Kt letters decs PM kind (ops kind) a) :
    ∃ a, ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) a := by
  choose f hf using h
  refine ⟨f .contraction + f .shadedBigon + f .unshadedBigon + f .shadedLeaf + f .unshadedLeaf, fun kind => ?_⟩
  refine (hf kind).mono ?_
  cases kind <;> omega

/-- One bound for the five moves. -/
theorem exists_moveSpecScalars {ops : MoveKind → Record → ℕ → Option Record}
    (h : ∀ kind, ∃ m, MoveSpecScalars D K Kt letters decs PM kind (ops kind) m) :
    ∃ m, ∀ kind, MoveSpecScalars D K Kt letters decs PM kind (ops kind) m := by
  choose f hf using h
  refine ⟨f .contraction + f .shadedBigon + f .unshadedBigon + f .shadedLeaf + f .unshadedLeaf, fun kind => ?_⟩
  refine (hf kind).mono ?_
  cases kind <;> omega

end Clauses

/-! ## Along the moves -/

section Run

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Pd : PlusData} {Cat : PlusCatalogue Pd}
  {select : Record → Option (ℕ × ℕ)} {ops : MoveKind → Record → ℕ → Option Record}

/-- **The moves keep the records small**: from a record of the run after `k` moves and `j` steps, of width at most
`W + j a (|G| + 1)²` and numbers below `2 ^ (b₀ + j a (|G| + 1))`, every record written after `f` further steps has
width at most `W + (j + f) a (|G| + 1)²` and numbers below `2 ^ (b₀ + (j + f) a (|G| + 1))`, when `b₀` bounds the
program and expression nodes of the records of the run. -/
theorem runMoves_size (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    {a : ℕ} (hs : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) a) (x : Input D) (W b₀ : ℕ)
    (hb : a * (gsize D x + 1) ^ 2 ≤ b₀)
    (hp : 18 * edges D x + gsize D x * (83 * gsize D x + 32) ≤ b₀)
    (he : 33 * gsize D x + gsize D x * (7 * (36 * gsize D x + 20)) ≤ b₀) :
    ∀ (f k j : ℕ) (r : Record), RunState D K Kt letters decs PM Cat x k r →
      r.width ≤ W + j * (a * (gsize D x + 1) ^ 2) → (∀ t ∈ r.tokens, t < 2 ^ (b₀ + j * (a * (gsize D x + 1)))) →
      ∀ r' ∈ (runMoves select ops f r).1, r'.width ≤ W + (j + f) * (a * (gsize D x + 1) ^ 2) ∧
        ∀ t ∈ r'.tokens, t < 2 ^ (b₀ + (j + f) * (a * (gsize D x + 1))) := by
  intro f
  induction f with
  | zero => intro k j r _ _ _; simp [runMoves]
  | succ f ih =>
      intro k j r hst hw ht
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hd kind) hc ha hop
          obtain ⟨hw', ht'⟩ := hs kind x r r' d hst.1 ha hop
          have hw2 : r'.width ≤ W + (j + 1) * (a * (gsize D x + 1) ^ 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          obtain ⟨-, -, hcount, hprog, hexpr, -⟩ := hst
          have hEg : edges D x ≤ gsize D x := by simp [gsize]
          have hk : k ≤ gsize D x := by omega
          have hp' : r.programNodes ≤ b₀ + j * (a * (gsize D x + 1)) := by
            have : k * (83 * gsize D x + 32) ≤ gsize D x * (83 * gsize D x + 32) := Nat.mul_le_mul_right _ hk
            omega
          have he' : r.exprNodes ≤ b₀ + j * (a * (gsize D x + 1)) := by
            have : k * (7 * (36 * gsize D x + 20)) ≤ gsize D x * (7 * (36 * gsize D x + 20)) :=
              Nat.mul_le_mul_right _ hk
            omega
          have ht2 := ht' _ (by omega) hp' he' ht
          have ht3 : ∀ t ∈ r'.tokens, t < 2 ^ (b₀ + (j + 1) * (a * (gsize D x + 1))) := by
            intro t htm; rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact ht2 t htm
          have i1 := ih (k + 1) (j + 1) r' hst' hw2 ht3
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · refine ⟨hw2.trans ?_, fun t htm => (ht3 t htm).trans_le ?_⟩
            · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
            · exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
          · obtain ⟨h1, h2⟩ := i1 r'' hr''
            rw [show j + (f + 1) = j + 1 + f by omega]
            exact ⟨h1, h2⟩

/-- **The moves write no fixed scalar beyond the first `M`.** -/
theorem runMoves_scalars (hsel : SelectSpec D K Kt letters decs PM select)
    (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    {M : ℕ} (hs : ∀ kind, MoveSpecScalars D K Kt letters decs PM kind (ops kind) M) (x : Input D) :
    ∀ (f k : ℕ) (r : Record), RunState D K Kt letters decs PM Cat x k r →
      (∀ e ∈ r.exprs, ∀ c a, e = .scalar c a → c < M) →
      ∀ r' ∈ (runMoves select ops f r).1, ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → c < M := by
  intro f
  induction f with
  | zero => intro k r _ _; simp [runMoves]
  | succ f ih =>
      intro k r hst hsc
      rcases hselr : select r with _ | ⟨c, d⟩
      · simp [runMoves, hselr]
      · obtain ⟨kind, hcode, ha⟩ := hsel.1 r c d hselr
        have hkind : MoveKind.ofCode c = kind := by rw [← hcode, MoveKind.ofCode_code]
        rcases hop : ops kind r d with _ | r'
        · simp [runMoves, hselr, hkind, hop]
        · have hst' := hst.step (hm kind) (hmp kind) (hd kind) hc ha hop
          have hsc' : ∀ e ∈ r'.exprs, ∀ c a, e = .scalar c a → c < M := by
            intro e he c' a' hea
            rcases hs kind x r r' d hst.1 ha hop e he c' a' hea with h' | h'
            · exact hsc e h' c' a' hea
            · exact h'
          have i1 := ih (k + 1) r' hst' hsc'
          simp only [runMoves, hselr, hkind, hop]
          intro r'' hr''
          rcases List.mem_cons.1 hr'' with rfl | hr''
          · exact hsc'
          · exact i1 r'' hr''

theorem runState_of_entranceSpec {entrance : Input D → Record}
    (hent : EntranceSpec D K Kt letters decs PM Cat entrance) (hentT : ∀ x, ExprsTgtShape (entrance x).exprs)
    (x : Input D) : RunState D K Kt letters decs PM Cat x 0 (entrance x) := by
  obtain ⟨hH, hq, hcount, hp, he, hplus⟩ := hent x
  have := edges_pos x
  exact ⟨hH, by omega, by omega, by omega, by omega, fun h => by omega, hplus, hentT x⟩

/-! ## Along the run -/

/-- **Every record of the run is small**: its width is at most the width of the entrance and `|G| a (|G| + 1)²`, and
its numbers are below `2 ^ (b₀ + |G| a (|G| + 1))` for a number `b₀` of bits of the numbers of the entrance that
bounds `a (|G| + 1)²` and the program and expression nodes of the run. -/
theorem recordRun_small {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs) (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    {a : ℕ} (ha : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) a) (x : Input D) (b₀ : ℕ)
    (hb : a * (gsize D x + 1) ^ 2 ≤ b₀)
    (hp : 18 * edges D x + gsize D x * (83 * gsize D x + 32) ≤ b₀)
    (he : 33 * gsize D x + gsize D x * (7 * (36 * gsize D x + 20)) ≤ b₀)
    (h0 : ∀ t ∈ (entrance x).tokens, t < 2 ^ b₀) :
    ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      r.width ≤ (entrance x).width + gsize D x * (a * (gsize D x + 1) ^ 2) ∧
        ∀ t ∈ r.tokens, t < 2 ^ (b₀ + gsize D x * (a * (gsize D x + 1))) := by
  intro r hr
  have hE : edges D x / 2 ≤ gsize D x := (Nat.div_le_self _ _).trans (by simp [gsize])
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨Nat.le_add_right _ _, fun t ht => (h0 t ht).trans_le (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_add_right _ _))⟩
  · obtain ⟨h1, h2⟩ := runMoves_size (selectMove_spec D K Kt letters decs PM) hm hmp hd hc ha x
      (entrance x).width b₀ hb hp he (edges D x / 2) 0 0 (entrance x) (runState_of_entranceSpec hent hentT x)
      (by simp) (by simpa using h0) r hr
    refine ⟨h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), fun t htm =>
      (h2 t htm).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega)) _))⟩

theorem lt_two_pow_add (S y : ℕ) : 2 ^ S + y + 4 < 2 ^ (S + y + 4) := by
  have h0 : y + 3 < 2 ^ (y + 3) := Nat.lt_two_pow_self
  have h1 : y + 6 ≤ 2 ^ (y + 4) := by rw [pow_succ]; omega
  have h2 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  have h3 : 2 ^ S * (y + 6) ≤ 2 ^ S * 2 ^ (y + 4) := Nat.mul_le_mul_left _ h1
  have h4 : y + 4 ≤ 2 ^ S * (y + 4) := Nat.le_mul_of_pos_left _ h2
  have h5 : 2 ^ S * (y + 6) = 2 ^ S * (y + 4) + 2 * 2 ^ S := by ring
  rw [Nat.add_assoc S, pow_add]
  omega

theorem size_arith (Kr cW a c0 e0 s g S w L sz Nsz : ℕ) (hS : S ≤ c0 * (s + 1) ^ e0) (hg : g ≤ S + 1)
    (hw : w ≤ cW * (S + 1) + g * (a * (g + 1) ^ 2)) (hL : L ≤ 8 * w + 16) (hN : Nsz ≤ S + a * (g + 1) ^ 2 + 4)
    (hsz : sz ≤ Kr * L * (Nsz + 1)) :
    sz ≤ Kr * (8 * cW + 8 * a + 16) * (a + 6) * (c0 + 2) ^ 5 * (s + 1) ^ (5 * e0) := by
  set Q := c0 * (s + 1) ^ e0 + 2 with hQ
  have hQ1 : 1 ≤ Q := Nat.le_add_left _ _
  have hgQ : g + 1 ≤ Q := by omega
  have hSQ : S + 1 ≤ Q := by omega
  have hw' : w ≤ (cW + a) * Q ^ 3 := by
    have e1 : cW * (S + 1) ≤ cW * Q ^ 3 :=
      Nat.mul_le_mul_left _ (hSQ.trans (Nat.le_self_pow (by norm_num) Q))
    have e2 : g * (a * (g + 1) ^ 2) ≤ a * Q ^ 3 := by
      calc g * (a * (g + 1) ^ 2) ≤ (g + 1) * (a * (g + 1) ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ g)
        _ = a * (g + 1) ^ 3 := by ring
        _ ≤ a * Q ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgQ 3)
    have : (cW + a) * Q ^ 3 = cW * Q ^ 3 + a * Q ^ 3 := by ring
    omega
  have hL' : L ≤ (8 * cW + 8 * a + 16) * Q ^ 3 := by
    have h3 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ1
    have : (8 * cW + 8 * a + 16) * Q ^ 3 = 8 * ((cW + a) * Q ^ 3) + 16 * Q ^ 3 := by ring
    omega
  have hB : Nsz + 1 ≤ (a + 6) * Q ^ 2 := by
    have e1 : a * (g + 1) ^ 2 ≤ a * Q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgQ 2)
    have e2 : S + 1 ≤ Q ^ 2 := hSQ.trans (Nat.le_self_pow (by norm_num) Q)
    have e3 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ1
    have : (a + 6) * Q ^ 2 = a * Q ^ 2 + 6 * Q ^ 2 := by ring
    omega
  have hQ5 : Q ^ 5 ≤ (c0 + 2) ^ 5 * (s + 1) ^ (5 * e0) := by
    have hq : Q ≤ (c0 + 2) * (s + 1) ^ e0 := by
      have : 1 ≤ (s + 1) ^ e0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have : (c0 + 2) * (s + 1) ^ e0 = c0 * (s + 1) ^ e0 + 2 * (s + 1) ^ e0 := by ring
      omega
    calc Q ^ 5 ≤ ((c0 + 2) * (s + 1) ^ e0) ^ 5 := Nat.pow_le_pow_left hq 5
      _ = (c0 + 2) ^ 5 * (s + 1) ^ (5 * e0) := by rw [mul_pow, ← pow_mul, Nat.mul_comm e0 5]
  calc sz ≤ Kr * L * (Nsz + 1) := hsz
    _ ≤ Kr * ((8 * cW + 8 * a + 16) * Q ^ 3) * ((a + 6) * Q ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hL') hB
    _ = Kr * (8 * cW + 8 * a + 16) * (a + 6) * Q ^ 5 := by ring
    _ ≤ Kr * (8 * cW + 8 * a + 16) * (a + 6) * ((c0 + 2) ^ 5 * (s + 1) ^ (5 * e0)) := Nat.mul_le_mul_left _ hQ5
    _ = Kr * (8 * cW + 8 * a + 16) * (a + 6) * (c0 + 2) ^ 5 * (s + 1) ^ (5 * e0) := by ring

/-- **The records of the run have polynomially many bits** in the size of the input, when the entrance is written
by a machine and `|G|` is at most the width of the entrance. -/
theorem recordRun_size {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs) (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hs : ∀ kind, ∃ a, MoveSpecSize D K Kt letters decs PM kind (ops kind) a)
    (entProgram : Program (Input D) Record (InputBits D) recordData) (entProgram_run : ∀ x, entProgram.run x = entrance x)
    (hG : ∀ x, gsize D x ≤ (entrance x).width) :
    ∃ c e, ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records,
      recordData.size r ≤ c * ((InputBits D).size x + 1) ^ e := by
  obtain ⟨a₁, ha₁⟩ := exists_moveSpecSize hs
  have ha : ∀ kind, MoveSpecSize D K Kt letters decs PM kind (ops kind) (a₁ + 500) :=
    fun kind => (ha₁ kind).mono (Nat.le_add_right _ _)
  obtain ⟨cW, hcW⟩ : ∃ cW, ∀ r : Record, r.width ≤ cW * (recordData.size r + 1) := ⟨1, width_le_size⟩
  obtain ⟨Kr, hKr⟩ := recordData_size_le
  obtain ⟨c0, e0, h0⟩ := entProgram.outputSize
  refine ⟨Kr * (8 * cW + 8 * (2 * (a₁ + 500)) + 16) * (2 * (a₁ + 500) + 6) * (c0 + 2) ^ 5, 5 * e0,
    fun x r hr => ?_⟩
  have hEg : edges D x ≤ gsize D x := by simp [gsize]
  have hS : recordData.size (entrance x) ≤ c0 * ((InputBits D).size x + 1) ^ e0 := by
    rw [← entProgram_run x]; exact h0 x
  have hwE := hcW (entrance x)
  have hGx := (hG x).trans (width_le_size (entrance x))
  have hT0 := token_lt_two_pow_size (entrance x)
  have hrun := recordRun_small (b₀ := recordData.size (entrance x) + (a₁ + 500) * (gsize D x + 1) ^ 2)
    hent hentT hm hmp hd hc ha x (Nat.le_add_left _ _)
  generalize gsize D x = g at *
  generalize recordData.size (entrance x) = S at *
  set a := a₁ + 500
  have hu : 500 * (g + 1) ^ 2 ≤ a * (g + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hp : 18 * edges D x + g * (83 * g + 32) ≤ S + a * (g + 1) ^ 2 := by nlinarith
  have he : 33 * g + g * (7 * (36 * g + 20)) ≤ S + a * (g + 1) ^ 2 := by nlinarith
  obtain ⟨hw, ht⟩ := hrun hp he
    (fun t htm => (hT0 t htm).trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))) r hr
  have hbits : S + a * (g + 1) ^ 2 + g * (a * (g + 1)) ≤ S + 2 * a * (g + 1) ^ 2 := by
    have : g * (a * (g + 1)) ≤ a * (g + 1) ^ 2 := by nlinarith
    nlinarith
  have hsz := hKr r (2 ^ (S + a * (g + 1) ^ 2 + g * (a * (g + 1))) + 0 + 4) (Nat.le_add_left _ _)
    fun t htm => ((ht t htm).le).trans (by omega)
  have hN : Nat.size (2 ^ (S + a * (g + 1) ^ 2 + g * (a * (g + 1))) + 0 + 4) ≤ S + 2 * a * (g + 1) ^ 2 + 4 :=
    (Nat.size_le.2 (lt_two_pow_add _ 0)).trans (by omega)
  have hw' : r.width ≤ cW * (S + 1) + g * (2 * a * (g + 1) ^ 2) := by
    have : g * (a * (g + 1) ^ 2) ≤ g * (2 * a * (g + 1) ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
    omega
  exact size_arith Kr cW (2 * a) c0 e0 _ g S r.width r.tokens.length _ _ hS
    (hGx.trans (by omega)) hw'
    r.tokens_length_le hN hsz

/-- **The fixed scalars of the records of the run are among the first `M`.** -/
theorem recordRun_scalars {entrance : Input D → Record} (hent : EntranceSpec D K Kt letters decs PM Cat entrance)
    (hentT : ∀ x, ExprsTgtShape (entrance x).exprs) (hm : ∀ kind, MoveSpec D K Kt letters decs PM kind (ops kind))
    (hmp : ∀ kind, MoveSpecPlus Cat K D Kt letters decs PM kind (ops kind))
    (hd : ∀ kind, MoveSpecTgtShape D K Kt letters decs PM kind (ops kind)) (hc : MovesClose D K Kt letters decs PM ops)
    (hs : ∀ kind, ∃ m, MoveSpecScalars D K Kt letters decs PM kind (ops kind) m)
    (hE : ∃ m, ∀ x, ∀ e ∈ (entrance x).exprs, ∀ c a, e = .scalar c a → c < m) :
    ∃ M, ∀ x, ∀ r ∈ (recordRun D entrance selectMove ops x).records, ∀ e ∈ r.exprs, ∀ c a,
      e = .scalar c a → c < M := by
  obtain ⟨m, hm'⟩ := exists_moveSpecScalars hs
  obtain ⟨m0, hm0⟩ := hE
  have hs' : ∀ kind, MoveSpecScalars D K Kt letters decs PM kind (ops kind) (m + m0) :=
    fun kind => (hm' kind).mono (by omega)
  have h0 : ∀ x, ∀ e ∈ (entrance x).exprs, ∀ c a, e = .scalar c a → c < m + m0 :=
    fun x e he c a hea => (hm0 x e he c a hea).trans_le (by omega)
  refine ⟨m + m0, fun x r hr => ?_⟩
  simp only [recordRun] at hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h0 x
  · exact runMoves_scalars (selectMove_spec D K Kt letters decs PM) hm hmp hd hc hs' x (edges D x / 2) 0 (entrance x)
      (runState_of_entranceSpec hent hentT x) (h0 x) r hr

end Run

end SymPlGH.Paper.Section14Record
