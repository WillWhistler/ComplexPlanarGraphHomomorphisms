module

public import SymPlGH.Reduction.OracleTM2StackGrowth

/-!
# Uniform size bounds for fixed oracle-machine configurations

The finite alphabets and finite control of an oracle machine contribute
fixed constants. The configuration word length is therefore linear in the
total number of letters stored on its stacks.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH

/-- The total number of letters in all physical stacks. -/
noncomputable def totalStackLength (m : OracleTM2) (cfg : m.Cfg) : ℕ := by
  letI := m.core.tm.kFin
  exact ∑ k : m.core.tm.K, (cfg.stk k).length

/-- Each stack is at most the total stack length. -/
theorem stack_length_le_total (m : OracleTM2) (cfg : m.Cfg)
    (target : m.core.tm.K) :
    (cfg.stk target).length ≤ m.totalStackLength cfg := by
  letI := m.core.tm.kFin
  change (cfg.stk target).length ≤
    ∑ k : m.core.tm.K, (cfg.stk k).length
  exact Finset.single_le_sum
    (f := fun k : m.core.tm.K => (cfg.stk k).length)
    (s := Finset.univ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ target)

/-- The total stack content is bounded by the number of fixed stacks
times the complete encoded configuration length. -/
theorem totalStackLength_le_cfg_size (m : OracleTM2)
    (cfg : m.Cfg) :
    m.totalStackLength cfg ≤
      m.stackCount * (m.cfgBitEncoding).size cfg := by
  letI := m.core.tm.kFin
  change (∑ k : m.core.tm.K, (cfg.stk k).length) ≤
    m.stackCount * (m.cfgBitEncoding).size cfg
  calc
    (∑ k : m.core.tm.K, (cfg.stk k).length) ≤
      ∑ _k : m.core.tm.K, (m.cfgBitEncoding).size cfg := by
        exact Finset.sum_le_sum
          (fun k _ => m.stack_length_le_cfg_size cfg k)
    _ = m.stackCount * (m.cfgBitEncoding).size cfg := by
        simp [stackCount]

/-- A fixed constant larger than the code of any letter in any stack
alphabet of the given machine. -/
noncomputable def symbolBitBound (m : OracleTM2) : ℕ := by
  classical
  letI := m.core.tm.kFin
  letI : ∀ k, Fintype (m.core.tm.Γ k) := m.finiteAlphabet
  exact ∑ k : m.core.tm.K,
    ∑ letter : m.core.tm.Γ k,
      (symbolBitEncoding m k).size letter

/-- Each symbol has bounded encoded size. -/
theorem symbol_size_le_bound (m : OracleTM2)
    (target : m.core.tm.K) (letter : m.core.tm.Γ target) :
    (symbolBitEncoding m target).size letter ≤
      m.symbolBitBound := by
  classical
  letI := m.core.tm.kFin
  letI : ∀ k, Fintype (m.core.tm.Γ k) := m.finiteAlphabet
  have hletter :
      (symbolBitEncoding m target).size letter ≤
        ∑ value : m.core.tm.Γ target,
          (symbolBitEncoding m target).size value :=
    Finset.single_le_sum
      (f := fun value : m.core.tm.Γ target =>
        (symbolBitEncoding m target).size value)
      (s := Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ letter)
  have hstack :
      (∑ value : m.core.tm.Γ target,
        (symbolBitEncoding m target).size value) ≤
        m.symbolBitBound := by
    change _ ≤ ∑ k : m.core.tm.K,
      ∑ value : m.core.tm.Γ k,
        (symbolBitEncoding m k).size value
    exact Finset.single_le_sum
      (f := fun k : m.core.tm.K =>
        ∑ value : m.core.tm.Γ k,
          (symbolBitEncoding m k).size value)
      (s := Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ target)
  exact hletter.trans hstack

/-- The fixed-width finite-table codec has a linear bound in the total
physical stack content. -/
theorem stack_encoding_size_le (m : OracleTM2) (cfg : m.Cfg) :
    (stackBitEncoding m).size cfg.stk ≤
      2 * (stackCount m *
        (2 * (m.totalStackLength cfg * (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  classical
  let e := stackIndexEquiv m
  let item : (index : Fin (stackCount m)) →
      SymPlGH.BitEncoding
        (List (m.core.tm.Γ (e.symm index))) := fun index =>
    listBitEncoding (symbolBitEncoding m (e.symm index))
  rw [stackBitEncoding_size]
  change (finitePiBitEncoding item).size
    ((stackTableEquiv m) cfg.stk) ≤ _
  apply finitePiBitEncoding_size_le item _
    (2 * (m.totalStackLength cfg * (m.symbolBitBound + 1) + 1))
  intro index
  let k := e.symm index
  have hlength :
      (((stackTableEquiv m) cfg.stk) index).length ≤
        m.totalStackLength cfg := by
    change (cfg.stk k).length ≤ m.totalStackLength cfg
    exact stack_length_le_total m cfg k
  have hletter :
      ∀ letter ∈ (((stackTableEquiv m) cfg.stk) index),
        (symbolBitEncoding m k).size letter ≤
          m.symbolBitBound := by
    intro letter _
    exact symbol_size_le_bound m k letter
  have hlist := listBitEncoding_size_le
    (symbolBitEncoding m k)
    (((stackTableEquiv m) cfg.stk) index)
    m.symbolBitBound hletter
  change (listBitEncoding
    (symbolBitEncoding m k)).size
      (((stackTableEquiv m) cfg.stk) index) ≤ _
  nlinarith

/-- The fixed control-word contribution, bounded independently of the
current configuration. -/
noncomputable def controlBitBound (m : OracleTM2) : ℕ := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  let labelCode := optionBitEncoding (finiteTypeBitEncoding m.core.tm.Λ)
  let stateCode := finiteTypeBitEncoding m.core.tm.σ
  exact 2 * (2 * (∑ label : Option m.core.tm.Λ,
      labelCode.size label) + 1 +
    (∑ state : m.core.tm.σ, stateCode.size state)) + 1

/-- A configuration has size at most the control bound plus the stack size. -/
theorem cfg_size_le_control_plus_stack (m : OracleTM2)
    (cfg : m.Cfg) :
    (cfgBitEncoding m).size cfg ≤
      m.controlBitBound + (stackBitEncoding m).size cfg.stk := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  let labelCode := optionBitEncoding (finiteTypeBitEncoding m.core.tm.Λ)
  let stateCode := finiteTypeBitEncoding m.core.tm.σ
  have hlabel :
      labelCode.size cfg.l ≤
        ∑ label : Option m.core.tm.Λ, labelCode.size label :=
    Finset.single_le_sum
      (f := fun label : Option m.core.tm.Λ => labelCode.size label)
      (s := Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ cfg.l)
  have hstate :
      stateCode.size cfg.var ≤
        ∑ state : m.core.tm.σ, stateCode.size state :=
    Finset.single_le_sum
      (f := fun state : m.core.tm.σ => stateCode.size state)
      (s := Finset.univ)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ cfg.var)
  rw [cfgBitEncoding_size_eq_fields]
  change (prodBitEncoding
      (prodBitEncoding labelCode stateCode)
      (stackBitEncoding m)).size
        ((cfg.l, cfg.var), cfg.stk) ≤ _
  simp only [prodBitEncoding_size]
  change 2 * (2 * labelCode.size cfg.l + 1 +
      stateCode.size cfg.var) + 1 +
      (stackBitEncoding m).size cfg.stk ≤
    2 * (2 * (∑ label : Option m.core.tm.Λ,
      labelCode.size label) + 1 +
      (∑ state : m.core.tm.σ,
        stateCode.size state)) + 1 +
      (stackBitEncoding m).size cfg.stk
  omega

/-- A configuration of a fixed machine has a code length linear in its
total physical stack content, with explicitly fixed coefficients. -/
theorem cfg_encoding_size_le_total (m : OracleTM2)
    (cfg : m.Cfg) :
    (cfgBitEncoding m).size cfg ≤
      m.controlBitBound +
        2 * (stackCount m *
          (2 * (m.totalStackLength cfg *
            (m.symbolBitBound + 1) + 1) + 1) + 1) :=
  (cfg_size_le_control_plus_stack m cfg).trans
    (Nat.add_le_add_left (stack_encoding_size_le m cfg) _)

/-- The initial configuration stores exactly the input bits, all on the
designated input stack. -/
theorem totalStackLength_initial (m : OracleTM2)
    (input : PlanarHom.Complexity.Bits) :
    m.totalStackLength (m.initial input) = input.length := by
  classical
  letI := m.core.tm.kFin
  letI := m.core.tm.kDecidableEq
  have hterm (k : m.core.tm.K) :
      ((m.initial input).stk k).length =
        if k = m.core.tm.k₀ then input.length else 0 := by
    by_cases hk : k = m.core.tm.k₀
    · subst k
      simp [initial, Turing.initList]
    · simp [initial, Turing.initList, hk]
  change (∑ k : m.core.tm.K,
      ((m.initial input).stk k).length) = input.length
  simp_rw [hterm]
  simp

/-- Bounded ordinary scanning has linear total stack growth, including
when it reaches a query or a halt before the fuel is exhausted. -/
theorem totalStackLength_ordinaryAdvance_le (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) :
    m.totalStackLength (m.ordinaryAdvance fuel cfg) ≤
      m.totalStackLength cfg +
        m.stackCount * fuel * m.ordinaryPushBudget := by
  letI := m.core.tm.kFin
  change (∑ k : m.core.tm.K,
      ((m.ordinaryAdvance fuel cfg).stk k).length) ≤
    (∑ k : m.core.tm.K, (cfg.stk k).length) +
      m.stackCount * fuel * m.ordinaryPushBudget
  calc
    (∑ k : m.core.tm.K,
        ((m.ordinaryAdvance fuel cfg).stk k).length) ≤
      ∑ k : m.core.tm.K,
        ((cfg.stk k).length + fuel * m.ordinaryPushBudget) := by
          exact Finset.sum_le_sum
            (fun k _ => m.ordinaryAdvance_stack_length_le fuel cfg k)
    _ = (∑ k : m.core.tm.K, (cfg.stk k).length) +
          m.stackCount * fuel * m.ordinaryPushBudget := by
        simp [Finset.sum_add_distrib, stackCount]
        ring

/-- The semantic first-query scanner keeps its retained configuration
word within a fixed polynomial in starting stack content and fuel. -/
theorem cfg_encoding_size_ordinaryAdvance_le (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) :
    (m.cfgBitEncoding).size (m.ordinaryAdvance fuel cfg) ≤
      m.controlBitBound +
        2 * (m.stackCount *
          (2 * ((m.totalStackLength cfg +
              m.stackCount * fuel * m.ordinaryPushBudget) *
              (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  apply (m.cfg_encoding_size_le_total
    (m.ordinaryAdvance fuel cfg)).trans
  gcongr
  exact m.totalStackLength_ordinaryAdvance_le fuel cfg

/-- A fixed polynomial certificate for the size of any configuration
reached within a charged run from a raw input word. -/
noncomputable def cfgGrowthPolynomial (m : OracleTM2) :
    Polynomial ℕ :=
  Polynomial.C m.controlBitBound +
    Polynomial.C 2 *
      (Polynomial.C m.stackCount *
        (Polynomial.C 2 *
          ((Polynomial.X +
              Polynomial.C m.stackCount * Polynomial.X *
                Polynomial.C (m.ordinaryPushBudget + 1)) *
                Polynomial.C (m.symbolBitBound + 1) +
            Polynomial.C 1) + Polynomial.C 1) + Polynomial.C 1)

/-- The configuration growth polynomial at `size` is `controlBitBound + 2 * (stackCount * (2 *
    ((size + stackCount * size * (ordinaryPushBudget + 1)) * (symbolBitBound + 1) + 1) + 1) + 1)`. -/
theorem cfgGrowthPolynomial_eval (m : OracleTM2) (size : ℕ) :
    m.cfgGrowthPolynomial.eval size =
      m.controlBitBound +
        2 * (m.stackCount *
          (2 * ((size +
              m.stackCount * size * (m.ordinaryPushBudget + 1)) *
              (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  simp [cfgGrowthPolynomial, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X]

end PlanarHom.Complexity.OracleTM2

namespace PlanarHom.Complexity.OracleTM2.Run

open PlanarHom.Complexity

variable {m : OracleTM2} {oracle : Bits → Bits}
variable {start finish : m.Cfg} {steps cost : ℕ}
variable {transcript : OracleTM2.Transcript}

/-- The total number of stored symbols after a charged oracle run is
linear in its cost, with a coefficient fixed by the machine program. -/
theorem totalStackLength_le_initial_add_cost
    (h : m.Run oracle start finish steps cost transcript) :
    m.totalStackLength finish ≤
      m.totalStackLength start +
        m.stackCount * cost * (m.ordinaryPushBudget + 1) := by
  letI := m.core.tm.kFin
  change (∑ k : m.core.tm.K, (finish.stk k).length) ≤
    (∑ k : m.core.tm.K, (start.stk k).length) +
      m.stackCount * cost * (m.ordinaryPushBudget + 1)
  calc
    (∑ k : m.core.tm.K, (finish.stk k).length) ≤
        ∑ k : m.core.tm.K,
          ((start.stk k).length +
            cost * (m.ordinaryPushBudget + 1)) := by
          exact Finset.sum_le_sum
            (fun k _ => h.stack_length_le_initial_add_cost k)
    _ = (∑ k : m.core.tm.K, (start.stk k).length) +
          m.stackCount * cost * (m.ordinaryPushBudget + 1) := by
        simp [Finset.sum_add_distrib, stackCount]
        ring

/-- The exact configuration codec remains polynomially sized throughout
a charged run. All coefficients depend only on the fixed oracle machine. -/
theorem cfg_encoding_size_le_initial_add_cost
    (h : m.Run oracle start finish steps cost transcript) :
    (m.cfgBitEncoding).size finish ≤
      m.controlBitBound +
        2 * (m.stackCount *
          (2 * ((m.totalStackLength start +
              m.stackCount * cost * (m.ordinaryPushBudget + 1)) *
              (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  apply (m.cfg_encoding_size_le_total finish).trans
  gcongr
  exact h.totalStackLength_le_initial_add_cost

/-- Starting from the public input convention, every reached configuration
has code length bounded by a fixed polynomial in input length and charged
oracle cost. -/
theorem cfg_encoding_size_le_input_add_cost
    (m : OracleTM2) (oracle : Bits → Bits)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ) (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish steps cost transcript) :
    (m.cfgBitEncoding).size finish ≤
      m.controlBitBound +
        2 * (m.stackCount *
          (2 * ((input.length +
              m.stackCount * cost * (m.ordinaryPushBudget + 1)) *
              (m.symbolBitBound + 1) + 1) + 1) + 1) := by
  simpa only [m.totalStackLength_initial input] using
    h.cfg_encoding_size_le_initial_add_cost

/-- Standard polynomial notation for the charged configuration-size bound. -/
theorem cfg_encoding_size_le_input_polynomial
    (m : OracleTM2) (oracle : Bits → Bits)
    (input : Bits) (finish : m.Cfg)
    (steps cost : ℕ) (transcript : OracleTM2.Transcript)
    (h : m.Run oracle (m.initial input) finish steps cost transcript) :
    (m.cfgBitEncoding).size finish ≤
      m.cfgGrowthPolynomial.eval (input.length + cost) := by
  rw [m.cfgGrowthPolynomial_eval]
  apply (h.cfg_encoding_size_le_input_add_cost
    m oracle input finish steps cost transcript).trans
  gcongr <;> omega

end PlanarHom.Complexity.OracleTM2.Run
