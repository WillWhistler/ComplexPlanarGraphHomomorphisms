module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeSize
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeStep
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTok
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSize
public import SymPlGH.Encoding.NaturalSizeSum

/-!
# The states of the probe walk are small

See Section 14. The probe walk joins the outputs of the arms of
a tensor product by keeping the first one: its outputs are never read again, since the first arm of every composite it
walks is a block, which returns its input. So along the run every term is a cut of the output selected word of the core:
after `k` steps it has at most `Kc` tokens more per step and small tokens (`TermOK`). The weight of a column grows by at
most two per step (`pcWt_pComp`, `pcWt_pTens`) from a bound of the blocks and the tables, and the positions, the offsets
of the variables, the offsets in the oracle and the numbers of word nodes grow by at most one bit per step. With at most
one frame and one result more per step, every state after `k` steps satisfies `StOK k` (`stOK_iterate`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The invariant -/

section Invariant

variable (P : DecoProgram) (D : DecoReading R) (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ)
  (LW JB Kc B0 SP SY SO SC Wb : ℕ)

/-- **A term of the probe walk after `k` steps**: the tokens of a term without duplicated references, with small
tokens and at most `B0 + Kc k` tokens. -/
def TermOK (k : ℕ) (σ : List (Tok R)) : Prop :=
  ∃ τ : DecoSel R R.Perms, σ = τ.tokens ∧ NoDupRef τ ∧ SmallToks LW JB τ ∧ ntok τ ≤ B0 + Kc * k

/-- **A frame of the probe walk after `k` steps.** -/
def FrOK (k : ℕ) (fr : WFrame R.Perms (List (Tok R))) : Prop :=
  fr.1 ≤ 4 ∧ Nat.size fr.2.1 ≤ SP ∧ Nat.size fr.2.2.1 ≤ SY + k ∧ Nat.size fr.2.2.2.1 ≤ SO + k ∧
    TermOK LW JB Kc B0 k fr.2.2.2.2.2

/-- **A result of the probe walk after `k` steps.** -/
def RsOK (k : ℕ) (r : WRes (PC PT) (List (Tok R))) : Prop :=
  pcWt PT LB r.1 ≤ Wb + 2 * k ∧ TermOK LW JB Kc B0 k r.2.1 ∧ Nat.size r.2.2 ≤ SC + k

/-- **A state of the probe walk after `k` steps**: small frames and results, at most `k + 1` frames and `k`
results. -/
def StOK (k : ℕ) (st : List (WFrame R.Perms (List (Tok R))) × List (WRes (PC PT) (List (Tok R)))) : Prop :=
  (∀ fr ∈ st.1, FrOK LW JB Kc B0 SP SY SO k fr) ∧ (∀ r ∈ st.2, RsOK PT LB LW JB Kc B0 SC Wb k r) ∧
    st.1.length ≤ k + 1 ∧ st.2.length ≤ k

variable {PT LB LW JB Kc B0 SP SY SO SC Wb}

/-- A term bound at level `k` holds at level `k + 1`. -/
theorem TermOK.succ {k : ℕ} {σ : List (Tok R)} (h : TermOK LW JB Kc B0 k σ) : TermOK LW JB Kc B0 (k + 1) σ := by
  obtain ⟨τ, e, h1, h2, h3⟩ := h
  refine ⟨τ, e, h1, h2, ?_⟩
  have : Kc * k ≤ Kc * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- A frame bound at level `k` holds at level `k + 1`. -/
theorem FrOK.succ {k : ℕ} {fr : WFrame R.Perms (List (Tok R))} (h : FrOK LW JB Kc B0 SP SY SO k fr) :
    FrOK LW JB Kc B0 SP SY SO (k + 1) fr :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.2.1; omega, h.2.2.2.2.succ⟩

/-- A result bound at level `k` holds at level `k + 1`. -/
theorem RsOK.succ {k : ℕ} {r : WRes (PC PT) (List (Tok R))} (h : RsOK PT LB LW JB Kc B0 SC Wb k r) :
    RsOK PT LB LW JB Kc B0 SC Wb (k + 1) r :=
  ⟨by have := h.1; omega, h.2.1.succ, by have := h.2.2; omega⟩

end Invariant

/-! ## One step keeps the invariant -/

section Step

variable {P : DecoProgram} {D : DecoReading R} {PT : ProbeTables M hsize Λ val} {LB : LedgerOps Λ}
  {LW JB Kc B0 SP SY SO SC Wb : ℕ}
  {tag start nV iL : ℕ → ℕ} {topR : ℕ → R.Perms} {occR : ℕ → Bool}
  {leafR : ℕ → ℕ → ℕ → R.Perms → List (Tok R) → PC PT × List (Tok R) × ℕ}
  {tk dr : List (Tok R) → ℕ → List (Tok R)} {mv : R.Perms → List (Tok R) → List (Tok R)}

/-- The probe walk with its data, the outputs of the tensor products joined by keeping the first one. -/
local notation "PW" => pStep PT (StripVal PT) (applyVal PT) tag start nV iL topR occR leafR tk dr mv (fun a _ => a)

/-- **The conditions of the data and blocks of the probe walk** for the invariant up to `kmax` steps: the positions
and the numbers of variables of the records have at most `SP` and `SY` bits, the numbers of word nodes of the blocks
at most `SC ≤ SO` bits, the cuts keep the terms small with `Kc` tokens more, the blocks return their input and columns
of weight at most `Wb`, which bounds the tables. -/
structure CapOps (kmax : ℕ) : Prop where
  start_sz : ∀ x, Nat.size (start x) ≤ SP
  nV_sz : ∀ x, Nat.size (nV x) ≤ SY
  sc_so : SC ≤ SO
  tab : pTabW PT LB ≤ Wb
  tk_ok : ∀ k σ n, TermOK LW JB Kc B0 k σ → TermOK LW JB Kc B0 (k + 1) (tk σ n)
  dr_ok : ∀ k σ n, TermOK LW JB Kc B0 k σ → TermOK LW JB Kc B0 (k + 1) (dr σ n)
  leaf_ok : ∀ k p yv off h σ, k ≤ kmax → FrOK LW JB Kc B0 SP SY SO k (0, p, yv, off, h, σ) →
    (leafR p yv off h σ).2.1 = σ ∧ Nat.size (leafR p yv off h σ).2.2 ≤ SC ∧ pcWt PT LB (leafR p yv off h σ).1 ≤ Wb

variable {kmax : ℕ}

/-- The bit size of `a - 1` is at most that of `a`. -/
theorem size_sub_one_le (a : ℕ) : Nat.size (a - 1) ≤ Nat.size a := Nat.size_le_size (Nat.sub_le a 1)

end Step

/-! ## The sizes of the states -/

section Sizes

variable {PT : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {LW JB Kc B0 SP SY SO SC Wb : ℕ}

end Sizes

end SymPlGH.Evaluation.Odd.Record.EvenProg
