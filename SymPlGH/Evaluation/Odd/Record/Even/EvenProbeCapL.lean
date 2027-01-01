module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeStepL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeCap
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCapL

/-!
# The states of the probe walk at the lifts are small

Lemma 14.37 (the bounds of the memoised evaluation and of the fixed banks give polynomially many entries of
polynomial bit length, even for exponential expanded words), read in the labelled frame of
Lemmas 13.25 and 14.24. As for the probe walk at the twists (`EvenProbeCap`), along a run of the probe walk at
the lifts every term keeps a property `TQ` of its step count, closed under the cuts and the joins of the terms; the
weight of a column grows by at most two per step from a bound of the blocks and the tables; the positions, the offsets
of the variables, the offsets in the oracle and the numbers of word nodes grow by at most one bit per step; and the
state of a frame at the lifts has a bounded encoding (`liftStBits_size_le`). So from any state satisfying the invariant
after `k₀` steps, every state after `n` more steps satisfies it after `k₀ + n` steps (`stOKL_iterate`), and is encoded
in a number of bits polynomial in `k₀ + n` and the bounds (`stOKL_size_le`). Where these bounds fit a cap, the bounded
fold of the probe walk at the lifts returns its run from that state (`pFoldPL_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open SymPlGH.Record.Direct (liftBits)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The invariant -/

section InvariantL

variable (PT : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {H : Type} {St : Type}
  (TQ : ℕ → St → Prop) (SP SY SO SC Wb : ℕ)

/-- **A frame of the probe walk at the lifts after `k` steps**: its kind, small position and offsets, a term with the
property `TQ`; the state at the lifts is not constrained. -/
def FrOKL (k : ℕ) (fr : WFrame (LiftSt H R.Perms) St) : Prop :=
  fr.1 ≤ 4 ∧ Nat.size fr.2.1 ≤ SP ∧ Nat.size fr.2.2.1 ≤ SY + k ∧ Nat.size fr.2.2.2.1 ≤ SO + k ∧ TQ k fr.2.2.2.2.2

/-- **A result of the probe walk at the lifts after `k` steps.** -/
def RsOKL (k : ℕ) (r : WRes (PC PT) St) : Prop :=
  pcWt PT LB r.1 ≤ Wb + 2 * k ∧ TQ k r.2.1 ∧ Nat.size r.2.2 ≤ SC + k

/-- **A state of the probe walk at the lifts after `k` steps**: small frames and results, at most `k + 1` frames and
`k` results. -/
def StOKL (k : ℕ) (st : List (WFrame (LiftSt H R.Perms) St) × List (WRes (PC PT) St)) : Prop :=
  (∀ fr ∈ st.1, FrOKL TQ SP SY SO k fr) ∧ (∀ r ∈ st.2, RsOKL PT LB TQ SC Wb k r) ∧ st.1.length ≤ k + 1 ∧
    st.2.length ≤ k

variable {PT LB TQ SP SY SO SC Wb}

/-- A frame bound at the lifts at level `k` holds at level `k + 1`. -/
theorem FrOKL.succ (hmono : ∀ k σ, TQ k σ → TQ (k + 1) σ) {k : ℕ} {fr : WFrame (LiftSt H R.Perms) St}
    (h : FrOKL TQ SP SY SO k fr) : FrOKL TQ SP SY SO (k + 1) fr :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.2.1; omega, hmono _ _ h.2.2.2.2⟩

/-- A result bound at the lifts at level `k` holds at level `k + 1`. -/
theorem RsOKL.succ (hmono : ∀ k σ, TQ k σ → TQ (k + 1) σ) {k : ℕ} {r : WRes (PC PT) St}
    (h : RsOKL PT LB TQ SC Wb k r) : RsOKL PT LB TQ SC Wb (k + 1) r :=
  ⟨by have := h.1; omega, hmono _ _ h.2.1, by have := h.2.2; omega⟩

end InvariantL

/-! ## One step keeps the invariant -/

section StepL

variable {PT : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {H : Type} [Group H] {St : Type}
  {TQ : ℕ → St → Prop} {SP SY SO SC Wb : ℕ} {act : H → R.Perms → R.Perms}
  {tag start nV iL : ℕ → ℕ} {inPT outPT : ℕ → H} {topT : ℕ → H → R.Perms} {occR : ℕ → Bool}
  {leafR : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → PC PT × St × ℕ}
  {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}

/-- The probe walk at the lifts with its data. -/
local notation "PWL" => pStepL act PT (StripVal PT) (applyVal PT) tag start nV iL inPT outPT topT occR leafR tk dr mvS
  ct

/-- **The conditions of the data and blocks of the probe walk at the lifts** for the invariant up to `kmax` steps: the
property of the terms grows with the steps; the positions and the numbers of variables of the records have at most `SP`
and `SY` bits, the numbers of word nodes of the blocks at most `SC ≤ SO` bits; the cuts and the joins of the terms keep
the property one step later; the blocks return their input at every state and columns of weight at most `Wb`, which
bounds the tables. -/
structure CapOpsL (kmax : ℕ) : Prop where
  tq_mono : ∀ k σ, TQ k σ → TQ (k + 1) σ
  start_sz : ∀ x, Nat.size (start x) ≤ SP
  nV_sz : ∀ x, Nat.size (nV x) ≤ SY
  sc_so : SC ≤ SO
  tab : pTabW PT LB ≤ Wb
  tk_ok : ∀ k σ n, TQ k σ → TQ (k + 1) (tk σ n)
  dr_ok : ∀ k σ n, TQ k σ → TQ (k + 1) (dr σ n)
  ct_ok : ∀ k a b, TQ k a → TQ k b → TQ (k + 1) (ct a b)
  leaf_ok : ∀ k p yv off (s : LiftSt H R.Perms) σ, k ≤ kmax → FrOKL TQ SP SY SO k (0, p, yv, off, s, σ) →
    (leafR p yv off s σ).2.1 = σ ∧ Nat.size (leafR p yv off s σ).2.2 ≤ SC ∧ pcWt PT LB (leafR p yv off s σ).1 ≤ Wb

variable {kmax : ℕ}

/-- **One step of the probe walk at the lifts keeps the invariant**, from `k` to `k + 1` steps. -/
theorem stOKL_step (ops : CapOpsL (PT := PT) (LB := LB) (TQ := TQ) (SP := SP) (SY := SY) (SO := SO) (SC := SC)
      (Wb := Wb) (start := start) (nV := nV) (leafR := leafR) (tk := tk) (dr := dr) (ct := ct) kmax)
    {k : ℕ} (hk : k < kmax) {st : List (WFrame (LiftSt H R.Perms) St) × List (WRes (PC PT) St)}
    (h : StOKL PT LB TQ SP SY SO SC Wb k st) : StOKL PT LB TQ SP SY SO SC Wb (k + 1) (PWL st) := by
  obtain ⟨frames, Rs⟩ := st
  obtain ⟨hfr, hrs, hl1, hl2⟩ := h
  have hrs' : ∀ r ∈ Rs, RsOKL PT LB TQ SC Wb (k + 1) r := fun r hr => (hrs r hr).succ ops.tq_mono
  rcases frames with _ | ⟨⟨t, p, yv, off, hh, σ⟩, K⟩
  · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) ([], Rs)
    exact ⟨fun _ hf => absurd hf List.not_mem_nil, hrs', by simp, by simp only at hl2 ⊢; omega⟩
  have hfr0 := hfr _ List.mem_cons_self
  have hK : ∀ fr ∈ K, FrOKL TQ SP SY SO (k + 1) fr := fun fr hf =>
    (hfr fr (List.mem_cons_of_mem _ hf)).succ ops.tq_mono
  obtain ⟨ht, hp, hyv, hoff, hσ⟩ := hfr0
  simp only at ht hp hyv hoff hσ
  simp only [List.length_cons] at hl1 hl2
  have hσ1 := ops.tq_mono _ _ hσ
  have frU : ∀ (t' : ℕ) (p' : ℕ) (yv' off' : ℕ) (h' : LiftSt H R.Perms) (σ' : St), t' ≤ 4 → Nat.size p' ≤ SP →
      Nat.size yv' ≤ SY + (k + 1) → Nat.size off' ≤ SO + (k + 1) → TQ (k + 1) σ' →
      FrOKL TQ SP SY SO (k + 1) (t', p', yv', off', h', σ') := fun t' p' yv' off' h' σ' a b c d e =>
    ⟨a, b, c, d, e⟩
  have hpf : Nat.size (start (p - 1) - 1) ≤ SP := (size_sub_one_le _).trans (ops.start_sz _)
  have hpg : Nat.size (p - 1) ≤ SP := (size_sub_one_le _).trans hp
  obtain h0 | h1 | h2 | h3 | h4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  · -- the visit of a token
    subst h0
    by_cases h8 : tag p = 8
    · by_cases ho : occR p = true
      · rw [pstepL_visit_comp_block h8 ho]
        obtain ⟨e1, e2, e3⟩ := ops.leaf_ok k p yv off hh σ hk.le ⟨Nat.zero_le 4, hp, hyv, hoff, hσ⟩
        refine ⟨hK, ?_, by simp; omega, by simp; omega⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨by omega, by rw [e1]; exact hσ1, by omega⟩
        · exact hrs' r hr
      · rw [pstepL_visit_comp h8 (by simpa using ho)]
        refine ⟨?_, hrs', by simp; omega, by simp; omega⟩
        intro fr hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · exact frU _ _ _ _ _ _ (by omega) hpf (by omega) (by omega) hσ1
        · exact frU _ _ _ _ _ _ (by omega) hp (by omega) (by omega) hσ1
        · exact hK fr hf
    · by_cases h9 : tag p = 9
      · rw [pstepL_visit_tensor h9]
        refine ⟨?_, hrs', by simp; omega, by simp; omega⟩
        intro fr hf
        simp only [List.mem_cons] at hf
        rcases hf with rfl | rfl | hf
        · exact frU _ _ _ _ _ _ (by omega) hpf (by omega) (by omega) (ops.tk_ok k σ _ hσ)
        · exact frU _ _ _ _ _ _ (by omega) hp (by omega) (by omega) hσ1
        · exact hK fr hf
      · rw [block_stepL h8 h9]
        obtain ⟨e1, e2, e3⟩ := ops.leaf_ok k p yv off hh σ hk.le ⟨Nat.zero_le 4, hp, hyv, hoff, hσ⟩
        refine ⟨hK, ?_, by simp; omega, by simp; omega⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨by omega, by rw [e1]; exact hσ1, by omega⟩
        · exact hrs' r hr
  · -- the second arm of a composite
    subst h1
    rcases Rs with _ | ⟨r, Rs⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [])
      exact ⟨hK, fun _ hr => absurd hr List.not_mem_nil, by dsimp only; omega, by simp⟩
    · rw [pstepL_compMid r]
      obtain ⟨hw, ht', hc⟩ := hrs r List.mem_cons_self
      refine ⟨?_, hrs', by simp; omega, by simp at hl2 ⊢; omega⟩
      intro fr hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · refine frU _ _ _ _ _ _ (by omega) hpg ?_ ?_ (ops.tq_mono _ _ ht')
        · have := natSize_add_le_max yv (nV (start (p - 1) - 1))
          have := ops.nV_sz (start (p - 1) - 1)
          omega
        · have := natSize_add_le_max off r.2.2
          have := ops.sc_so
          omega
      · exact frU _ _ _ _ _ _ (by omega) hp (by omega) (by omega) hσ1
      · exact hK fr hf
  · -- the end of a composite
    subst h2
    rcases Rs with _ | ⟨rg, _ | ⟨rf, Rs⟩⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [])
      exact ⟨hK, fun _ hr => absurd hr List.not_mem_nil, by dsimp only; omega, by simp⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [rg])
      exact ⟨hK, hrs', by dsimp only; omega, by simp only [List.length_cons] at hl2 ⊢; omega⟩
    · rw [pstepL_compEnd rg rf]
      obtain ⟨hwg, htg, hcg⟩ := hrs rg List.mem_cons_self
      obtain ⟨hwf, htf, hcf⟩ := hrs rf (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨hK, ?_, by simp; omega, by simp at hl2 ⊢; omega⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨?_, ops.tq_mono _ _ htg, ?_⟩
        · have := pcWt_pComp (LB := LB) rf.1 rg.1
          have := ops.tab
          dsimp only
          omega
        · have := natSize_add_le_max rf.2.2 rg.2.2
          dsimp only
          omega
      · exact hrs' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  · -- the second arm of a tensor product
    subst h3
    rcases Rs with _ | ⟨r, Rs⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [])
      exact ⟨hK, fun _ hr => absurd hr List.not_mem_nil, by dsimp only; omega, by simp⟩
    · rw [pstepL_tensMid r]
      obtain ⟨hw, ht', hc⟩ := hrs r List.mem_cons_self
      refine ⟨?_, hrs', by simp; omega, by simp at hl2 ⊢; omega⟩
      intro fr hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | hf
      · refine frU _ _ _ _ _ _ (by omega) hpg ?_ ?_ (ops.dr_ok k σ _ hσ)
        · have := natSize_add_le_max yv (nV (start (p - 1) - 1))
          have := ops.nV_sz (start (p - 1) - 1)
          omega
        · have := natSize_add_le_max off r.2.2
          have := ops.sc_so
          omega
      · exact frU _ _ _ _ _ _ (by omega) hp (by omega) (by omega) hσ1
      · exact hK fr hf
  · -- the end of a tensor product
    subst h4
    rcases Rs with _ | ⟨rg, _ | ⟨rf, Rs⟩⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [])
      exact ⟨hK, fun _ hr => absurd hr List.not_mem_nil, by dsimp only; omega, by simp⟩
    · show StOKL PT LB TQ SP SY SO SC Wb (k + 1) (K, [rg])
      exact ⟨hK, hrs', by dsimp only; omega, by simp only [List.length_cons] at hl2 ⊢; omega⟩
    · rw [pstepL_tensEnd rg rf]
      obtain ⟨hwg, htg, hcg⟩ := hrs rg List.mem_cons_self
      obtain ⟨hwf, htf, hcf⟩ := hrs rf (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨hK, ?_, by simp; omega, by simp at hl2 ⊢; omega⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨?_, ops.ct_ok _ _ _ htf htg, ?_⟩
        · have := pcWt_pTens (LB := LB) rf.1 rg.1
          have := ops.tab
          dsimp only
          omega
        · have := natSize_add_le_max rf.2.2 rg.2.2
          dsimp only
          omega
      · exact hrs' r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

/-- **From any state satisfying the invariant after `k₀` steps, every state of the probe walk at the lifts `n` steps
later, with `k₀ + n ≤ kmax`, satisfies it after `k₀ + n` steps.** -/
theorem stOKL_iterate (ops : CapOpsL (PT := PT) (LB := LB) (TQ := TQ) (SP := SP) (SY := SY) (SO := SO) (SC := SC)
      (Wb := Wb) (start := start) (nV := nV) (leafR := leafR) (tk := tk) (dr := dr) (ct := ct) kmax)
    {k₀ : ℕ} {st : List (WFrame (LiftSt H R.Perms) St) × List (WRes (PC PT) St)}
    (h0 : StOKL PT LB TQ SP SY SO SC Wb k₀ st) :
    ∀ n, k₀ + n ≤ kmax → StOKL PT LB TQ SP SY SO SC Wb (k₀ + n) (PWL^[n] st)
  | 0, _ => h0
  | n + 1, hn => by
      rw [Function.iterate_succ_apply']
      exact stOKL_step ops (show k₀ + n < kmax by omega) (stOKL_iterate ops h0 n (by omega))

end StepL

/-! ## The sizes of the states -/

section SizesL

variable {PT : ProbeTables M hsize Λ val} {LB : LedgerOps Λ} {H : Type} [Fintype H] {St : Type}
  {eSt : BitEncoding St} {TQ : ℕ → St → Prop} {SP SY SO SC Wb : ℕ} {TB : ℕ → ℕ}

variable (R H) in
/-- **A bound of the size of a frame of the probe walk at the lifts** with a term of at most `B` bits, a position of
at most `SP` bits, offsets of at most `SY` and `SO` bits. -/
def pfrBL (B SP SY SO : ℕ) : ℕ :=
  2 * 3 + 1 + (2 * SP + 1 + (2 * SY + 1 + (2 * SO + 1 + (2 * liftStSize R H + 1 + B))))

/-- **A frame of the probe walk at the lifts after `k` steps is encoded in at most `pfrBL` bits.** -/
theorem frOKL_size_le (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k) {k : ℕ} {fr : WFrame (LiftSt H R.Perms) St}
    (h : FrOKL TQ SP SY SO k fr) : (wgFrBits (liftStBits R H) eSt).size fr ≤ pfrBL R H (TB k) SP (SY + k) (SO + k) := by
  obtain ⟨t, p, yv, off, g, σ⟩ := fr
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  have hk : Nat.size t ≤ 3 := Nat.size_le.mpr (by omega)
  have hg := liftStBits_size_le (R := R) (H := H) g
  simp only [liftStBits, prodBitEncoding_size] at hg
  have hs := hTB k σ h5
  simp only [wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, pfrBL]
  omega

variable (PT LB) in
/-- **A bound of the size of a result of the probe walk at the lifts** with a column of weight at most `W`, a term of at
most `B` bits and a number of word nodes of at most `SC` bits. -/
def prsBL (W B SC : ℕ) : ℕ := 2 * pcBnd PT LB W + 1 + (2 * B + 1 + SC)

/-- **A result of the probe walk at the lifts after `k` steps is encoded in at most `prsBL` bits.** -/
theorem rsOKL_size_le (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k) {k : ℕ} {r : WRes (PC PT) St}
    (h : RsOKL PT LB TQ SC Wb k r) :
    (wgRsBitsC eSt (pcBits PT LB)).size r ≤ prsBL PT LB (Wb + 2 * k) (TB k) (SC + k) := by
  obtain ⟨c, σ, n⟩ := r
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  have hc := pcBits_size_le c h1
  have hs := hTB k σ h2
  simp only [wgRsBitsC, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, prsBL]
  omega

variable (R H PT LB) in
/-- **A bound of the size of a state of the probe walk at the lifts after `k` steps** with its environment of size
`e`. -/
def stBL (TB : ℕ → ℕ) (SP SY SO SC Wb e k : ℕ) : ℕ :=
  2 * e + 1 + (2 * (2 * ((k + 1) * (pfrBL R H (TB k) SP (SY + k) (SO + k) + 1) + 1)) + 1 +
    2 * (k * (prsBL PT LB (Wb + 2 * k) (TB k) (SC + k) + 1) + 1))

/-- **A state of the probe walk at the lifts after `k` steps, with its environment, is small.** -/
theorem stOKL_size_le (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k) {E : Type} (eE : BitEncoding E) (env : E) {k : ℕ}
    {st : List (WFrame (LiftSt H R.Perms) St) × List (WRes (PC PT) St)} (h : StOKL PT LB TQ SP SY SO SC Wb k st) :
    (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits PT LB))).size (env, st) ≤
      stBL R PT LB H TB SP SY SO SC Wb (eE.size env) k := by
  obtain ⟨frs, rs⟩ := st
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hf := listBitEncoding_size_le (wgFrBits (liftStBits R H) eSt) frs (pfrBL R H (TB k) SP (SY + k) (SO + k))
    fun fr hfr => frOKL_size_le hTB (h1 fr hfr)
  have hr := listBitEncoding_size_le (wgRsBitsC eSt (pcBits PT LB)) rs (prsBL PT LB (Wb + 2 * k) (TB k) (SC + k))
    fun r hr => rsOKL_size_le hTB (h2 r hr)
  have hf' : frs.length * (pfrBL R H (TB k) SP (SY + k) (SO + k) + 1) ≤
      (k + 1) * (pfrBL R H (TB k) SP (SY + k) (SO + k) + 1) := Nat.mul_le_mul_right _ h3
  have hr' : rs.length * (prsBL PT LB (Wb + 2 * k) (TB k) (SC + k) + 1) ≤
      k * (prsBL PT LB (Wb + 2 * k) (TB k) (SC + k) + 1) := Nat.mul_le_mul_right _ h4
  simp only [wgStBitsC, prodBitEncoding_size, stBL]
  omega

end SizesL

/-! ## The fold of the probe walk at the lifts at a cap -/

section FoldL

variable {H : Type} [Group H] [Fintype H] {St : Type} [Inhabited St] (eSt : BitEncoding St)
  (P : ProbeTables M hsize Λ val) (LB : LedgerOps Λ) {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (PC P) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBitsC eSt (pcBits P LB)))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (PC P)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (pcBits P LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt)

/-- The probe walk at the lifts for the functions computed by the programs at an environment. -/
local notation "PSL" env => pStepL act P (StripVal P) (applyVal P) (fun p => tagP.run (env, p))
  (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => inPP.run (env, p))
  (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ))) (fun p => occP.run (env, p))
  (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) (fun σ n => tkP.run (env, (σ, n)))
  (fun σ n => drP.run (env, (σ, n))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b))

/-- **The bounded fold of the probe walk at the lifts returns its run from any state** satisfying the invariant after
`k₀` steps, when the conditions of the invariant hold for the programs at the environment up to `k₀ + n` steps and the
bound of the states after `k₀` to `k₀ + n` steps fits the cap of the fold at its input. -/
theorem pFoldPL_run_eq {TQ : ℕ → St → Prop} {SP SY SO SC Wb : ℕ} {TB : ℕ → ℕ}
    (hTB : ∀ k σ, TQ k σ → eSt.size σ ≤ TB k) (reset : E × WgStC (LiftSt H R.Perms) St (PC P)) (C ex : ℕ) (env : E)
    (hisl : ∀ p, islP.run (env, p) = false)
    (hlo : ∀ fr : WFrame (LiftSt H R.Perms) St, leafOP.run (env, fr) = (PCol.col fun _ => none, fr.2.2.2.2.2, 0))
    (hic : ∀ x, islandColP.run (env, x) = PCol.col fun _ => none) {k₀ n : ℕ}
    (ops : CapOpsL (PT := P) (LB := LB) (TQ := TQ) (SP := SP) (SY := SY) (SO := SO) (SC := SC) (Wb := Wb)
      (start := fun p => startP.run (env, p)) (nV := fun p => nVP.run (env, p))
      (leafR := fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) (tk := fun σ n => tkP.run (env, (σ, n)))
      (dr := fun σ n => drP.run (env, (σ, n))) (ct := fun a b => ctProgram.run (a, b)) (k₀ + n))
    (st : WgStC (LiftSt H R.Perms) St (PC P)) (h0 : StOKL P LB TQ SP SY SO SC Wb k₀ st) (us : List Unit)
    (hus : us.length = n)
    (hcap : ∀ k, k₀ ≤ k → k ≤ k₀ + n → stBL R P LB H TB SP SY SO SC Wb (eE.size env) k ≤
      C * ((prodBitEncoding (prodBitEncoding eE (wgStBitsC (liftStBits R H) eSt (pcBits P LB)))
        (listBitEncoding unitBitEncoding)).size ((env, st), us) + 1) ^ ex) :
    (pFoldPL eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
        reset C ex).run ((env, st), us) = (env, (PSL env)^[n] st) := by
  rw [← hus]
  refine pFoldPL_run eSt P LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
    ctProgram reset C ex env hisl hlo hic st us fun k hk => ?_
  have hinv := stOKL_iterate (act := act) (tag := fun p => tagP.run (env, p)) (iL := fun p => iLP.run (env, p))
    (inPT := fun p => inPP.run (env, p)) (outPT := fun p => outPP.run (env, p))
    (topT := fun p ρ => topP.run (env, (p, ρ))) (occR := fun p => occP.run (env, p))
    (mvS := fun g l τ => mvSP.run (env, (g, (l, τ)))) ops h0 k (by omega)
  exact (stOKL_size_le hTB eE env hinv).trans (hcap (k₀ + k) (by omega) (by omega))

end FoldL

end SymPlGH.Evaluation.Odd.Record.EvenProg
