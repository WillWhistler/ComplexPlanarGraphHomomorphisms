module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeSitesP
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeWalkL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCapL

/-!
# The visit frames of the probe walk at the lifts, as programs

Lemmas 14.36 and 14.37, read in the labelled frame of Lemmas 13.25, 14.24 and 14.37. The probe walk
at the lifts (`pStepL`) reads a frame at the state `(ρ, h, s)`: the second arm of
a composite at `(ρ, 1, 1)`, the left arm of a tensor product `f ⊗ g` at the left lift of the output of `g`, at the label
`top g · act t h` and the twist `t s`, `t` the twist of `g` (`liftTenSt`). Its visit frames are the visit frames at a
state of the frames with these states (`probeSitesOfG`), and the data of the walk at the lifts at the tokens give the
data of their pass (`ProbeLayoutL.sites`). As programs (`pSitesStepPL`, `probeSitesPL`) the states of the arms are
the programs of the walk at the lifts (`liftTenLP`, `liftCompRP`); the states of the pass are frames with a state of
`liftStSize` bits and terms whose size grows by at most a constant per cut, so they stay within a fixed polynomial
(`psites_state_le_capL`), and at that cap the program gives the visit frames of the core (`probeSitesPL_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The states of the arms at the lifts -/

section Frames

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {d : ℕ} (code : R.Perms ↪ Fin d)
  (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H) (y : List (Fin d))

/-- **The state of the left arm of a tensor product `f ⊗ g` at the lifts** (Lemmas 13.25 and 14.24), at the variable
offset `v` of the tensor product: the left lift of the output of `g`, the label `top g · act t h` and the twist `t s`,
`t` the twist of `g`. -/
def liftTenSt (f g : CExpr S) (v : ℕ) (st : LiftSt H R.Perms) : LiftSt H R.Perms :=
  (permLift (outP g) st.1,
    topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1,
    permTwist (inProgram g) (outP g) st.1 * st.2.2)

variable {code act inProgram outP y} {ws : SymPlGH.Record.Direct.WordProgram} {isLocal isStripP : CExpr S → Bool}
  {c : CExpr S} {tag start nV nW iL : ℕ → ℕ} {inPT outPT : ℕ → H} {topT : ℕ → H → R.Perms} {occR : ℕ → Bool}

/-- **The data of the probe walk at the lifts give the data of the pass of the visit frames at the lifts**: the left
arm of a tensor product at `liftTenSt`, the second arm of a composite at `(ρ, 1, 1)`. -/
theorem ProbeLayoutL.sites
    (lay : ProbeLayoutL code act inProgram outP ws isLocal isStripP c y tag start nV iL inPT outPT topT occR)
    (hstart : ∀ s q v, SubAt c 0 0 s q v → start (rootAt q s) = q)
    (hnW : ∀ s q v, SubAt c 0 0 s q v → nW (rootAt q s) = nWord s) :
    SitesLayout tag start nV nW iL (liftTenL act inPT outPT topT) liftCompR occR (liftTenSt code act inProgram outP y)
      (liftCompR 0) ws isLocal isStripP c where
  tag_comp := lay.tag_comp
  tag_tensor := lay.tag_tensor
  tag_leaf := lay.tag_leaf
  start_comp := lay.start_comp
  start_tensor := lay.start_tensor
  start_root := hstart
  nV_comp := lay.nV_comp
  nV_tensor := lay.nV_tensor
  nW_root := hnW
  oL_tensor := lay.oL_tensor
  ten_tensor _ _ _ _ hs st := liftTenL_eq lay hs st
  cr_comp _ _ _ _ _ _ := rfl
  occ_walk := lay.occ_walk
  occ_block := lay.occ_block

end Frames

/-! ## The pass at the lifts as a program -/

section Programs

variable {H : Type} [Group H] [Fintype H] {E St : Type} [Inhabited St] (eE : BitEncoding E) (eSt : BitEncoding St)
  (act : H → R.Perms → R.Perms) (tagP startP nVP nWP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (blkProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (toksP : Program E (List CToken) eE (listBitEncoding ctokenBits))

/-- The frame read off an empty stack at the lifts. -/
def pDfltFrL : WFrame (LiftSt H R.Perms) St := (0, 0, 0, 0, (1, 1, 1), default)

/-- **The visit frames of a core at the lifts as a program**, within the cap `C (n + 1)^e`. -/
abbrev probeSitesPLC [Inhabited E] (C e : ℕ) :=
  probeSitesPG eE (liftStBits R H) eSt tagP startP nVP nWP iLP blkProgram (liftTenLP eE act inPP outPP topP)
    (liftCompRP (R := R) eE) tkP drP pDfltFrL toksP C e

end Programs

/-! ## The states of the pass at the lifts are small -/

section Cap

variable {H : Type} [Group H] [Fintype H]

variable (R H) in
/-- **A bound of the size of a frame of the pass at the lifts** with a token of at most `SP` bits, offsets of at most
`SY` and `SO` bits and a term of size at most `B`, at `tB` bits per unit of size. -/
def psFrBL (SP SY SO B tB : ℕ) : ℕ :=
  2 * 3 + 1 + (2 * SP + 1 + (2 * SY + 1 + (2 * SO + 1 + (2 * liftStSize R H + 1 + 2 * (B * (tB + 1) + 1)))))

variable (R H) in
/-- The bound of the frames of the pass at the lifts at a bound `N` of the sizes. -/
def psFrCapL (N : ℕ) : ℕ := psFrBL R H N (N + N) (N + N) (N + N * N) N

variable (R H) in
/-- **The polynomial bound of the states of the pass at the lifts** with its environment. -/
def psCapL (N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (2 * ((N + 1) * (psFrCapL R H N + 1) + 1)) + 1 +
    (2 * (N + 1) + 1 + 2 * (N * (psFrCapL R H N + 2) + 1)))

omit [Group H] in
/-- **The bound of the states of the pass at the lifts is a fixed polynomial.** -/
theorem psCapL_poly : PolynomiallyBoundedBy (psCapL R H) (fun N => N) := by
  unfold psCapL psFrCapL psFrBL
  repeat (first
    | exact polynomiallyBoundedBy_refl _
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

variable {n : ℕ} {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {St : Type} {eSt : BitEncoding St} {enc : AL.Sel → St}
  {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ} {Kn tB : ℕ}

/-- **A term of the pass at the lifts after `k` steps**: the encoding of a selected word with the invariant and the
property `Q`, of size at most `B0 + Kn k`. -/
def TermOKL (enc : AL.Sel → St) (Inv Q : AL.Sel → Prop) (sz : AL.Sel → ℕ) (B0 Kn k : ℕ) (σ : St) : Prop :=
  ∃ τ, σ = enc τ ∧ Inv τ ∧ Q τ ∧ sz τ ≤ B0 + Kn * k

omit [Group H] in
/-- A frame of the pass at the lifts satisfying the invariant after `k` steps has encoding size at most `psFrBL` at
the offsets grown by `k` and the term size `B0 + Kn * k`. -/
theorem psFrOKL_size_le (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) {B0 SP SY SO k : ℕ}
    {fr : WFrame (LiftSt H R.Perms) St} (h : FrOKG (TermOKL enc Inv Q sz B0 Kn) SP SY SO k fr) :
    (wgFrBits (liftStBits R H) eSt).size fr ≤ psFrBL R H SP (SY + k) (SO + k) (B0 + Kn * k) tB := by
  obtain ⟨t, p, yv, off, g, toks⟩ := fr
  obtain ⟨ht, hp, hyv, hoff, τ, rfl, -, hq, hsz⟩ := h
  have hg := liftStBits_size_le (R := R) (H := H) g
  have hs := hSt τ hq
  have ht3 : Nat.size t ≤ 3 := by
    apply Nat.size_le.mpr
    simp only at ht
    omega
  have hm : sz τ * (tB + 1) ≤ (B0 + Kn * k) * (tB + 1) := Nat.mul_le_mul_right _ hsz
  simp only [liftStBits, prodBitEncoding_size] at hg
  simp only [wgFrBits, liftStBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize] at hp hyv hoff ⊢
  unfold psFrBL
  omega

end Cap

/-! ## The program of the visit frames at the lifts gives the visit frames -/

section Run

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] [Fintype H] {readers : Fin n → ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {d : ℕ}
  {code : R.Perms ↪ Fin d} {act : H → R.Perms → R.Perms} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram} {AL : LiftSelAlg n readers R.Perms H mv}
  {isLocal isStripP : CExpr S → Bool} {c : CExpr S} {y : List (Fin d)}
  {E St : Type} [Inhabited E] [Inhabited St] {eE : BitEncoding E} {eSt : BitEncoding St}
  {tagP startP nVP nWP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {blkProgram : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB}
  {inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H)}
  {topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits}
  {tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt}
  {toksP : Program E (List CToken) eE (listBitEncoding ctokenBits)} {env : E}
  {enc : AL.Sel → St} {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ} {Kn tB : ℕ}

omit [Inhabited E] [Inhabited St] in
/-- **Every state of the pass at the lifts is within the cap** `psCapL N`, for a bound `N` of the sizes of the
environment, the first tokens, the numbers of variables and of word nodes read, the position, the offsets, the size of
the output selected word, the growth of the sizes per cut and the bits per unit of size, of the tokens of the pass and
of their number. -/
theorem psites_state_le_capL
    (tk_enc : ∀ σ k, Inv σ → tkP.run (env, (enc σ, k)) = enc (AL.take k σ))
    (dr_enc : ∀ σ k, Inv σ → drP.run (env, (enc σ, k)) = enc (AL.drop k σ))
    (inv_take : ∀ k σ, Inv σ → Inv (AL.take k σ)) (inv_drop : ∀ k σ, Inv σ → Inv (AL.drop k σ))
    (sz_take : ∀ k a, Inv a → sz (AL.take k a) ≤ sz a + Kn) (sz_drop : ∀ k a, Inv a → sz (AL.drop k a) ≤ sz a + Kn)
    (q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)) (q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (N : ℕ) (hE : eE.size env ≤ N)
    (hstart : ∀ x, Nat.size (startP.run (env, x)) ≤ N) (hnV : ∀ x, Nat.size (nVP.run (env, x)) ≤ N)
    (hnW : ∀ x, Nat.size (nWP.run (env, x)) ≤ N) (p0 v0 off0 : ℕ) (st0 : LiftSt H R.Perms) (sv : AL.Sel)
    (hsv : Inv sv) (hq : Q sv) (hsz : sz sv ≤ N) (hKn : Kn ≤ N) (htB : tB ≤ N) (hp : Nat.size p0 ≤ N)
    (hv : Nat.size v0 ≤ N) (ho : Nat.size off0 ≤ N) (ts : List ℕ) (hts : ∀ t ∈ ts, Nat.size t ≤ N)
    (hlen : ts.length ≤ N) :
    ∀ k, k ≤ ts.length → (prodBitEncoding eE (psBitsG (liftStBits R H) eSt)).size
      (env, (ts.take k).foldl (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram
        (liftTenLP eE act inPP outPP topP) (liftCompRP (R := R) eE) tkP drP env t st)
        ([(0, p0, v0, off0, st0, enc sv)], p0 + 1, [])) ≤ psCapL R H N := by
  intro k hk
  have htk : ∀ j σ m, TermOKL enc Inv Q sz (sz sv) Kn j σ →
      TermOKL enc Inv Q sz (sz sv) Kn (j + 1) (tkP.run (env, (σ, m))) := by
    rintro j σ m ⟨τ, rfl, hi, hq', hs'⟩
    refine ⟨AL.take m τ, tk_enc τ m hi, inv_take m τ hi, q_take m τ hi hq', ?_⟩
    have := sz_take m τ hi
    rw [Nat.mul_succ]
    omega
  have hdr : ∀ j σ m, TermOKL enc Inv Q sz (sz sv) Kn j σ →
      TermOKL enc Inv Q sz (sz sv) Kn (j + 1) (drP.run (env, (σ, m))) := by
    rintro j σ m ⟨τ, rfl, hi, hq', hs'⟩
    refine ⟨AL.drop m τ, dr_enc τ m hi, inv_drop m τ hi, q_drop m τ hi hq', ?_⟩
    have := sz_drop m τ hi
    rw [Nat.mul_succ]
    omega
  have hsucc : ∀ j σ, TermOKL enc Inv Q sz (sz sv) Kn j σ → TermOKL enc Inv Q sz (sz sv) Kn (j + 1) σ := by
    rintro j σ ⟨τ, rfl, hi, hq', hs'⟩
    exact ⟨τ, rfl, hi, hq', by rw [Nat.mul_succ]; omega⟩
  have h0 : PSOKG (TermOKL enc Inv Q sz (sz sv) Kn) N N N (N + 1) 0 ([(0, p0, v0, off0, st0, enc sv)], p0 + 1, []) := by
    refine ⟨?_, fun _ hf => absurd hf List.not_mem_nil, by simp, by simp, ?_⟩
    · intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact ⟨Nat.zero_le 4, hp, by simpa using hv, by simpa using ho, sv, rfl, hsv, hq, by simp⟩
    · show Nat.size (p0 + 1) ≤ N + 1
      apply Nat.size_le.mpr
      have h1 := Nat.lt_size_self p0
      have h2 : 2 ^ Nat.size p0 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hp
      rw [pow_succ]
      omega
  have hinv : ∀ j, j ≤ ts.length → PSOKG (TermOKL enc Inv Q sz (sz sv) Kn) N N N (N + 1) j
      ((ts.take j).foldl (fun st t => pSitesStepEG tagP startP nVP nWP iLP blkProgram (liftTenLP eE act inPP outPP topP)
        (liftCompRP (R := R) eE) tkP drP env t st) ([(0, p0, v0, off0, st0, enc sv)], p0 + 1, [])) := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa using h0
    | succ j ih =>
        intro hj
        have hlt : j < ts.length := by omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        exact psOK_stepG hstart hnV hnW htk hdr hsucc (by omega) (hts _ (List.getElem_mem hlt)) (ih (by omega))
  have hsz' := psOK_size_leG eE (liftStBits R H) eSt env (fun fr hf => psFrOKL_size_le hSt hf) (hinv k hk)
  have hkN : k ≤ N := by omega
  have hB : sz sv + Kn * k ≤ N + N * N := by
    have := Nat.mul_le_mul hKn hkN
    omega
  have hfr : psFrBL R H N (N + k) (N + k) (sz sv + Kn * k) tB ≤ psFrCapL R H N := by
    unfold psFrCapL psFrBL
    have := Nat.mul_le_mul hB (Nat.add_le_add_right htB 1)
    omega
  refine hsz'.trans ?_
  unfold psCapL
  have h1 : (k + 1) * (psFrBL R H N (N + k) (N + k) (sz sv + Kn * k) tB + 1) ≤ (N + 1) * (psFrCapL R H N + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : k * (psFrBL R H N (N + k) (N + k) (sz sv + Kn * k) tB + 2) ≤ N * (psFrCapL R H N + 2) :=
    Nat.mul_le_mul hkN (by omega)
  omega

end Run

end SymPlGH.Evaluation.Odd.Record.EvenProg
