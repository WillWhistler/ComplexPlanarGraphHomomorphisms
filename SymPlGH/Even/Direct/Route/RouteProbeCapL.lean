module

public import SymPlGH.Even.Direct.Route.RouteIslandHandleL
public import SymPlGH.Even.Direct.TD.TDEntry
public import SymPlGH.Even.Direct.TD.TDTrace

/-!
# The cap of the probe walk at the lifts on the island cores of the walk at the lifts

Lemma 14.37 (the bounded closure of Lemma 14.37 is a polynomial-time step), at the lifts of the
letters (Section 14).

Every state of the probe walk at the lifts on an island core, from the visit of its root with an output term of small
annotated tokens, is within a fixed polynomial `probeCapL` of a bound `N` of the sizes of the environment, the frame,
the output term and the number of nodes of the typed program (`probe_state_le_capL`): the terms stay encodings of
selected words with small tokens, a cut adding at most `6 |P| + 2` tokens (`ntok_liftSelTyped_cut`). Every term has
small tokens for the size of its encoding (`smallToks_encTyped`). So at the route, with `N` the size `n` of the input
of the fold plus the offset `K1` of the bound of the growth of a cut, the probe walk fits the cap
`probeFoldCL (K1 + 3)^probeFoldEL (n + 1)^probeFoldEL` of the fold for every output term (`probeFitsL_route`), the
output of the block program bounded by its own polynomial (`prog_out_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct.CompileProg (PB NB BB lensOf)
open SymPlGH.Evaluation.Odd.Record.EvenProg (LedgerOps Tok WEnvL wenvLBits WFrame wgFrBits LiftSt liftStBits
  colBits NoDupRef plBits pcolBits svColBits SmallToks ntok pfrBL prsBL pTabW pcBnd pcBnd_mono)

/-! ## The polynomial cap -/

section Cap

variable {L : ExactFieldPresentation} (RT : RecordDatum L) {laws : RT.Laws} {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Pt : ProbeTables M hsize Λ val)
  (LB : LedgerOps Λ) (H : Type) [Fintype H] (K0 CL eL : ℕ)

/-- The bound of the number of tokens of a term along the probe walk at the lifts. -/
def pcNtL (N : ℕ) : ℕ := N + (20 * N + 8) * (4 * N)

/-- The bound of the size of a term along the probe walk at the lifts. -/
def pcTBL (N : ℕ) : ℕ := 2 * (pcNtL N * (wcTokL RT H K0 N + 1) + 1)

/-- The bound of the size of a frame of the probe walk at the lifts. -/
def pcFrL (N : ℕ) : ℕ := pfrBL RT H (pcTBL RT H K0 N) N (N + 4 * N) (N + 4 * N)

/-- The bound of the weights of the columns of the probe walk at the lifts. -/
def pcWL (N : ℕ) : ℕ := pTabW Pt LB + CL * (2 * N + 1 + pcFrL RT H K0 N + 1) ^ eL

/-- The bound of the size of a result of the probe walk at the lifts. -/
def pcRsL (N : ℕ) : ℕ := prsBL Pt LB (pcWL RT Pt LB H K0 CL eL N + 2 * (4 * N)) (pcTBL RT H K0 N) (N + 4 * N)

/-- **The polynomial bound of the states of the probe walk at the lifts** with its environment. -/
def probeCapL (N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (2 * ((4 * N + 1) * (pcFrL RT H K0 N + 1) + 1)) + 1 +
    2 * (4 * N * (pcRsL RT Pt LB H K0 CL eL N + 1) + 1))

/-- **The bound of the states of the probe walk at the lifts is a fixed polynomial.** -/
theorem probeCapL_poly : PolynomiallyBoundedBy (probeCapL RT Pt LB H K0 CL eL) (fun N => N) := by
  unfold probeCapL pcRsL pcWL pcFrL pcTBL pcNtL pfrBL prsBL pcBnd EvenProg.pcolBnd EvenProg.svBnd EvenProg.peBnd
  repeat (first
    | with_reducible exact wcTokL_poly RT H K0
    | exact polynomiallyBoundedBy_refl _
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul
    | apply PolynomiallyBoundedBy.pow)

/-- The constant of the cap of the probe fold at the lifts. -/
def probeFoldCL : ℕ := Classical.choose (probeCapL_poly RT Pt LB H K0 CL eL)

/-- The exponent of the cap of the probe fold at the lifts. -/
def probeFoldEL : ℕ := Classical.choose (Classical.choose_spec (probeCapL_poly RT Pt LB H K0 CL eL))

/-- The probe cap is at most the folded monomial bound. -/
theorem probeCapL_le_fold (N : ℕ) :
    probeCapL RT Pt LB H K0 CL eL N ≤ probeFoldCL RT Pt LB H K0 CL eL * (N + 1) ^ probeFoldEL RT Pt LB H K0 CL eL :=
  Classical.choose_spec (Classical.choose_spec (probeCapL_poly RT Pt LB H K0 CL eL)) N

end Cap

/-! ## The small tokens of an annotated term -/

section Small

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {n : ℕ} {H : Type} [Group H]
    [Fintype H]
  (T : LiftedLetters RT n H) (un : Fin RT.letters → Fin n)

/-- **A term has small tokens for the bounds of the size of its annotated encoding.** -/
theorem smallToks_encTyped (tab : List (H × H)) (σ : DecoSel RT RT.Perms) :
    SmallToks ((aToksBits RT H).size (encTyped T un tab σ)) (2 ^ (aToksBits RT H).size (encTyped T un tab σ)) σ := by
  intro t ht
  have h1 := bitEncoding_size_le_listBitEncoding_size_of_mem (aTokBits RT H) (encTyped T un tab σ)
    (annTok T un tab t) (List.mem_map_of_mem ht)
  generalize (aToksBits RT H).size (encTyped T un tab σ) = Nσ at h1 ⊢
  obtain ⟨a, s, i, g, b⟩ := t
  have hs := length_le_listBitEncodingSize (EvenProg.slotBits (R := RT)) s
  have hsw : (EvenProg.selWordBits (R := RT)).size s = (listBitEncoding (EvenProg.slotBits (R := RT))).size s := rfl
  simp only [annTok, aTokBits, EvenProg.tokBits, EvenProg.decoTokBits, prodBitEncoding_size,
    natBitEncoding_size_eq_natSize] at h1
  refine ⟨by dsimp only; omega, ?_⟩
  dsimp only
  have hi : i < 2 ^ Nat.size i := Nat.lt_size_self i
  have : 2 ^ Nat.size i ≤ 2 ^ Nσ := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end Small

/-! ## The states of the probe walk at the lifts on a core -/

section Run

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (P : DecoProgram) (D : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den P D (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den P D (.ref a m b))).map un) (refLift T un P D a b))
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "AL" => liftSelTyped T readers hreaders un hun act P D hunlo hS hcons
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "BLK" locHPL "," leafHPL "," stripVPL => EvenProg.probeBlockPL Tb LB Gl R₀ H d Pt (aToksBits RT H)
  locLP stripLP locHPL leafHPL stripVPL

/-- **Every state of the probe walk at the lifts on a core is within the cap**, for cuts of annotated tokens that
encode the cuts of the typed terms, `probeCapL N`, for a bound `N` of the
size of the environment, of the position and the offsets of the frame of the root, of the number of tokens of the
output term, of the letters and the nodes of its small tokens and of the growth `6 |P| + 2` of a cut, with fuel at
most `4 N`, at the polynomial bound of the output of the block program. -/
theorem probe_state_le_capL_cuts (e : EL)
    (htk : ∀ (σ : (AL).Sel) k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run
      (e, (encTyped T un e.2.1.2 σ.1, k)) = encTyped T un e.2.1.2 ((AL).take k σ).1)
    (hdr : ∀ (σ : (AL).Sel) k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run
      (e, (encTyped T un e.2.1.2 σ.1, k)) = encTyped T un e.2.1.2 ((AL).drop k σ).1)
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) {LW JB N : ℕ}
    (hE : (wenvLBits Tb LB Gl R₀ H d).size e ≤ N) (hLW : LW ≤ 3 * N + K0) (hJB : Nat.size JB ≤ N)
    (hP : 6 * P.length + 2 ≤ 20 * N + 8) (p0 v0 off0 : ℕ) (ρ : H) (sv : (AL).Sel) (hsv : SmallToks LW JB sv.1)
    (hp : Nat.size p0 ≤ N) (hv : Nat.size v0 ≤ N) (ho : Nat.size off0 ≤ N) (hs : ntok sv.1 ≤ N) (kmax : ℕ)
    (hk : kmax ≤ 4 * N) :
    ∀ k, k ≤ kmax → (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (EvenProg.wgStBitsC (liftStBits RT H)
        (aToksBits RT H) (EvenProg.pcBits Pt LB))).size
      (e, (EvenProg.probeStepFL Tb LB Gl R₀ H d Pt (aToksBits RT H) act code₀ locLP stripLP
          (moveATokSP T readers hreaders un hun act) (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT))
          (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)) locHPL leafHPL stripVPL e)^[k]
        ([(0, p0, v0, off0, (ρ, 1, 1), encTyped T un e.2.1.2 sv.1)], [])) ≤
      probeCapL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)) N := by
  intro k hkk
  set CL := EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL) with hCL
  set eL := EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL) with heL
  have hLp : ∀ x, (EvenProg.wgRsBitsC (aToksBits RT H) (EvenProg.pcBits Pt LB)).size
      ((BLK locHPL, leafHPL, stripVPL).run x) ≤ CL * ((IXF).size x + 1) ^ eL :=
    fun x => EvenProg.prog_out_le _ x
  set W := wcTokL RT H K0 N with hW
  set F : ℕ → ℕ := fun m => 2 * (m * (W + 1) + 1) with hFd
  have hF : Monotone F := fun a b h => by
    simp only [hFd]
    gcongr
  have htokW : tokBL RT H LW JB ≤ W := tokBL_le_cap (RT := RT) (H := H) (K0 := K0) hLW hJB
  have henc : ∀ τ : (AL).Sel, True → SmallToks LW JB τ.1 →
      (aToksBits RT H).size (encTyped T un e.2.1.2 τ.1) ≤ F (ntok τ.1) := fun τ _ hq => by
    refine (aToksBits_size_le T un e.2.1.2 τ.1 hq).trans ?_
    simp only [hFd]
    gcongr
  have hszt : ∀ k (a : (AL).Sel), True → ntok ((AL).take k a).1 ≤ ntok a.1 + (6 * P.length + 2) :=
    fun k a _ => by
      have := ntok_liftSelTyped_cut T readers hreaders un hun act P D hunlo hS hcons k a
      omega
  have hszd : ∀ k (a : (AL).Sel), True → ntok ((AL).drop k a).1 ≤ ntok a.1 + (6 * P.length + 2) :=
    fun k a _ => by
      have := ntok_liftSelTyped_cut T readers hreaders un hun act P D hunlo hS hcons k a
      omega
  have cops := EvenProg.capOpsL_envL (enc := fun τ : (AL).Sel => encTyped T un e.2.1.2 τ.1) (Inv := fun _ => True)
    (Q := fun τ : (AL).Sel => SmallToks LW JB τ.1) (sz := fun τ : (AL).Sel => ntok τ.1) (B0 := ntok sv.1)
    (Kn := 6 * P.length + 2) (kmax := kmax) (CL := CL) (eL := eL)
    (tk := fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run (e, (σ, k)))
    (dr := fun σ k => (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run (e, (σ, k)))
    e hE hF henc (fun σ k _ => htk σ k) (fun σ k _ => hdr σ k)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) hszt hszd
    (fun k a _ hq => smallToks_liftSelTyped_take T readers hreaders un hun act P D hunlo hS hcons k a hq)
    (fun k a _ hq => smallToks_liftSelTyped_drop T readers hreaders un hun act P D hunlo hS hcons k a hq)
    locLP stripLP locHPL leafHPL stripVPL hLp
  have hTB : ∀ k σ, (∃ τ : (AL).Sel, σ = encTyped T un e.2.1.2 τ.1 ∧ True ∧ SmallToks LW JB τ.1 ∧
      ntok τ.1 ≤ ntok sv.1 + (6 * P.length + 2) * k) →
      (aToksBits RT H).size σ ≤ F (ntok sv.1 + (6 * P.length + 2) * k) := by
    rintro k σ ⟨τ, rfl, -, hq, hsz⟩
    exact (henc τ trivial hq).trans (hF hsz)
  have hst := EvenProg.stOKL_iterate (act := act) (tag := fun p => (EvenProg.tagELP Tb LB Gl R₀ H d).run (e, p))
    (iL := fun p => (EvenProg.oLELP Tb LB Gl R₀ H d).run (e, p))
    (inPT := fun p => (EvenProg.liftInPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, p))
    (outPT := fun p => (EvenProg.liftOutPP (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, p))
    (topT := fun p ρ => (EvenProg.liftTopProgram (EvenProg.elLRecs Tb LB Gl R₀ H d)).run (e, (p, ρ)))
    (occR := fun p => (EvenProg.islELP Tb LB Gl R₀ H d (EvenProg.blkTokProgram code₀ locLP stripLP)).run (e, p))
    (mvS := fun g l τ => (moveATokSP T readers hreaders un hun act).run (g, (l, τ)))
    cops (k₀ := 0)
    (st := ([(0, p0, v0, off0, (ρ, 1, 1), encTyped T un e.2.1.2 sv.1)], [])) (by
      refine ⟨?_, fun _ hr => absurd hr List.not_mem_nil, by simp, by simp⟩
      intro fr hfr
      simp only [List.mem_singleton] at hfr
      subst hfr
      exact ⟨Nat.zero_le 4, hp, by simpa using hv, by simpa using ho, sv, rfl, trivial, hsv, by simp⟩) k
    (by omega)
  have hsz := EvenProg.stOKL_size_le hTB (wenvLBits Tb LB Gl R₀ H d) e hst
  rw [Nat.zero_add] at hsz
  refine hsz.trans ?_
  have hKc : (6 * P.length + 2) * k ≤ (20 * N + 8) * (4 * N) := Nat.mul_le_mul hP (by omega)
  have hKm : (6 * P.length + 2) * kmax ≤ (20 * N + 8) * (4 * N) := Nat.mul_le_mul hP hk
  have hT : F (ntok sv.1 + (6 * P.length + 2) * k) ≤ pcTBL RT H K0 N := by
    simp only [hFd, hW]
    unfold pcTBL pcNtL
    gcongr
  have hTm : F (ntok sv.1 + (6 * P.length + 2) * kmax) ≤ pcTBL RT H K0 N := by
    simp only [hFd, hW]
    unfold pcTBL pcNtL
    gcongr
  have hfr : pfrBL RT H (F (ntok sv.1 + (6 * P.length + 2) * k)) N (N + k) (N + k) ≤ pcFrL RT H K0 N := by
    unfold pcFrL pfrBL
    omega
  have hfrm : pfrBL RT H (F (ntok sv.1 + (6 * P.length + 2) * kmax)) N (N + kmax) (N + kmax) ≤
      pcFrL RT H K0 N := by
    unfold pcFrL pfrBL
    omega
  have hWb : pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
      pfrBL RT H (F (ntok sv.1 + (6 * P.length + 2) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL + 2 * k ≤
      pcWL RT Pt LB H K0 CL eL N + 2 * (4 * N) := by
    unfold pcWL
    have : CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
        pfrBL RT H (F (ntok sv.1 + (6 * P.length + 2) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL ≤
        CL * (2 * N + 1 + pcFrL RT H K0 N + 1) ^ eL := by
      gcongr
    omega
  have hrs : prsBL Pt LB (pTabW Pt LB + CL * (2 * (wenvLBits Tb LB Gl R₀ H d).size e + 1 +
      pfrBL RT H (F (ntok sv.1 + (6 * P.length + 2) * kmax)) N (N + kmax) (N + kmax) + 1) ^ eL + 2 * k)
      (F (ntok sv.1 + (6 * P.length + 2) * k)) (N + k) ≤ pcRsL RT Pt LB H K0 CL eL N := by
    unfold pcRsL prsBL
    have := pcBnd_mono (PT := Pt) (LB := LB) hWb
    omega
  unfold EvenProg.stBL probeCapL
  gcongr
  all_goals omega

/-- **At the route the probe walk at the lifts on a core fits the cap of the probe fold at the lifts**, for cuts of
annotated tokens that encode the cuts of the typed terms,
`probeFoldCL (K1 + 3)^probeFoldEL`, from the visit of the root of the core with every output term, the growth of a cut
bounded by the size of the environment plus `K1` as at the walk at the lifts, the block program at the polynomial
bound of its output. -/
theorem probeFitsL_route_cuts (e : EL)
    (htk : ∀ (σ : (AL).Sel) k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termTakeProgram RT)).run
      (e, (encTyped T un e.2.1.2 σ.1, k)) = encTyped T un e.2.1.2 ((AL).take k σ).1)
    (hdr : ∀ (σ : (AL).Sel) k, (cutATokProgram T un Tb LB Gl R₀ d (EvenProg.termDropProgram RT)).run
      (e, (encTyped T un e.2.1.2 σ.1, k)) = encTyped T un e.2.1.2 ((AL).drop k σ).1)
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) {K1 Ω : ℕ}
    (hKn : Ω + 6 * P.length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6)
    (J : CExpr R₀.signature) (q v off : ℕ) (ρ : H) (sv : (AL).Sel) :
    ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP
      (probeFoldCL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)) *
        (K1 + 3) ^ probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      (probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      locHPL leafHPL stripVPL e J q v off ρ (encTyped T un e.2.1.2 sv.1) := by
  intro k hk
  set fr : WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H))) :=
    (0, EvenProg.rootAt q J, v, off, (ρ, 1, 1), encTyped T un e.2.1.2 sv.1) with hfrd
  set n := (prodBitEncoding (prodBitEncoding (wenvLBits Tb LB Gl R₀ H d)
    (EvenProg.wgStBitsC (liftStBits RT H) (aToksBits RT H) (EvenProg.pcBits Pt LB)))
    (listBitEncoding unitBitEncoding)).size ((e, ([fr], [])), List.replicate (4 * J.tokens.length) ()) with hnd
  have hmem := bitEncoding_size_le_listBitEncoding_size_of_mem (wgFrBits (liftStBits RT H) (aToksBits RT H)) [fr]
    fr List.mem_cons_self
  have hfuel := length_le_listBitEncodingSize unitBitEncoding (List.replicate (4 * J.tokens.length) ())
  rw [List.length_replicate] at hfuel
  have htoks := length_le_listBitEncodingSize (aTokBits RT H) (encTyped T un e.2.1.2 sv.1)
  have hlen : (encTyped T un e.2.1.2 sv.1).length = ntok sv.1 := by
    simp [encTyped, ntok]
  have hn : (wenvLBits Tb LB Gl R₀ H d).size e ≤ n ∧ (listBitEncoding (wgFrBits (liftStBits RT H)
      (aToksBits RT H))).size [fr] ≤ n ∧ 4 * J.tokens.length ≤ n := by
    simp only [hnd, prodBitEncoding_size, EvenProg.wgStBitsC]
    omega
  have hfs : Nat.size (EvenProg.rootAt q J) ≤ n ∧ Nat.size v ≤ n ∧ Nat.size off ≤ n ∧ ntok sv.1 ≤ n := by
    have h2 := hn.2.1
    rw [hlen] at htoks
    simp only [hfrd, wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, aToksBits] at hmem h2
    omega
  have hsm : SmallToks n (2 ^ n) sv.1 := by
    have h0 := smallToks_encTyped T un e.2.1.2 sv.1
    have hle : (aToksBits RT H).size (encTyped T un e.2.1.2 sv.1) ≤ n := by
      have h2 := hn.2.1
      simp only [hfrd, wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, aToksBits] at hmem h2
      simp only [aToksBits]
      omega
    intro t ht
    obtain ⟨h1, h2⟩ := h0 t ht
    exact ⟨h1.trans hle, h2.trans (Nat.pow_le_pow_right (by norm_num) hle)⟩
  have hcap := probe_state_le_capL_cuts Tb LB Gl R₀ d T readers hreaders un hun act P D hunlo hS hcons Pt code₀ locLP
    stripLP K0 e htk hdr locHPL leafHPL stripVPL (N := n + K1 + 1) (by omega)
    (by omega) (by rw [Nat.size_pow]; omega) (by omega) (EvenProg.rootAt q J) v off ρ sv hsm (by omega) (by omega)
    (by omega) (by omega) (4 * J.tokens.length) (by omega) k hk
  refine hcap.trans ((probeCapL_le_fold RT Pt LB H K0 _ _ (n + K1 + 1)).trans ?_)
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith

end Run

/-! ## The states of the probe walk at the relifting algebra -/

section RunR

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders] {laws : RT.Laws}
    {M : MoritaLines RT laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ} (Tb : EvenTables M hsize Λ val)
  (LB : LedgerOps Λ) (Gl : List ℕ) (R₀ : RecordDatum L) {H : Type} [Group H] [Fintype H] [DecidableEq H] (d : ℕ)
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (act : H → RT.Perms → RT.Perms)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  {A : H → Matrix RT.Reg RT.Reg L.K} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act readers hreaders τ) (P₁ : DecoProgram) (D₀ : DecoReading R₀)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (vz : ℕ → RT.Perms) (κ : ℕ → H)
  (hunlo : ∀ l a, un (T.lo l a) = a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)
  (Pt : ProbeTables M hsize Λ val) {d₀ : ℕ} (code₀ : R₀.Perms ↪ Fin d₀)
  (locLP stripLP : Program ℕ Bool NB BB) (K0 : ℕ)

local notation "PT" => typedDecoProgram T lo tl P₁
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT un hcount vz P₁ act κ
set_option quotPrecheck false in
local notation "HC" => refCons_typed T un lo tl P₁ (DT) hmate hdual hlo hunlo
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P₁ D₀ un hcount vz κ hun hunlo hlo hdual hmate hS
local notation "EL" => WEnvL Tb Gl R₀ H d
local notation "ILF" => EL × WFrame (LiftSt H RT.Perms) (List (Tok RT × (H × H)))
local notation "IXF" => prodBitEncoding (wenvLBits Tb LB Gl R₀ H d) (wgFrBits (liftStBits RT H) (aToksBits RT H))
local notation "BLK" locHPL "," leafHPL "," stripVPL => EvenProg.probeBlockPL Tb LB Gl R₀ H d Pt (aToksBits RT H)
  locLP stripLP locHPL leafHPL stripVPL

/-- **The probe walk at the lifts on a core fits the cap of the probe fold at the relifting algebra**
(`probeFitsL_route_cuts` at `liftSelReliftTD`, whose cuts are those of the typed terms at the typed reading). -/
theorem probeFitsL_routeR (e : EL) {vals : List RT.Perms}
    (hctx : e.2.2.1.1.1 = ((PT), lensOf (PT), vals)) (hfits : EvenProg.DCtx.Fits ((PT), lensOf (PT), vals) (DT))
    (locHPL : Program ILF Pt.LEntry IXF (plBits Pt LB))
    (leafHPL : Program ILF (Fin M.blocks → Pt.Entry) IXF (pcolBits Pt LB))
    (stripVPL : Program ILF (Fin M.blocks → StripVal Pt) IXF (svColBits Pt LB)) {K1 Ω : ℕ}
    (hKn : Ω + 6 * (PT).length + 3 ≤ 20 * ((wenvLBits Tb LB Gl R₀ H d).size e + K1) + 6)
    (J : CExpr R₀.signature) (q v off : ℕ) (ρ : H) (sv : (ART).Sel) :
    ProbeFitsL Tb LB Gl R₀ d T readers hreaders un hun act Pt code₀ locLP stripLP
      (probeFoldCL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)) *
        (K1 + 3) ^ probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
          (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      (probeFoldEL RT Pt LB H K0 (EvenProg.progOutC (BLK locHPL, leafHPL, stripVPL))
        (EvenProg.progOutE (BLK locHPL, leafHPL, stripVPL)))
      locHPL leafHPL stripVPL e J q v off ρ (encTyped T un e.2.1.2 sv.1) :=
  probeFitsL_route_cuts Tb LB Gl R₀ d T readers hreaders un hun act (PT) (DT) hunlo hS (HC) Pt code₀ locLP stripLP K0 e
    (fun σ k => by
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx]
      exact cutATok_take_encTyped T un (PT) (DT) vals hfits e.2.1.2 σ.1 σ.2 k)
    (fun σ k => by
      rw [cutATokProgram_run, EvenProg.elBaseProgram_run, EvenProg.elTabProgram_run, hctx]
      exact cutATok_drop_encTyped T un (PT) (DT) vals hfits e.2.1.2 σ.1 σ.2 k)
    locHPL leafHPL stripVPL hKn J q v off ρ sv

end RunR

end SymPlGH.Record.Direct
