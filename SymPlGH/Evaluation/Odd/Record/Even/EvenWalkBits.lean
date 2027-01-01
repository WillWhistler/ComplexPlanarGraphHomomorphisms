module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkTok
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkWeight
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkStepProgramL

/-!
# The sizes of the states of the walk

Lemma 14.37: the walk at a state of the frames runs through states of
polynomial size. A frame inside the run holds a state of at most `gB` bits, a term of size at most `B` encoded in at
most `tB` bits per unit of size, a position, an offset of variables and an offset in the oracle, so it is encoded in at
most `frB` bits (`frIn_size_le`). A result inside the run holds a column of weight at most `W` and two per token of the
term, an output of size at most `B` and a number of word nodes, so it is encoded in at most `resB` bits
(`resIn_size_le`). Hence every state of the walk of the term is encoded in at most `stB` bits (`walk_state_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)
open SymPlGH.Record.Direct.CompileProg (NB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## Frames and results -/

section Pieces

/-- **A bound of the size of a frame** holding a state of at most `gB` bits, a term of size at most `B` encoded in at
most `tB` bits per unit of size, a position below `Pb`, an offset of variables at most `Vb` and an offset in the oracle
at most `Ob`. -/
def frB (gB tB B Pb Vb Ob : ℕ) : ℕ :=
  2 * 4 + 1 + (2 * Pb + 1 + (2 * Vb + 1 + (2 * Nat.size Ob + 1 + (2 * gB + 1 + 2 * (B * (tB + 1) + 1)))))

/-- **A frame inside the run is encoded in at most `frB` bits**, for states of at most `gB` bits and terms with `Q`
encoded in at most `tB` bits per unit of size. -/
theorem frIn_size_le {G Sel St : Type} {eG : BitEncoding G} {eSt : BitEncoding St} {enc : Sel → St}
    {Inv Q : Sel → Prop} {sz : Sel → ℕ} {gB tB : ℕ} (hG : ∀ g, eG.size g ≤ gB)
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) {B Pb Vb Ob : ℕ} {fr : WFrame G St}
    (h : FrIn enc Inv Q sz B Pb Vb Ob fr) : (wgFrBits eG eSt).size fr ≤ frB gB tB B Pb Vb Ob := by
  obtain ⟨k, p, yv, off, g, x⟩ := fr
  obtain ⟨⟨σ, e, -, hq, hs⟩, h1, h2, h3, h4⟩ := h
  dsimp only at e h1 h2 h3 h4
  subst e
  have hk : Nat.size k ≤ 4 := Nat.size_le.mpr (by omega)
  have hp : Nat.size p ≤ Pb := (natSize_le_self p).trans (by omega)
  have hv : Nat.size yv ≤ Vb := (natSize_le_self yv).trans h3
  have ho : Nat.size off ≤ Nat.size Ob := Nat.size_le_size h4
  have hg := hG g
  have ht := hSt σ hq
  have ht' : sz σ * (tB + 1) ≤ B * (tB + 1) := Nat.mul_le_mul_right _ hs
  simp only [wgFrBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, frB]
  omega

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)

/-- A bound of the size of a column of weight at most `W`. -/
def colBnd (W : ℕ) : ℕ := 2 * (M.blocks * (2 * (LB.sizeK * (W + 1)) + finK T + 4) + 1)

/-- A column of weight at most `W` has encoding size at most `colBnd W`. -/
theorem colBits_size_le_colBnd (y : Fin M.blocks → T.Entry) {W : ℕ} (h : cw T LB y ≤ W) :
    (colBits T LB).size y ≤ colBnd T LB W := by
  have h1 := col_size_le T LB y
  have h2 : LB.sizeK * (cw T LB y + 1) ≤ LB.sizeK * (W + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : M.blocks * (2 * (LB.sizeK * (cw T LB y + 1)) + finK T + 4) ≤
      M.blocks * (2 * (LB.sizeK * (W + 1)) + finK T + 4) := Nat.mul_le_mul_left _ (by omega)
  unfold colBnd
  omega

/-- **A bound of the size of a result** with a column of weight at most `W`, an output of size at most `B` encoded in
at most `tB` bits per unit of size and at most `TO` word nodes. -/
def resB (tB W B TO : ℕ) : ℕ :=
  2 * colBnd T LB W + 1 + (2 * (2 * (B * (tB + 1) + 1)) + 1 + Nat.size TO)

/-- **A bound of the size of a state of the walk** of a term of `nt` tokens from an input of size at most `B`, with
states of at most `gB` bits, at most `Vb` variables and `Ob` word nodes, and columns of weight at most `W`. -/
def stB (gB tB B nt Vb Ob W : ℕ) : ℕ :=
  2 * (2 * ((2 * nt + 2) * (frB gB tB B nt Vb Ob + 1) + 1)) + 1 +
    2 * (nt * (resB T LB tB (W + 2 * nt) B Ob + 1) + 1)

end Pieces

/-! ## The results and the states of the run -/

section States

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {n : ℕ} {S : CouponSignature n} {G Sel St : Type}
  {eG : BitEncoding G} {eSt : BitEncoding St} {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ}
  {tenL compR tenO : ℕ → G → G} {mvI mvO : ℕ → G → St → St} {island occR : ℕ → Bool}
  {leafR leafO : ℕ → ℕ → ℕ → G → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {islandCol : ℕ → ℕ → ℕ → G → St → St → Fin M.blocks → T.Entry} {tk dr : St → ℕ → St} {ct : St → St → St}
  {isIslandC : CExpr S → Bool} {carries : Fin S.coupons → Bool} {c : CExpr S} {enc : Sel → St}
  {Inv Q : Sel → Prop} {sz : Sel → ℕ} {Kn : ℕ} {fCol : CExpr S → ℕ → ℕ → G → Sel → Fin M.blocks → T.Entry}
  {oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel} {FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop} {gB tB : ℕ}

/-- **A result inside the run is encoded in at most `resB` bits.** -/
theorem resIn_size_le (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct (compCol T)
      (tensCol T) (noneCol T) isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF)
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) {B Ob W : ℕ}
    (cwH : ColW T LB leafR islandCol c enc Inv Q sz Kn B Ob W) {r : WRes (Fin M.blocks → T.Entry) St}
    (h : ResIn c enc fCol (noneCol T) oOut fOut FlowO FlowF Inv Q sz Kn B Ob r) :
    (wgRsBits eSt T LB).size r ≤ resB T LB tB (W + 2 * c.tokens.length) B (nWord c) := by
  obtain ⟨s, q, v, off, h, σ, hs, hσ, hq, hB, hO, hr'⟩ := h
  obtain ⟨-, hsc, -, -, htc⟩ := SubAt.bounds hs
  have hto : Nat.size (nWord s) ≤ Nat.size (nWord c) := Nat.size_le_size htc
  rcases hr' with ⟨rfl, hfl⟩ | ⟨rfl, hfl⟩
  · have hcw := cw_run roots runs arms cwH s q v hs off h σ hσ hq hB hO hfl
    have hcol := colBits_size_le_colBnd T LB (fCol s v off h σ) (W := W + 2 * c.tokens.length) (by omega)
    obtain ⟨-, hqo, hszo⟩ := arms.full_small s q v hs off h σ hσ hq hfl
    have ht := hSt _ hqo
    have ht' : sz (fOut s v off h σ) * (tB + 1) ≤ B * (tB + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [wgRsBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, resB]
    omega
  · have hcol := colBits_size_le_colBnd T LB (noneCol T) (W := W + 2 * c.tokens.length)
      (by rw [cw_noneCol]; exact Nat.zero_le _)
    obtain ⟨-, hqo, hszo⟩ := arms.out_small s q v hs off h σ hσ hq hfl
    have ht := hSt _ hqo
    have ht' : sz (oOut s v off h σ) * (tB + 1) ≤ B * (tB + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [wgRsBits, NB, prodBitEncoding_size, natBitEncoding_size_eq_natSize, resB]
    omega

/-- The walk step at a state of the frames with all its data. -/
local notation "WG" => wStepG tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct
  (compCol T) (tensCol T) (noneCol T)

/-- **Every state of the walk of the term is encoded in at most `stB` bits.** -/
theorem walk_state_size_le (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR leafR leafO islandCol tk dr ct (compCol T)
      (tensCol T) (noneCol T) isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF)
    (hG : ∀ g, eG.size g ≤ gB) (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) {W : ℕ}
    (σ₀ : Sel) (h₀ : G) (cwH : ColW T LB leafR islandCol c enc Inv Q sz Kn (sz σ₀ + Kn * c.tokens.length) (nWord c) W)
    (hσ₀ : Inv σ₀) (hq₀ : Q σ₀) (hfl : FlowF c 0 0 h₀ σ₀) (k : ℕ) :
    (wgStBits eG eSt T LB).size (WG^[k] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], [])) ≤
      stB T LB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c) (nWord c) W := by
  have key : ∀ k, k ≤ stepsF isIslandC carries c →
      (wgStBits eG eSt T LB).size (WG^[k] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], [])) ≤
        stB T LB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c) (nWord c) W := by
    intro k hk
    obtain ⟨Kf, Rf, heq, hl1, hl2, hfr, hres⟩ := trace_full roots runs arms c 0 0 SubAt.refl 0 h₀ σ₀ [] [] hσ₀ hq₀
      hfl k hk
    rw [heq, List.append_nil, List.append_nil]
    have h1 := listBitEncoding_size_le (wgFrBits eG eSt) Kf
      (frB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c) (nWord c)) fun fr hfr' =>
      frIn_size_le hG hSt ((hfr fr hfr').mono le_rfl (by omega) (by omega) (by omega))
    have h2 := listBitEncoding_size_le (wgRsBits eSt T LB) Rf
      (resB T LB tB (W + 2 * c.tokens.length) (sz σ₀ + Kn * c.tokens.length) (nWord c)) fun r hr' =>
      resIn_size_le roots runs arms hSt cwH ((hres r hr').mono (by omega) (by omega))
    have h3 : Kf.length * (frB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c) (nWord c) + 1) ≤
        (2 * c.tokens.length + 2) *
          (frB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c) (nWord c) + 1) :=
      Nat.mul_le_mul_right _ hl1
    have h4 : Rf.length * (resB T LB tB (W + 2 * c.tokens.length) (sz σ₀ + Kn * c.tokens.length) (nWord c) + 1) ≤
        c.tokens.length * (resB T LB tB (W + 2 * c.tokens.length) (sz σ₀ + Kn * c.tokens.length) (nWord c) + 1) :=
      Nat.mul_le_mul_right _ hl2
    simp only [wgStBits, prodBitEncoding_size, stB]
    omega
  by_cases hk : k ≤ stepsF isIslandC carries c
  · exact key k hk
  · have e : WG^[k] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], []) =
        WG^[stepsF isIslandC carries c] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], []) := by
      rw [iterate_phase _ (stepsF isIslandC carries c) k _ (by omega), runs.full c 0 0 SubAt.refl 0 h₀ σ₀ [] [] hσ₀ hfl,
        iterate_wStepG_nil]
    rw [e]
    exact key _ le_rfl

end States

end SymPlGH.Evaluation.Odd.Record.EvenProg
