module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkQ
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFold

/-!
# The cap of the walk fold

Lemma 14.37: the walk runs in polynomial time. The columns of its blocks
and island cores are outputs of programs on an environment and a frame of bounded size, so their weights are
polynomial (`colW_of_programs`); with the sizes of the frames and results this bounds every state of the walk at a
state of the frames by a fixed polynomial `walkCap` in a common bound `N` of the sizes of the environment, the term,
its variables and the input, and of the bits per unit of size of the terms (`walk_state_le_cap`); the offsets in the
oracle stay below the number of word nodes of the term, which is at most its number of tokens (`nWord_le_tokens`). The
polynomial is fixed by the data of the evaluator and the bound of the bits per unit of size (`walkCap_poly`). For the
walk of the evaluator on the tokens of the decorated word program the fold of the walk returns the result of the walk
of the term (`walkFoldProgram_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion DecoProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}

/-! ## The columns of the blocks and island cores -/

section Columns

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {n : ℕ} {S : CouponSignature n} {G Sel St : Type}
  {eG : BitEncoding G} {eSt : BitEncoding St} {c : CExpr S} {enc : Sel → St} {Inv Q : Sel → Prop} {sz : Sel → ℕ}
  {Kn gB tB : ℕ} {E : Type} (eE : BitEncoding E) (env : E)

/-- **The columns of the blocks and island cores are outputs of programs**, so their weights are at most the output
bounds of the programs at the environment and a frame inside the run. -/
theorem colW_of_programs
    (leafRP : Program (E × WFrame G St) (WRes (Fin M.blocks → T.Entry) St) (prodBitEncoding eE (wgFrBits eG eSt))
      (wgRsBits eSt T LB))
    (islandColP : Program (E × (WFrame G St × St)) (Fin M.blocks → T.Entry)
      (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)) (colBits T LB))
    (hG : ∀ g, eG.size g ≤ gB) (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (CL eL : ℕ)
    (hL : ∀ x, (wgRsBits eSt T LB).size (leafRP.run x) ≤
      CL * ((prodBitEncoding eE (wgFrBits eG eSt)).size x + 1) ^ eL)
    (CI eI : ℕ)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)).size x + 1) ^ eI)
    (B Ob : ℕ) :
    ColW T LB (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c enc Inv Q sz Kn B Ob
      (compW T LB + tensW T LB +
        CL * (2 * eE.size env + 1 + frB gB tB B c.tokens.length (nVars c) Ob + 1) ^ eL +
        CI * (2 * eE.size env + 1 + (2 * frB gB tB B c.tokens.length (nVars c) Ob + 1 +
          2 * (B * (tB + 1) + 1)) + 1) ^ eI) := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro s q v hs off h σ hσ hq hB hO
    obtain ⟨-, hsc, -, hvc, -⟩ := SubAt.bounds hs
    have hpos := tokens_length_pos s
    have hfr : (wgFrBits eG eSt).size (0, rootAt q s, v, off, h, enc σ) ≤
        frB gB tB B c.tokens.length (nVars c) Ob :=
      frIn_size_le hG hSt (Inv := Inv) ⟨⟨σ, rfl, hσ, hq, by omega⟩, Nat.zero_le _, by simp only [rootAt]; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    have h1 := cw_le_size T LB (leafRP.run (env, (0, rootAt q s, v, off, h, enc σ))).1
    have h2 : (colBits T LB).size (leafRP.run (env, (0, rootAt q s, v, off, h, enc σ))).1 ≤
        (wgRsBits eSt T LB).size (leafRP.run (env, (0, rootAt q s, v, off, h, enc σ))) := by
      simp only [wgRsBits, prodBitEncoding_size]
      omega
    have h3 := hL (env, (0, rootAt q s, v, off, h, enc σ))
    have h4 : (prodBitEncoding eE (wgFrBits eG eSt)).size (env, (0, rootAt q s, v, off, h, enc σ)) + 1 ≤
        2 * eE.size env + 1 + frB gB tB B c.tokens.length (nVars c) Ob + 1 := by
      have e1 := prodBitEncoding_size eE (wgFrBits eG eSt) (env, (0, rootAt q s, v, off, h, enc σ))
      dsimp only at e1
      omega
    have h5 := Nat.mul_le_mul_left CL (Nat.pow_le_pow_left h4 eL)
    omega
  · intro s q v hs off h σ τ hσ hq hB hO hqτ hszτ
    obtain ⟨-, hsc, -, hvc, -⟩ := SubAt.bounds hs
    have hpos := tokens_length_pos s
    have ht := hSt τ hqτ
    have ht' : sz τ * (tB + 1) ≤ B * (tB + 1) := Nat.mul_le_mul_right _ hszτ
    have hfr : (wgFrBits eG eSt).size (10, rootAt q s, v, off, h, enc σ) ≤
        frB gB tB B c.tokens.length (nVars c) Ob :=
      frIn_size_le hG hSt (Inv := Inv) ⟨⟨σ, rfl, hσ, hq, by omega⟩, le_rfl, by simp only [rootAt]; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    have h1 := cw_le_size T LB (islandColP.run (env, ((10, rootAt q s, v, off, h, enc σ), enc τ)))
    have h2 := hI (env, ((10, rootAt q s, v, off, h, enc σ), enc τ))
    have h3 : (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)).size
          (env, ((10, rootAt q s, v, off, h, enc σ), enc τ)) + 1 ≤
        2 * eE.size env + 1 + (2 * frB gB tB B c.tokens.length (nVars c) Ob + 1 + 2 * (B * (tB + 1) + 1)) + 1 := by
      have e1 := prodBitEncoding_size eE (prodBitEncoding (wgFrBits eG eSt) eSt)
        (env, ((10, rootAt q s, v, off, h, enc σ), enc τ))
      have e2 := prodBitEncoding_size (wgFrBits eG eSt) eSt ((10, rootAt q s, v, off, h, enc σ), enc τ)
      dsimp only at e1 e2
      omega
    have h4 := Nat.mul_le_mul_left CI (Nat.pow_le_pow_left h3 eI)
    omega

end Columns

/-! ## The polynomial of the states -/

section Cap

variable (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (gB : ℕ) (tokF : ℕ → ℕ) (CL eL CI eI : ℕ)

/-- The bound of the size of a term inside the run. -/
def wcB (N : ℕ) : ℕ := N + (20 * N + 6) * N

/-- The bound of the size of a frame. -/
def wcFr (N : ℕ) : ℕ :=
  2 * 4 + 1 + (2 * N + 1 + (2 * N + 1 + (2 * N + 1 + (2 * gB + 1 + 2 * (wcB N * (tokF N + 1) + 1)))))

/-- The bound of the weights of the columns. -/
def wcW (N : ℕ) : ℕ :=
  compW T LB + tensW T LB + CL * (2 * N + 1 + wcFr gB tokF N + 1) ^ eL +
    CI * (2 * N + 1 + (2 * wcFr gB tokF N + 1 + 2 * (wcB N * (tokF N + 1) + 1)) + 1) ^ eI

/-- The bound of the size of a result. -/
def wcRes (N : ℕ) : ℕ :=
  2 * colBnd T LB (wcW T LB gB tokF CL eL CI eI N + 2 * N) + 1 + (2 * (2 * (wcB N * (tokF N + 1) + 1)) + 1 + N)

/-- **The polynomial bound of the states of the walk** with its environment, for states of the frames of at most `gB`
bits and terms of at most `tokF N` bits per unit of size. -/
def walkCap (N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (2 * ((2 * N + 2) * (wcFr gB tokF N + 1) + 1)) + 1 +
    2 * (N * (wcRes T LB gB tokF CL eL CI eI N + 1) + 1))

variable {T LB gB tokF CL eL CI eI}

/-- The frame bound at token, oracle and offset bounds below the caps at `N` is at most the frame cap. -/
theorem frB_le_cap {tB B Pb Vb Ob N : ℕ} (h1 : tB ≤ tokF N) (h3 : B ≤ wcB N) (h4 : Pb ≤ N) (h5 : Vb ≤ N)
    (h6 : Nat.size Ob ≤ N) : frB gB tB B Pb Vb Ob ≤ wcFr gB tokF N := by
  unfold frB wcFr
  gcongr

/-- The column size bound is monotone in the weight. -/
theorem colBnd_mono {W W' : ℕ} (h : W ≤ W') : colBnd T LB W ≤ colBnd T LB W' := by
  unfold colBnd
  gcongr

/-- The result bound at bounds below the caps at `N` is at most the result cap. -/
theorem resB_le_cap {tB W B nt TO N : ℕ} (h1 : tB ≤ tokF N) (h3 : B ≤ wcB N) (h4 : nt ≤ N) (h5 : Nat.size TO ≤ N)
    (hW : W ≤ wcW T LB gB tokF CL eL CI eI N) :
    resB T LB tB (W + 2 * nt) B TO ≤ wcRes T LB gB tokF CL eL CI eI N := by
  have hc := colBnd_mono (T := T) (LB := LB) (W := W + 2 * nt) (W' := wcW T LB gB tokF CL eL CI eI N + 2 * N)
    (by omega)
  unfold resB wcRes
  gcongr

/-- The state bound at bounds below the caps at `N` is at most the list bound of the frame and result caps. -/
theorem stB_le_cap {tB B nt Vb Ob W N : ℕ} (h1 : tB ≤ tokF N) (h3 : B ≤ wcB N) (h4 : nt ≤ N) (h5 : Vb ≤ N)
    (h6 : Nat.size Ob ≤ N) (hW : W ≤ wcW T LB gB tokF CL eL CI eI N) :
    stB T LB gB tB B nt Vb Ob W ≤
      2 * (2 * ((2 * N + 2) * (wcFr gB tokF N + 1) + 1)) + 1 +
        2 * (N * (wcRes T LB gB tokF CL eL CI eI N + 1) + 1) := by
  have hf := frB_le_cap (gB := gB) (Pb := nt) h1 h3 h4 h5 h6
  have hr := resB_le_cap (T := T) (LB := LB) (CL := CL) (eL := eL) (CI := CI) (eI := eI) (W := W) (nt := nt)
    h1 h3 h4 h6 hW
  unfold stB
  gcongr

/-- **The bound of the states is a fixed polynomial** when the bound of the bits per unit of size is. -/
theorem walkCap_poly (htok : PolynomiallyBoundedBy tokF (fun N => N)) :
    PolynomiallyBoundedBy (walkCap T LB gB tokF CL eL CI eI) (fun N => N) := by
  unfold walkCap wcRes wcW wcFr wcB colBnd
  repeat (first
    | exact htok
    | exact polynomiallyBoundedBy_refl _
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul
    | apply PolynomiallyBoundedBy.pow)

/-- **A cap at a bound of the sizes is a cap at the input**: at `N ≤ A (n + 1)`, `C (N + 1)^e` is at most
`C (A + 1)^e (n + 1)^e`. -/
theorem cap_le_input {C e N A m : ℕ} (hN : N ≤ A * (m + 1)) :
    C * (N + 1) ^ e ≤ C * (A + 1) ^ e * (m + 1) ^ e := by
  have h4 : N + 1 ≤ (A + 1) * (m + 1) := by
    have : A * (m + 1) + 1 ≤ (A + 1) * (m + 1) := by rw [Nat.add_mul, one_mul]; omega
    omega
  rw [Nat.mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)

end Cap

/-! ## The states of the walk -/

section Run

variable {T : EvenTables M hsize Λ val} {LB : LedgerOps Λ} {n : ℕ} {S : CouponSignature n} {G Sel St : Type}
  {eG : BitEncoding G} {eSt : BitEncoding St} {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ}
  {tenL compR tenO : ℕ → G → G} {mvI mvO : ℕ → G → St → St} {island occR : ℕ → Bool}
  {leafO : ℕ → ℕ → ℕ → G → St → (Fin M.blocks → T.Entry) × St × ℕ} {tk dr : St → ℕ → St} {ct : St → St → St}
  {isIslandC : CExpr S → Bool} {carries : Fin S.coupons → Bool} {c : CExpr S} {enc : Sel → St}
  {Inv Q : Sel → Prop} {sz : Sel → ℕ} {Kn : ℕ} {fCol : CExpr S → ℕ → ℕ → G → Sel → Fin M.blocks → T.Entry}
  {oOut fOut : CExpr S → ℕ → ℕ → G → Sel → Sel} {FlowO FlowF : CExpr S → ℕ → ℕ → G → Sel → Prop} {gB tB : ℕ}
  {E : Type} (eE : BitEncoding E) (env : E)
  (leafRP : Program (E × WFrame G St) (WRes (Fin M.blocks → T.Entry) St) (prodBitEncoding eE (wgFrBits eG eSt))
    (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame G St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)) (colBits T LB))

/-- The walk step at a state of the frames with the programs of the blocks and island cores at an environment. -/
local notation "WP" => wStepG tag start nV iL tenL compR tenO mvI mvO island occR
  (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) leafO
  (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) tk dr ct (compCol T) (tensCol T)
  (noneCol T)

/-- **Every state of the walk with its environment is within the cap** `walkCap N`, for a bound `N` of the sizes of
the environment, the term, its variables and the input, and of the bits per unit of size of the terms. -/
theorem walk_state_le_cap (roots : WalkRoots tag start nV island occR isIslandC carries c)
    (runs : WalkRuns tag start nV iL tenL compR tenO mvI mvO island occR
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) leafO
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) tk dr ct (compCol T) (tensCol T)
      (noneCol T) isIslandC carries c enc Inv fCol oOut fOut FlowO FlowF)
    (arms : TraceArms iL tenL compR tenO mvI mvO tk dr isIslandC carries c enc Inv Q sz Kn oOut fOut FlowO FlowF)
    (hG : ∀ g, eG.size g ≤ gB) (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (CL eL : ℕ)
    (hL : ∀ x, (wgRsBits eSt T LB).size (leafRP.run x) ≤
      CL * ((prodBitEncoding eE (wgFrBits eG eSt)).size x + 1) ^ eL)
    (CI eI : ℕ)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wgFrBits eG eSt) eSt)).size x + 1) ^ eI)
    (σ₀ : Sel) (h₀ : G) (hσ₀ : Inv σ₀) (hq₀ : Q σ₀) (hfl : FlowF c 0 0 h₀ σ₀) (tokF : ℕ → ℕ) (N : ℕ)
    (hE : eE.size env ≤ N) (hc : c.tokens.length ≤ N) (hv : nVars c ≤ N)
    (hB : sz σ₀ + Kn * c.tokens.length ≤ wcB N) (htB : tB ≤ tokF N) (k : ℕ) :
    (prodBitEncoding eE (wgStBits eG eSt T LB)).size (env, WP^[k] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], [])) ≤
      walkCap T LB gB tokF CL eL CI eI N := by
  have ht : Nat.size (nWord c) ≤ N := (natSize_le_self _).trans ((nWord_le_tokens c).trans hc)
  have cwH := colW_of_programs (c := c) (Inv := Inv) (Kn := Kn) eE env leafRP islandColP hG hSt CL eL hL CI eI hI
    (sz σ₀ + Kn * c.tokens.length) (nWord c)
  have hst := walk_state_size_le roots runs arms hG hSt σ₀ h₀ cwH hσ₀ hq₀ hfl k
  have hf := frB_le_cap (gB := gB) htB hB hc hv ht
  have hW : compW T LB + tensW T LB +
      CL * (2 * eE.size env + 1 + frB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c)
        (nWord c) + 1) ^ eL +
      CI * (2 * eE.size env + 1 + (2 * frB gB tB (sz σ₀ + Kn * c.tokens.length) c.tokens.length (nVars c)
        (nWord c) + 1 + 2 * ((sz σ₀ + Kn * c.tokens.length) * (tB + 1) + 1)) + 1) ^ eI ≤
      wcW T LB gB tokF CL eL CI eI N := by
    unfold wcW
    gcongr
  have hS := stB_le_cap (T := T) (LB := LB) (CL := CL) (eL := eL) (CI := CI) (eI := eI) htB hB hc hv ht hW
  set X := WP^[k] ([(0, rootAt 0 c, 0, 0, h₀, enc σ₀)], []) with hX
  have key : (wgStBits eG eSt T LB).size X ≤ 2 * (2 * ((2 * N + 2) * (wcFr gB tokF N + 1) + 1)) + 1 +
      2 * (N * (wcRes T LB gB tokF CL eL CI eI N + 1) + 1) := le_trans hst hS
  have e1 : (prodBitEncoding eE (wgStBits eG eSt T LB)).size (env, X) =
      2 * eE.size env + 1 + (wgStBits eG eSt T LB).size X := prodBitEncoding_size _ _ _
  rw [e1]
  unfold walkCap
  omega

end Run

/-! ## The walk fold of the evaluator -/

section Fold

variable (R) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (K0 CL eL CI eI : ℕ)

/-- The bound of the explicit words of the small tokens. -/
def wcLW (N : ℕ) : ℕ := 3 * N + K0

/-- The bound of the size of a small token. -/
def wcTok (N : ℕ) : ℕ :=
  2 * 2 + 1 + (2 * (2 * (wcLW K0 N * (slotSize R + 1) + 1)) + 1 + (2 * N + 1 + (2 * permsSize R + 1 + 1)))

/-- The bound of the size of a small token is a fixed polynomial. -/
theorem wcTok_poly : PolynomiallyBoundedBy (wcTok R K0) (fun N => N) := by
  unfold wcTok wcLW
  repeat (first
    | exact polynomiallyBoundedBy_refl _
    | exact PolynomiallyBoundedBy.const _
    | apply PolynomiallyBoundedBy.add
    | apply PolynomiallyBoundedBy.mul)

/-- The constant of the cap of the walk fold. -/
def walkFoldC : ℕ :=
  Classical.choose
    (walkCap_poly (T := T) (LB := LB) (gB := permsSize R) (CL := CL) (eL := eL) (CI := CI) (eI := eI)
      (wcTok_poly R K0))

/-- The exponent of the cap of the walk fold. -/
def walkFoldE : ℕ :=
  Classical.choose (Classical.choose_spec
    (walkCap_poly (T := T) (LB := LB) (gB := permsSize R) (CL := CL) (eL := eL) (CI := CI) (eI := eI)
      (wcTok_poly R K0)))

/-- The cap of the walk is at most the polynomial `walkFoldC * (N + 1) ^ walkFoldE`. -/
theorem walkCap_le_fold (N : ℕ) :
    walkCap T LB (permsSize R) (wcTok R K0) CL eL CI eI N ≤
      walkFoldC R T LB K0 CL eL CI eI * (N + 1) ^ walkFoldE R T LB K0 CL eL CI eI :=
  Classical.choose_spec (Classical.choose_spec
    (walkCap_poly (T := T) (LB := LB) (gB := permsSize R) (CL := CL) (eL := eL) (CI := CI) (eI := eI)
      (wcTok_poly R K0))) N

variable {R T LB K0 CL eL CI eI}

/-- The token bound at a word length at most `3 * N + K0` and a node of size at most `N` is at most the token cap. -/
theorem tokB_le_cap {LW JB N : ℕ} (h1 : LW ≤ 3 * N + K0) (h2 : Nat.size JB ≤ N) :
    tokB R LW JB ≤ wcTok R K0 N := by
  unfold tokB wcTok wcLW
  gcongr

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
  {ws : SymPlGH.Record.Direct.WordProgram} {P : DecoProgram}
  {D : DecoReading R}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {HoutO : CExpr R.signature → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel}
  {leaf : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.Labels R.Perms R.readerCount e →
    R.Perms → SelWord R → Fin M.blocks → T.Entry}
  {HO : CExpr R.signature → ℕ → R.Perms → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {X : CompressedExpansion R.signature} {carries : Fin R.signature.coupons → Bool}
  {isIslandC : CExpr R.signature → Bool}
  {islandH : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → (decoAlg P D).Sel → Fin M.blocks → T.Entry}
  {y : List (Fin d)} {c : CExpr R.signature} {Kn : ℕ}
  {C : CExpr R.signature → List (Fin d) → ℕ → R.Perms → (decoAlg P D).Sel → Prop}
  {C' : CExpr R.signature → List (Fin d) → ℕ → (decoAlg P D).Sel → Prop}
  {LW JB : ℕ} {E : Type} {eE : BitEncoding E}
  {tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB}
  {topP : Program (E × ℕ) R.Perms (prodBitEncoding eE NB) permsBits}
  {islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB}
  {leafRP leafOP : Program (E × WFr R) (WRs (R := R) T) (prodBitEncoding eE (wfrBits R)) (wrsBits (R := R) T LB)}
  {islandColP : Program (E × (WFr R × List (Tok R))) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wfrBits R) (termBits R))) (colBits T LB)}
  {tkP drP : Program (E × (List (Tok R) × ℕ)) (List (Tok R)) (prodBitEncoding eE (prodBitEncoding (termBits R) NB))
    (termBits R)}

/-- **The walk fold computes the result of the walk of the term**: with fuel at least the steps of the walk and the
cap of the walk fold, the fold ends with the result of the walk at the term on its input. -/
theorem walkFoldProgram_run_eq (env : E)
    (lay : WalkLayout code ws carries isIslandC y (fun p => tagP.run (env, p)) (fun p => startP.run (env, p))
      (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => topP.run (env, p))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) c)
    (lv : WalkLeaves code hr ws (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH DecoSel.tokens
      NoDupRef y (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off σ => leafOP.run (env, (5, p, yv, off, 1, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c C C')
    (ops : WalkOps (decoAlg P D) HoutO DecoSel.tokens NoDupRef (fun σ n => tkP.run (env, (σ, n)))
      (fun σ n => drP.run (env, (σ, n))) (fun h σ => σ.map (moveTok h)) (fun a b => a ++ b ++ [catTok]))
    (so : TraceOps code ws (decoAlg P D) couponOut HoutO carries isIslandC NoDupRef (SmallToks LW JB) y c ntok Kn C C')
    (hL : ∀ x, (wrsBits (R := R) T LB).size (leafRP.run x) ≤ CL * ((prodBitEncoding eE (wfrBits R)).size x + 1) ^ eL)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wfrBits R) (termBits R))).size x + 1) ^ eI)
    (σ₀ : DecoSel R R.Perms) (h₀ : R.Perms) (hσ₀ : NoDupRef σ₀) (hq₀ : SmallToks LW JB σ₀)
    (hfl : FlowI code ws (decoAlg P D) couponOut HoutO carries isIslandC C' C c (yseg y 0 c) 0 h₀ σ₀)
    (us : List Unit) (hus : stepsF isIslandC carries c ≤ us.length) (reset : E × WSt (R := R) T) (A N : ℕ)
    (hN : N ≤ A * ((prodBitEncoding (prodBitEncoding eE (wstBits (R := R) T LB)) (listBitEncoding unitBitEncoding)).size
      ((env, ([(0, rootAt 0 c, 0, 0, h₀, σ₀.tokens)], [])), us) + 1))
    (hE : eE.size env ≤ N) (hc : c.tokens.length ≤ N) (hv : nVars c ≤ N)
    (hB : ntok σ₀ + Kn * c.tokens.length ≤ wcB N) (hLW : LW ≤ 3 * N + K0) (hJB : Nat.size JB ≤ N) :
    (walkFoldP T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP reset
        (walkFoldC R T LB K0 CL eL CI eI * (A + 1) ^ walkFoldE R T LB K0 CL eL CI eI)
        (walkFoldE R T LB K0 CL eL CI eI)).run
        ((env, ([(0, rootAt 0 c, 0, 0, h₀, σ₀.tokens)], [])), us) =
      (env, ([], [resF code hr ws (decoAlg P D) couponOut HoutO T leaf HO X carries isIslandC islandH DecoSel.tokens
        y c 0 0 h₀ σ₀])) := by
  rw [walkFoldP_run T LB eE tagP startP nVP iLP topP islP occP leafRP leafOP islandColP tkP drP reset _ _ env _ us]
  · congr 1
    show (wStep (fun p => tagP.run (env, p)) (fun p => startP.run (env, p)) (fun p => nVP.run (env, p))
      (fun p => iLP.run (env, p)) (fun p => topP.run (env, p)) (fun p => islP.run (env, p))
      (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off σ => leafOP.run (env, (5, p, yv, off, 1, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
      (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun h σ => σ.map (moveTok h))
      (fun a b => a ++ b ++ [catTok]) (compCol T) (tensCol T) (noneCol T))^[us.length]
        ([(0, rootAt 0 c, 0, 0, h₀, σ₀.tokens)], []) = _
    rw [iterate_phase _ (stepsF isIslandC carries c) us.length _ hus,
      walk_full lay lv ops c 0 0 SubAt.refl 0 h₀ σ₀ [] [] hσ₀ hfl, iterate_wStep_nil]
  · intro k _
    have h1 := walk_state_le_cap (eG := permsBits (R := R)) (eSt := termBits R) eE env leafRP islandColP lay.roots
      (walk_runs lay lv ops) (trace_arms lay ops so) permsBits_size_le (fun σ hq => termBits_size_le σ hq) CL eL hL
      CI eI hI σ₀ h₀ hσ₀ hq₀ hfl (wcTok R K0) N hE hc hv hB (tokB_le_cap hLW hJB) k
    exact le_trans h1 (le_trans (walkCap_le_fold R T LB K0 CL eL CI eI N) (cap_le_input hN))

end Fold

end SymPlGH.Evaluation.Odd.Record.EvenProg
