module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCap
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkFoldL

/-!
# The size bounds of the walk at the lifts

See Section 14. The walk at the lifts of the letters (`wStepL`) is the walk at the states
`LiftSt H R.Perms` of the frames, so the size bounds of the walk at a state of the frames hold for it: its data at the
roots of the subterms (`WalkLayoutL.roots`), its runs (`walk_runs_l`, from `walk_outL` and `walk_fullL`) and the terms
it passes to the arms (`trace_arms_l`), given the sizes and the property `Q` of the terms along it (`TraceOpsL`). A
state at the lifts is encoded in at most `liftStSize` bits (`liftStBits_size_le`). Every state of the run of the walk
at the lifts from the root, with the programs of the blocks and island cores, is within the cap `walkCap N`
(`walk_state_le_capL`), and the walk fold at the lifts at a cap of that polynomial, with fuel at least the steps of the
walk, returns the result of the walk at the lifts of the term (`walkFoldPL_run_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr liftBits liftBitBound liftBits_size_le)
open SymPlGH.Record.Direct.CompileProg (NB BB)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

/-! ## The size of a state at the lifts -/

section StSize

variable [Fintype H]

variable (R H) in
/-- A bound of the size of a state at the lifts: the lift, the label and the twist. -/
def liftStSize : ℕ := 2 * liftBitBound H + 1 + (2 * permsSize R + 1 + liftBitBound H)

omit [Group H] in
/-- **A state at the lifts is encoded in at most `liftStSize` bits.** -/
theorem liftStBits_size_le (st : LiftSt H R.Perms) : (liftStBits R H).size st ≤ liftStSize R H := by
  obtain ⟨ρ, h, t⟩ := st
  have h1 := liftBits_size_le ρ
  have h2 := permsBits_size_le (R := R) h
  have h3 := liftBits_size_le t
  simp only [liftStBits, prodBitEncoding_size, liftStSize]
  omega

end StSize

/-! ## The walk at the lifts is a walk at a state of the frames -/

section Lifted

variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (Inv Q : AL.Sel → Prop) (sz : AL.Sel → ℕ)
  (Kn : ℕ) (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) (lift : Fin n → H) (y : List (Fin d)) (c : CExpr S)

/-- **The sizes and the property `Q` of the terms along the walk at the lifts**: the size grows by at most `Kn` per
token along an output at a lift, by at most `Kn` along a cut, is kept by the moves at the lifts; `Q` passes along cuts
and moves, and along the outputs at the lifts of the subterms of `c` where the flow conditions hold. -/
structure TraceOpsL : Prop where
  sz_out : ∀ (s : CExpr S) (y' : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), Inv τ →
    sz (outOL code act inProgram outP ws AL HoutL s y' off ρ τ) ≤ sz τ + Kn * s.tokens.length
  sz_take : ∀ k a, Inv a → sz (AL.take k a) ≤ sz a + Kn
  sz_drop : ∀ k a, Inv a → sz (AL.drop k a) ≤ sz a + Kn
  sz_move : ∀ g l a, sz (AL.move g l a) = sz a
  q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)
  q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a)
  q_move : ∀ g l a, Q a → Q (AL.move g l a)
  q_out : ∀ s q v, SubAt c 0 0 s q v → ∀ off ρ τ, Inv τ → Q τ →
    FlowOutL code act inProgram outP ws AL HoutL C' s (yseg y v s) off ρ τ →
    Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ τ)
  q_full : ∀ s q v, SubAt c 0 0 s q v → ∀ off ρ h t σ, Inv σ → Q σ →
    FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s (yseg y v s) off ρ h t σ →
    Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ (AL.move h (permLift (inProgram s) ρ) σ))

variable {code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz Kn C C' lift y c}
  {T : EvenTables M hsize Λ val} {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry}
  {St : Type} {enc : AL.Sel → St} {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ} {inPT outPT : ℕ → H}
  {topT : ℕ → H → R.Perms} {island occR : ℕ → Bool}
  {leafR leafO : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ}
  {islandCol : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → St → Fin M.blocks → T.Entry}
  {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}

/-- The data of the subterms at the tokens of their roots read by the walk at the lifts. -/
theorem WalkLayoutL.roots
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c) :
    WalkRoots tag start nV island occR isIslandC carries c :=
  ⟨lay.tag_comp, lay.tag_tensor, lay.tag_leaf, lay.start_comp, lay.start_tensor, lay.nV_comp, lay.nV_tensor,
    lay.island_comp, lay.occ_comp⟩

/-- **The runs of the walk at the lifts** (`walk_outL`, `walk_fullL`). -/
theorem walk_runs_l
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y leafR leafO islandCol c)
    (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift) :
    WalkRuns tag start nV iL (liftTenL act inPT outPT topT) liftCompR (liftTenO outPT) (liftMvI inPT mvS)
      (liftMvO start inPT outPT topT mvS) island occR leafR leafO islandCol tk dr ct (compCol T) (tensCol T)
      (noneCol T) isIslandC carries c enc Inv
      (fun s v off st σ col => evalOL code act inProgram outP ws AL HoutL T HL carries isIslandC s (yseg y v s) off st.1
        st.2.1 st.2.2 σ col)
      (fun s v off st τ => outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 τ)
      (fun s v off st σ => outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1
        (AL.move st.2.1 (permLift (inProgram s) st.1) σ))
      (fun s v off st τ => FlowOutL code act inProgram outP ws AL HoutL C' s (yseg y v s) off st.1 τ)
      (fun s v off st σ => FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s (yseg y v s) off st.1
        st.2.1 st.2.2 σ) :=
  ⟨walk_outL lay lv ops, walk_fullL lay lv ops hone⟩

/-- **The terms passed to the arms in the walk at the lifts.** -/
theorem trace_arms_l
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c)
    (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (so : TraceOpsL code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz Kn C C' lift y c) :
    TraceArms iL (liftTenL act inPT outPT topT) liftCompR (liftTenO outPT) (liftMvI inPT mvS)
      (liftMvO start inPT outPT topT mvS) tk dr isIslandC carries c enc Inv Q sz Kn
      (fun s v off st τ => outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 τ)
      (fun s v off st σ => outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1
        (AL.move st.2.1 (permLift (inProgram s) st.1) σ))
      (fun s v off st τ => FlowOutL code act inProgram outP ws AL HoutL C' s (yseg y v s) off st.1 τ)
      (fun s v off st σ => FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s (yseg y v s) off st.1
        st.2.1 st.2.2 σ) where
  out_small s q v hs off st τ hτ hq hfl :=
    ⟨inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops s _ _ _ _ hτ,
      so.q_out s q v hs off st.1 τ hτ hq hfl, so.sz_out s _ off st.1 τ hτ⟩
  full_small s q v hs off st σ hσ hq hfl := by
    refine ⟨inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops s _ _ _ _
      (ops.inv_move _ _ σ hσ), so.q_full s q v hs off st.1 st.2.1 st.2.2 σ hσ hq hfl, ?_⟩
    have := so.sz_out s (yseg y v s) off st.1 (AL.move st.2.1 (permLift (inProgram s) st.1) σ) (ops.inv_move _ _ σ hσ)
    rwa [so.sz_move] at this
  compO f g q v hs off st τ hfl := by
    have := hfl
    simp only [FlowOutL] at this
    rwa [yseg_comp_left, yseg_comp_right] at this
  tensO f g q v hs off st τ hτ hq hfl := by
    have hf := SubAt.tens_l hs
    have hg := SubAt.tens_r hs
    have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
    have hfl' : FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off (permLift (outP g) st.1)
          (AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
            (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) τ)) ∧
        FlowOutL code act inProgram outP ws AL HoutL C' g (yseg y (v + nVars f) g) (off + nWord f) st.1
          (AL.drop (inLen ws f) τ) := by
      have := hfl
      simp only [FlowOutL] at this
      rwa [yseg_tensor_left, yseg_tensor_right] at this
    refine ⟨AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
        (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) τ), AL.drop (inLen ws f) τ, ?_, ?_,
      ops.inv_move _ _ _ (ops.inv_take _ _ hτ), so.q_move _ _ _ (so.q_take _ _ hτ hq), ?_, ops.inv_drop _ _ hτ,
      so.q_drop _ _ hτ hq, so.sz_drop _ _ hτ, ?_, hfl'.2⟩
    · simp only [liftMvO]
      rw [lay.top_tensor f g q v hs, lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
        lay.iL_tensor f g q v hs, lay.inP_root f _ _ hf, hp, lay.outP_root g _ _ hg, ops.tk_enc τ _ hτ,
        ops.mv_enc _ _ _ (ops.inv_take _ _ hτ)]
    · rw [lay.iL_tensor f g q v hs, ops.dr_enc τ _ hτ]
    · rw [so.sz_move]
      exact so.sz_take _ _ hτ
    · show FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off
        (permLift (outPT (rootAt q (CExpr.tensor f g) - 1)) st.1) _
      rw [hp, lay.outP_root g _ _ hg]
      exact hfl'.1
  island f g q v hs hI off st σ hσ hq hfl := by
    refine ⟨AL.move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ, ?_, ops.inv_move _ _ _ hσ,
      so.q_move _ _ _ hq, (so.sz_move _ _ _).le, ?_⟩
    · rw [liftMvI, lay.inP_root _ q v hs, ops.mv_enc _ _ _ hσ]
    · have := hfl
      simp only [FlowIL, hI, ↓reduceIte] at this
      exact this
  compF f g q v hs hI hO off st σ hfl := by
    have := hfl
    simp only [FlowIL, hI, hO, Bool.false_eq_true, ↓reduceIte] at this
    rwa [yseg_comp_left, yseg_comp_right] at this
  tensF f g q v hs off st σ hσ hq hfl := by
    have hg := SubAt.tens_r hs
    have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
    have hfl' : wordPerm lift (((AL.den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
        FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (yseg y v f) off
          (permLift (outP g) st.1)
          (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1)
          (permTwist (inProgram g) (outP g) st.1 * st.2.2) (AL.take (inLen ws f) σ) ∧
        FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift g (yseg y (v + nVars f) g)
          (off + nWord f) st.1 st.2.1 st.2.2 (AL.drop (inLen ws f) σ) := by
      have := hfl
      simp only [FlowIL] at this
      rwa [yseg_tensor_left, yseg_tensor_right] at this
    have hL : liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st =
        (permLift (outP g) st.1,
          topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1,
          permTwist (inProgram g) (outP g) st.1 * st.2.2) := by
      simp only [liftTenL]
      rw [lay.top_tensor f g q v hs, hp, lay.inP_root g _ _ hg, lay.outP_root g _ _ hg]
    refine ⟨AL.take (inLen ws f) σ, AL.drop (inLen ws f) σ, ?_, ?_, ops.inv_take _ _ hσ, so.q_take _ _ hσ hq,
      so.sz_take _ _ hσ, ops.inv_drop _ _ hσ, so.q_drop _ _ hσ hq, so.sz_drop _ _ hσ, ?_, hfl'.2.2⟩
    · rw [lay.iL_tensor f g q v hs, ops.tk_enc σ _ hσ]
    · rw [lay.iL_tensor f g q v hs, ops.dr_enc σ _ hσ]
    · show FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (yseg y v f) off
        (liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st).1
        (liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st).2.1
        (liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st).2.2 (AL.take (inLen ws f) σ)
      rw [hL]
      exact hfl'.2.1

end Lifted

/-! ## The walk at the lifts with the programs of its blocks -/

section Programs

variable [Fintype H] {d : ℕ} {code : R.Perms ↪ Fin d} {inProgram outP : CExpr S → H}
  {ws : SymPlGH.Record.Direct.WordProgram}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {Inv Q : AL.Sel → Prop} {sz : AL.Sel → ℕ}
  {Kn : ℕ} {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop} {lift : Fin n → H} {y : List (Fin d)} {c : CExpr S}
  {St : Type} [Inhabited St] (eSt : BitEncoding St) (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ)
  {HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry} {enc : AL.Sel → St}
  {tB : ℕ} {E : Type} (eE : BitEncoding E) (act : H → R.Perms → R.Perms)
  (tagP startP nVP iLP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP occP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPP outPP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (topP : Program (E × (ℕ × H)) R.Perms (prodBitEncoding eE (prodBitEncoding NB (liftBits H))) permsBits)
  (mvSP : Program (E × (R.Perms × (H × St))) St
    (prodBitEncoding eE (prodBitEncoding permsBits (prodBitEncoding (liftBits H) eSt))) eSt)
  (leafRP leafOP : Program (E × WFrame (LiftSt H R.Perms) St) (WRes (Fin M.blocks → T.Entry) St)
    (prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)) (wgRsBits eSt T LB))
  (islandColP : Program (E × (WFrame (LiftSt H R.Perms) St × St)) (Fin M.blocks → T.Entry)
    (prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)) (colBits T LB))
  (tkP drP : Program (E × (St × ℕ)) St (prodBitEncoding eE (prodBitEncoding eSt NB)) eSt)
  (ctProgram : Program (St × St) St (prodBitEncoding eSt eSt) eSt) (env : E)

omit [Inhabited St] in
/-- **Every state of the walk at the lifts with its environment is within the cap** `walkCap N` at the states of
`liftStSize` bits, for a bound `N` of the sizes of the environment, the term, its variables and the input, and of the
bits per unit of size of the terms. -/
theorem walk_state_le_capL {tag : ℕ → ℕ} {start nV iL : ℕ → ℕ} {inPT outPT : ℕ → H} {topT : ℕ → H → R.Perms}
    {island occR : ℕ → Bool} {leafO : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ}
    {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) leafO
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c)
    (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift)
    (so : TraceOpsL code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz Kn C C' lift y c)
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (CL eL : ℕ)
    (hL : ∀ x, (wgRsBits eSt T LB).size (leafRP.run x) ≤
      CL * ((prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)).size x + 1) ^ eL)
    (CI eI : ℕ)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)).size x + 1) ^ eI)
    (σ₀ : AL.Sel) (st₀ : LiftSt H R.Perms) (hσ₀ : Inv σ₀) (hq₀ : Q σ₀)
    (hfl : FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift c (yseg y 0 c) 0 st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (tokF : ℕ → ℕ) (N : ℕ) (hE : eE.size env ≤ N) (hc : c.tokens.length ≤ N) (hv : nVars c ≤ N)
    (hB : sz σ₀ + Kn * c.tokens.length ≤ wcB N) (htB : tB ≤ tokF N) (k : ℕ) :
    (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB)).size
        (env, (wStepL act start inPT outPT topT mvS tag nV iL island occR
          (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ))) leafO
          (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) tk dr ct (compCol T)
          (tensCol T) (noneCol T))^[k] ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])) ≤
      walkCap T LB (liftStSize R H) tokF CL eL CI eI N :=
  walk_state_le_cap eE env leafRP islandColP lay.roots (walk_runs_l lay lv ops hone) (trace_arms_l lay ops so)
    liftStBits_size_le hSt CL eL hL CI eI hI σ₀ st₀ hσ₀ hq₀ hfl tokF N hE hc hv hB htB k

/-- The step of the fold at the lifts at an environment is the walk at the lifts at the functions of the programs. -/
theorem wStepLE_eq :
    wStepLE eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram
      env = wStepL act (fun p => startP.run (env, p)) (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p))
        (fun p ρ => topP.run (env, (p, ρ))) (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun p => tagP.run (env, p))
        (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p)) (fun p => islP.run (env, p))
        (fun p => occP.run (env, p)) (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
        (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
        (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv)))
        (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n))) (fun a b => ctProgram.run (a, b))
        (compCol T) (tensCol T) (noneCol T) := by
  funext st
  have h := (walkStepPL_run_env eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP
    islandColP tkP drP ctProgram env st).symm.trans (walkStepPL_run eSt T LB eE act tagP startP nVP iLP islP occP inPP
      outPP topP mvSP leafRP leafOP islandColP tkP drP ctProgram env st)
  exact (Prod.mk.inj h).2

/-- **The walk fold at the lifts computes the result of the walk at the lifts of the term**: with fuel at least the
steps of the walk, at a cap `Cw (A + 1)^ew` where `Cw (N + 1)^ew` bounds `walkCap N` and `N ≤ A (n + 1)` bounds the
sizes at the input of size `n`, the fold ends with the result of the walk at the term on its input. -/
theorem walkFoldPL_run_eq
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y (fun p => tagP.run (env, p))
      (fun p => startP.run (env, p)) (fun p => nVP.run (env, p)) (fun p => iLP.run (env, p))
      (fun p => inPP.run (env, p)) (fun p => outPP.run (env, p)) (fun p ρ => topP.run (env, (p, ρ)))
      (fun p => islP.run (env, p)) (fun p => occP.run (env, p)) c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y
      (fun p yv off h σ => leafRP.run (env, (0, p, yv, off, h, σ)))
      (fun p yv off h σ => leafOP.run (env, (5, p, yv, off, h, σ)))
      (fun p yv off h σ sv => islandColP.run (env, ((10, p, yv, off, h, σ), sv))) c)
    (ops : WalkOpsL act AL HoutL enc Inv lift (fun σ n => tkP.run (env, (σ, n))) (fun σ n => drP.run (env, (σ, n)))
      (fun g l τ => mvSP.run (env, (g, (l, τ)))) (fun a b => ctProgram.run (a, b)))
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift)
    (so : TraceOpsL code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz Kn C C' lift y c)
    (hSt : ∀ σ, Q σ → eSt.size (enc σ) ≤ 2 * (sz σ * (tB + 1) + 1)) (CL eL : ℕ)
    (hL : ∀ x, (wgRsBits eSt T LB).size (leafRP.run x) ≤
      CL * ((prodBitEncoding eE (wgFrBits (liftStBits R H) eSt)).size x + 1) ^ eL)
    (CI eI : ℕ)
    (hI : ∀ x, (colBits T LB).size (islandColP.run x) ≤
      CI * ((prodBitEncoding eE (prodBitEncoding (wgFrBits (liftStBits R H) eSt) eSt)).size x + 1) ^ eI)
    (σ₀ : AL.Sel) (st₀ : LiftSt H R.Perms) (hσ₀ : Inv σ₀) (hq₀ : Q σ₀)
    (hfl : FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift c (yseg y 0 c) 0 st₀.1 st₀.2.1 st₀.2.2 σ₀)
    (us : List Unit) (hus : stepsF isIslandC carries c ≤ us.length) (reset : E × WgSt (LiftSt H R.Perms) St T)
    (tokF : ℕ → ℕ) (Cw ew : ℕ) (hcap : ∀ N, walkCap T LB (liftStSize R H) tokF CL eL CI eI N ≤ Cw * (N + 1) ^ ew)
    (A N : ℕ)
    (hN : N ≤ A * ((prodBitEncoding (prodBitEncoding eE (wgStBits (liftStBits R H) eSt T LB))
      (listBitEncoding unitBitEncoding)).size ((env, ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])), us) + 1))
    (hE : eE.size env ≤ N) (hc : c.tokens.length ≤ N) (hv : nVars c ≤ N)
    (hB : sz σ₀ + Kn * c.tokens.length ≤ wcB N) (htB : tB ≤ tokF N) :
    (walkFoldPL eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP drP
        ctProgram reset (Cw * (A + 1) ^ ew) ew).run ((env, ([(0, rootAt 0 c, 0, 0, st₀, enc σ₀)], [])), us) =
      (env, ([], [resFL code act inProgram outP ws AL HoutL T HL carries isIslandC enc y c 0 0 st₀ σ₀])) := by
  rw [walkFoldPL_run eSt T LB eE act tagP startP nVP iLP islP occP inPP outPP topP mvSP leafRP leafOP islandColP tkP
    drP ctProgram reset _ _ env _ us]
  · rw [wStepLE_eq, iterate_phase _ (stepsF isIslandC carries c) us.length _ hus,
      walk_fullL lay lv ops hone c 0 0 SubAt.refl 0 st₀ σ₀ [] [] hσ₀ hfl]
    unfold wStepL
    rw [iterate_wStepG_nil]
  · intro k _
    rw [wStepLE_eq]
    exact le_trans (walk_state_le_capL eSt T LB eE act leafRP islandColP env lay lv ops hone so hSt CL eL hL CI eI hI σ₀
      st₀ hσ₀ hq₀ hfl tokF N hE hc hv hB htB k) (le_trans (hcap N) (cap_le_input hN))

end Programs

end SymPlGH.Evaluation.Odd.Record.EvenProg
