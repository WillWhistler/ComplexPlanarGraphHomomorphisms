module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkCapL

/-!
# The sizes and the small terms along the walk at the lifts

Section 14, at the lifts of the letters. The conditions of
`TraceOpsL` follow from those of the operations and of the outputs of the leaves and blocks, as for the walk at a state
(`sz_outO`, `q_outO_out`, `q_outO_full`). The size of an output grows by at most `K` per token where the outputs of the
leaves grow by at most `K` and a cut by at most `K - 1` (`sz_outOL`). A property `Q` of the terms passing along the
cuts, the moves and the concatenations passes along the outputs of the output-only walk where it passes along the
outputs of its leaves under `C'` (`q_outOL_out`), and along the outputs of the walk on the moved inputs where it also
passes along the outputs of its blocks under `C` (`q_outOL_full`). At a tensor product the first arm reads its part of
the input moved by the label of the arm at its left lift, which is the part of the moved input moved by the label of
the second arm (`WalkOpsL.move_move_lift`, `permLift_twist_tensor`), and the second arm its part moved at its own
left lift (`WalkOpsL.drop_move`, `permLift_drop_tensor`), where the inputs have the permutations of the layout. At a
composite the second arm reads the output of the first, which the re-lift of its input keeps (`hone`). Together these
give `TraceOpsL` (`traceOpsL_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

section Trace

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  {AL : LiftSelAlg n readers R.Perms H mv} {HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel}
  {St : Type} {enc : AL.Sel → St} {Inv : AL.Sel → Prop} {lift : Fin n → H}
  {tk dr : St → ℕ → St} {mvS : R.Perms → H → St → St} {ct : St → St → St}

/-- **The size of an output at the lifts grows by at most `K` per token** where the outputs of the leaves grow by at
most `K`, a concatenation adds at most one, the moves keep the size and a cut adds at most `Cs < K`. -/
theorem sz_outOL (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct) (sz : AL.Sel → ℕ) (Cs K : ℕ)
    (hcat : ∀ a b, sz (AL.cat a b) ≤ sz a + sz b + 1) (hmove : ∀ g l a, sz (AL.move g l a) = sz a)
    (hcut : ∀ k a, Inv a → sz (AL.take k a) + sz (AL.drop k a) ≤ sz a + Cs)
    (hout : ∀ c' y off ρ a, IsLeafC c' → Inv a → sz (HoutL c' y off ρ a) ≤ sz a + K) (hK : Cs + 1 ≤ K) :
    ∀ (s : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), Inv τ →
      sz (outOL code act inProgram outP ws AL HoutL s y off ρ τ) ≤ sz τ + K * s.tokens.length
  | .comp f g, y, off, ρ, τ, hτ => by
      simp only [outOL]
      have h1 := sz_outOL ops sz Cs K hcat hmove hcut hout hK f (y.take (nVars f)) off ρ τ hτ
      have h2 := sz_outOL ops sz Cs K hcat hmove hcut hout hK g (y.drop (nVars f)) (off + nWord f) ρ
        (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ τ)
        (inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f _ _ _ _ hτ)
      rw [tokens_length_comp]
      have e : K * (f.tokens.length + g.tokens.length + 1) = K * f.tokens.length + K * g.tokens.length + K := by
        ring
      omega
  | .tensor f g, y, off, ρ, τ, hτ => by
      simp only [outOL]
      have hτ1 := ops.inv_move (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
        (permLift (inProgram f) (permLift (outP g) ρ)) _ (ops.inv_take (inLen ws f) τ hτ)
      have hτ2 := ops.inv_drop (inLen ws f) τ hτ
      have h1 := sz_outOL ops sz Cs K hcat hmove hcut hout hK f (y.take (nVars f)) off (permLift (outP g) ρ) _ hτ1
      have h2 := sz_outOL ops sz Cs K hcat hmove hcut hout hK g (y.drop (nVars f)) (off + nWord f) ρ _ hτ2
      have h3 := hcat (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off (permLift (outP g) ρ)
        (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
          (AL.take (inLen ws f) τ)))
        (outOL code act inProgram outP ws AL HoutL g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) τ))
      have h4 := hcut (inLen ws f) τ hτ
      rw [hmove] at h1
      rw [tokens_length_tensor]
      have e : K * (f.tokens.length + g.tokens.length + 1) = K * f.tokens.length + K * g.tokens.length + K := by
        ring
      omega
  | .occ k, y, off, ρ, τ, hτ => by
      have := hout (.occ k) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.occ (S := S) k))
      simp only [outOL]
      omega
  | .read a, y, off, ρ, τ, hτ => by
      have := hout (.read a) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.read (S := S) a))
      simp only [outOL]
      omega
  | .table l s t, y, off, ρ, τ, hτ => by
      have := hout (.table l s t) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.table (S := S) l s t))
      simp only [outOL]
      omega
  | .identity w, y, off, ρ, τ, hτ => by
      have := hout (.identity w) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.identity (S := S) w))
      simp only [outOL]
      omega
  | .cup w, y, off, ρ, τ, hτ => by
      have := hout (.cup w) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.cup (S := S) w))
      simp only [outOL]
      omega
  | .cap w, y, off, ρ, τ, hτ => by
      have := hout (.cap w) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.cap (S := S) w))
      simp only [outOL]
      omega
  | .select ls, y, off, ρ, τ, hτ => by
      have := hout (.select ls) y off ρ τ trivial hτ
      have hp := Nat.le_mul_of_pos_right K (tokens_length_pos (CExpr.select (S := S) ls))
      simp only [outOL]
      omega

variable {carries : Fin S.coupons → Bool} {isIslandC : CExpr S → Bool} {Q : AL.Sel → Prop}
  {C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop}
  {C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop} (y : List (Fin d)) (c : CExpr S)

/-- **`Q` passes along the outputs of the output-only walk at the lifts** where it passes along cuts, moves,
concatenations and the outputs of the leaves under the condition `C'`. -/
theorem q_outOL_out (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)) (q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (q_move : ∀ g l a, Q a → Q (AL.move g l a)) (q_cat : ∀ a b, Q a → Q b → Q (AL.cat a b))
    (hblk : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ τ, Inv τ → Q τ → C' s (yseg y v s) off ρ τ →
      Q (HoutL s (yseg y v s) off ρ τ)) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (ρ : H) (τ : AL.Sel), Inv τ → Q τ →
      FlowOutL code act inProgram outP ws AL HoutL C' s (yseg y v s) off ρ τ →
      Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ τ) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off ρ τ hτ hq hfl
      have hfl' : FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off ρ τ ∧
          FlowOutL code act inProgram outP ws AL HoutL C' g (yseg y (v + nVars f) g) (off + nWord f) ρ
            (outOL code act inProgram outP ws AL HoutL f (yseg y v f) off ρ τ) := by
        have := hfl
        simp only [FlowOutL] at this
        rwa [yseg_comp_left, yseg_comp_right] at this
      have h1 := ihf q v (SubAt.compL hs) off ρ τ hτ hq hfl'.1
      have h2 := ihg _ _ (SubAt.compR hs) _ ρ _
        (inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f _ _ _ _ hτ) h1 hfl'.2
      simp only [outOL]
      rw [yseg_comp_left, yseg_comp_right]
      exact h2
  | tensor f g ihf ihg =>
      intro q v hs off ρ τ hτ hq hfl
      have hfl' : FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off (permLift (outP g) ρ)
            (AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ)
              (permLift (inProgram f) (permLift (outP g) ρ)) (AL.take (inLen ws f) τ)) ∧
          FlowOutL code act inProgram outP ws AL HoutL C' g (yseg y (v + nVars f) g) (off + nWord f) ρ
            (AL.drop (inLen ws f) τ) := by
        have := hfl
        simp only [FlowOutL] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have h1 := ihf q v (SubAt.tens_l hs) off _ _ (ops.inv_move _ _ _ (ops.inv_take _ _ hτ))
        (q_move _ _ _ (q_take _ _ hτ hq)) hfl'.1
      have h2 := ihg _ _ (SubAt.tens_r hs) _ _ _ (ops.inv_drop _ _ hτ) (q_drop _ _ hτ hq) hfl'.2
      simp only [outOL]
      rw [yseg_tensor_left, yseg_tensor_right]
      exact q_cat _ _ h1 h2
  | occ k => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | read a => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | table l s t => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | identity w => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | cup w => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | cap w => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl
  | select ls => exact fun q v hs off ρ τ hτ hq hfl => hblk _ q v hs trivial off ρ τ hτ hq hfl

/-- **`Q` passes along the outputs of the walk at the lifts on the moved inputs** where it passes along cuts, moves,
concatenations, the outputs of the leaves of the output-only walk under `C'` and the outputs of the blocks of the walk
under `C`, the inputs of the composites and tensor products having the permutations of the layout, when at the
composites the output of the first arm is kept by the re-lift of the input of the second arm (`hone`). -/
theorem q_outOL_full (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift)
    (hinP_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → inProgram (.comp f g) = inProgram f)
    (hinP_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → inProgram (.tensor f g) = inProgram g * inProgram f)
    (q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)) (q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (q_move : ∀ g l a, Q a → Q (AL.move g l a)) (q_cat : ∀ a b, Q a → Q b → Q (AL.cat a b))
    (hblkO : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ τ, Inv τ → Q τ → C' s (yseg y v s) off ρ τ →
      Q (HoutL s (yseg y v s) off ρ τ))
    (hblkF : ∀ s q v, SubAt c 0 0 s q v → BlockL carries isIslandC s → ∀ off ρ h t σ, Inv σ → Q σ →
      C s (yseg y v s) off ρ h t σ →
        Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ (AL.move h (permLift (inProgram s) ρ) σ))) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (ρ : H) (h : R.Perms) (t : H) (σ : AL.Sel), Inv σ →
      Q σ → FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s (yseg y v s) off ρ h t σ →
      Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ (AL.move h (permLift (inProgram s) ρ) σ)) := by
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off ρ h t σ hσ hq hfl
      by_cases hI : isIslandC (CExpr.comp f g) = true
      · have hflO : FlowOutL code act inProgram outP ws AL HoutL C' (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off ρ
            (AL.move h (permLift (inProgram (CExpr.comp f g)) ρ) σ) := by
          have := hfl
          simp only [FlowIL, hI, ↓reduceIte] at this
          exact this
        exact q_outOL_out code act inProgram outP ws y c ops q_take q_drop q_move q_cat hblkO _ q v hs off ρ _
          (ops.inv_move _ _ σ hσ) (q_move _ _ σ hq) hflO
      · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
        by_cases hO : occReadNode carries f g = true
        · have hC : C (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off ρ h t σ := by
            have := hfl
            simp only [FlowIL, hI', hO, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          exact hblkF _ q v hs ⟨hI', hO⟩ off ρ h t σ hσ hq hC
        · have hO' : occReadNode carries f g = false := by simpa using hO
          have hfl' : FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (yseg y v f) off ρ h t σ ∧
              FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift g (yseg y (v + nVars f) g)
                (off + nWord f) ρ 1 1
                (outOL code act inProgram outP ws AL HoutL f (yseg y v f) off ρ (AL.move h (permLift (inProgram f) ρ) σ)) := by
            have := hfl
            simp only [FlowIL, hI', hO', Bool.false_eq_true, ↓reduceIte] at this
            rwa [yseg_comp_left, yseg_comp_right] at this
          have h1 := ihf q v (SubAt.compL hs) off ρ h t σ hσ hq hfl'.1
          have h2 := ihg _ _ (SubAt.compR hs) _ ρ 1 1 _
            (inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f _ _ _ _
              (ops.inv_move _ _ σ hσ)) h1 hfl'.2
          have h1' := hone f g _ off ρ h t σ hσ hI' hO' hfl
          rw [yseg_comp_left] at h1'
          rw [h1'] at h2
          simp only [outOL]
          rw [yseg_comp_left, yseg_comp_right, hinP_comp f g q v hs]
          exact h2
  | tensor f g ihf ihg =>
      intro q v hs off ρ h t σ hσ hq hfl
      have hfl' : wordPerm lift (((AL.den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
          FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (yseg y v f) off
            (permLift (outP g) ρ)
            (topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * t) (AL.take (inLen ws f) σ) ∧
          FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift g (yseg y (v + nVars f) g)
            (off + nWord f) ρ h t (AL.drop (inLen ws f) σ) := by
        have := hfl
        simp only [FlowIL] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have hA : AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) (AL.move h (permLift (inProgram (CExpr.tensor f g)) ρ) σ)) =
          AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permLift (inProgram f) (permLift (outP g) ρ)) (AL.take (inLen ws f) σ) := by
        rw [ops.take_move, ops.move_move_lift, hinP_tensor f g q v hs, permLift_twist_tensor]
      have hB : AL.drop (inLen ws f) (AL.move h (permLift (inProgram (CExpr.tensor f g)) ρ) σ) =
          AL.move h (permLift (inProgram g) ρ) (AL.drop (inLen ws f) σ) := by
        rw [ops.drop_move, hfl'.1, hinP_tensor f g q v hs, permLift_drop_tensor]
      have h1 := ihf q v (SubAt.tens_l hs) off _ _ _ _ (ops.inv_take _ _ hσ) (q_take _ _ hσ hq) hfl'.2.1
      have h2 := ihg _ _ (SubAt.tens_r hs) _ _ _ _ _ (ops.inv_drop _ _ hσ) (q_drop _ _ hσ hq) hfl'.2.2
      simp only [outOL]
      rw [yseg_tensor_left, yseg_tensor_right, hA, hB]
      exact q_cat _ _ h1 h2
  | occ k => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | read a => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | table l s t' => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | identity w => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | cup w => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | cap w => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl
  | select ls => exact fun q v hs off ρ h t σ hσ hq hfl => hblkF _ q v hs trivial off ρ h t σ hσ hq hfl

/-- **The sizes and the property `Q` along the walk at the lifts** (`TraceOpsL`): the size grows by at most `K` per
token along an output and along a cut, is kept by the moves; `Q` passes along cuts, moves, concatenations and the
outputs of the leaves and blocks under the flow conditions. -/
theorem traceOpsL_of (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift)
    (hinP_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → inProgram (.comp f g) = inProgram f)
    (hinP_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → inProgram (.tensor f g) = inProgram g * inProgram f)
    (sz : AL.Sel → ℕ) (Cs K : ℕ)
    (hcat : ∀ a b, sz (AL.cat a b) ≤ sz a + sz b + 1) (hmove : ∀ g l a, sz (AL.move g l a) = sz a)
    (hcut : ∀ k a, Inv a → sz (AL.take k a) + sz (AL.drop k a) ≤ sz a + Cs)
    (hout : ∀ c' y off ρ a, IsLeafC c' → Inv a → sz (HoutL c' y off ρ a) ≤ sz a + K) (hK : Cs + 1 ≤ K)
    (q_take : ∀ k a, Inv a → Q a → Q (AL.take k a)) (q_drop : ∀ k a, Inv a → Q a → Q (AL.drop k a))
    (q_move : ∀ g l a, Q a → Q (AL.move g l a)) (q_cat : ∀ a b, Q a → Q b → Q (AL.cat a b))
    (hblkO : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → ∀ off ρ τ, Inv τ → Q τ → C' s (yseg y v s) off ρ τ →
      Q (HoutL s (yseg y v s) off ρ τ))
    (hblkF : ∀ s q v, SubAt c 0 0 s q v → BlockL carries isIslandC s → ∀ off ρ h t σ, Inv σ → Q σ →
      C s (yseg y v s) off ρ h t σ →
        Q (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off ρ (AL.move h (permLift (inProgram s) ρ) σ))) :
    TraceOpsL code act inProgram outP ws AL HoutL carries isIslandC Inv Q sz K C C' lift y c where
  sz_out := sz_outOL code act inProgram outP ws ops sz Cs K hcat hmove hcut hout hK
  sz_take k a ha := by
    have := hcut k a ha
    omega
  sz_drop k a ha := by
    have := hcut k a ha
    omega
  sz_move := hmove
  q_take := q_take
  q_drop := q_drop
  q_move := q_move
  q_out := q_outOL_out code act inProgram outP ws y c ops q_take q_drop q_move q_cat hblkO
  q_full := q_outOL_full code act inProgram outP ws y c ops hone hinP_comp hinP_tensor q_take q_drop q_move q_cat hblkO
    hblkF

end Trace

end SymPlGH.Evaluation.Odd.Record.EvenProg
