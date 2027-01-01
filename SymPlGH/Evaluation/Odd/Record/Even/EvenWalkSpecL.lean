module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLiftOps
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpec

/-!
# The walk at the lifts computes the evaluator at the lifts

Lemma 14.37, read in the labelled frame of Lemmas 13.25, 13.27 and 14.24. Given, at
the token of the root of every subterm of a compressed expression `c` over the untyped letters, the data of the
subterm (`WalkLayoutL`: those of `WalkLayout`, the permutations of its input and output words and its top label at a
lift), the entries and outputs of the blocks at a state (`WalkLeavesL`), and the operations on an encoding of the
selected words with the laws of the moves at the lifts (`WalkOpsL`), the walk at the lifts (`wStepL`) returns, after
`stepsO` steps of the output-only walk, the output selected word of `outOL` and the number of word nodes of every
subterm (`walk_outL`), and after `stepsF` steps the column of `evalOL`, the output at the input moved by the label at
the left lift of the input, and the number of word nodes (`walk_fullL`).

The first arm of a tensor product `f ⊗ g` at the state `(ρ, h, s)` is visited at the label `top g · act t h`, `t` the
twist of `g`, on its part of the input, not moved; its output is read at that part moved by `top g · act t h` at the
left lift `l_f` of the input of `f`. This is the output that `outOL` reads: the input moved by `h` at the left lift `l`
of the whole input, cut, and moved by `top g` at `l_f`, since the move at `l` is the move by `act (l_f⁻¹ l) h` at `l_f`
(`WalkOpsL.move_move_lift`) and `l_f⁻¹ l = t` (`permLift_twist_tensor`). The second arm reads its part moved at the lift
after the letters of `f`, which is the left lift of the input of `g` (`WalkOpsL.drop_move`, `permLift_drop_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

/-! ## The lifts at a tensor product -/

section Lifts

variable {H : Type} [Group H]

/-- The left lift of the input of the first arm of a tensor product, read at the left lift of the output of the second,
differs from the left lift of the whole input by the twist of the second arm. -/
theorem permLift_twist_tensor (a b q ρ : H) :
    (permLift a (permLift q ρ))⁻¹ * permLift (b * a) ρ = permTwist b q ρ := by
  simp only [permLift, permTwist, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

/-- The lift after the input of the first arm of a tensor product is the left lift of the input of the second. -/
theorem permLift_drop_tensor (a b ρ : H) : a * permLift (b * a) ρ = permLift b ρ := by
  simp only [permLift, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end Lifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ}

section SpecL

variable {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : SymPlGH.Record.Direct.WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (T : EvenTables M hsize Λ val)
  (HL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Fin M.blocks → T.Entry)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool)
  {St : Type} (enc : AL.Sel → St) (Inv : AL.Sel → Prop)

/-! ## The conditions passed along the walk -/

variable (C : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
  (C' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) (lift : Fin n → H)

/-- **The condition `C'` at every node read as one block by the output selected words at the lifts** `outOL`, at the
part of the tuple of variables, the offset, the right lift and the input selected word passed there. -/
def FlowOutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop
  | .comp f g, y, off, ρ, τ =>
      FlowOutL f (y.take (nVars f)) off ρ τ ∧
        FlowOutL g (y.drop (nVars f)) (off + nWord f) ρ
          (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ τ)
  | .tensor f g, y, off, ρ, τ =>
      FlowOutL f (y.take (nVars f)) off (permLift (outP g) ρ)
          (AL.move (topCL code act inProgram outP g (y.drop (nVars f)) ρ) (permLift (inProgram f) (permLift (outP g) ρ))
            (AL.take (inLen ws f) τ)) ∧
        FlowOutL g (y.drop (nVars f)) (off + nWord f) ρ (AL.drop (inLen ws f) τ)
  | e, y, off, ρ, τ => C' e y off ρ τ

/-- **The condition `C` at every node read as one block by the evaluator at the lifts**, at the part of the tuple of
variables, the offset, the state and the input selected word passed there, `FlowOutL C'` along the output of every
island core, and at every tensor product `f ⊗ g` the letters of the part of the input read by `f` with the
permutation of the input word of `f`. -/
def FlowIL : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop
  | .comp f g, y, off, ρ, h, s, σ =>
      if isIslandC (.comp f g) then
        FlowOutL code act inProgram outP ws AL HoutL C' (.comp f g) y off ρ (AL.move h (permLift (inProgram (.comp f g)) ρ) σ)
      else if occReadNode carries f g then C (.comp f g) y off ρ h s σ
      else FlowIL f (y.take (nVars f)) off ρ h s σ ∧
        FlowIL g (y.drop (nVars f)) (off + nWord f) ρ 1 1
          (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ))
  | .tensor f g, y, off, ρ, h, s, σ =>
      wordPerm lift (((AL.den σ).take (inLen ws f)).map Sigma.fst) = inProgram f ∧
        FlowIL f (y.take (nVars f)) off (permLift (outP g) ρ)
            (topCL code act inProgram outP g (y.drop (nVars f)) ρ * act (permTwist (inProgram g) (outP g) ρ) h)
            (permTwist (inProgram g) (outP g) ρ * s) (AL.take (inLen ws f) σ) ∧
          FlowIL g (y.drop (nVars f)) (off + nWord f) ρ h s (AL.drop (inLen ws f) σ)
  | e, y, off, ρ, h, s, σ => C e y off ρ h s σ

/-- **The outputs of the first arms of the composites keep the re-lift of the inputs of the second
arms** (Lemma 14.37): at a composite neither an island core nor read at its output, under the
condition passed along the evaluator,
the output of the first arm on the moved input is kept by the move by `1` at the left lift of the input of the second
arm. -/
def CompRelifts : Prop :=
  ∀ (f g : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (t : H) (σ : AL.Sel), Inv σ →
    isIslandC (.comp f g) = false → occReadNode carries f g = false →
    FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift (.comp f g) y off ρ h t σ →
    AL.move 1 (permLift (inProgram g) ρ) (outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ
      (AL.move h (permLift (inProgram f) ρ) σ)) =
      outOL code act inProgram outP ws AL HoutL f (y.take (nVars f)) off ρ (AL.move h (permLift (inProgram f) ρ) σ)

/-! ## The results and the data of the walk -/

variable (y : List (Fin d))

/-- **The result of the walk at the lifts at a subterm** at a state `(ρ, h, s)`: the column of `evalOL`, the output at
the input moved by `h` at the left lift of the input, and the number of word nodes. -/
def resFL (s : CExpr S) (v off : ℕ) (st : LiftSt H R.Perms) (σ : AL.Sel) : (Fin M.blocks → T.Entry) × St × ℕ :=
  (fun col => evalOL code act inProgram outP ws AL HoutL T HL carries isIslandC s (yseg y v s) off st.1 st.2.1 st.2.2 σ
      col,
    enc (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 (AL.move st.2.1 (permLift (inProgram s) st.1) σ)),
    nWord s)

/-- **The result of the output-only walk at the lifts at a subterm**: no entries, the output at the right lift of the
state and the number of word nodes. -/
def resOL (s : CExpr S) (v off : ℕ) (st : LiftSt H R.Perms) (τ : AL.Sel) : (Fin M.blocks → T.Entry) × St × ℕ :=
  (noneCol T, enc (outOL code act inProgram outP ws AL HoutL s (yseg y v s) off st.1 τ), nWord s)

/-- A node read as one block by the walk at the lifts: not a composite or tensor product, or an occurrence read at its
output that is not an island core. -/
def BlockL : CExpr S → Prop
  | .comp f g => isIslandC (.comp f g) = false ∧ occReadNode carries f g = true
  | .tensor _ _ => False
  | _ => True

variable (tag : ℕ → ℕ) (start nV iL : ℕ → ℕ) (inPT outPT : ℕ → H) (topT : ℕ → H → R.Perms) (island occR : ℕ → Bool)
  (leafR leafO : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → (Fin M.blocks → T.Entry) × St × ℕ)
  (islandCol : ℕ → ℕ → ℕ → LiftSt H R.Perms → St → St → Fin M.blocks → T.Entry)
  (tk dr : St → ℕ → St) (mvS : R.Perms → H → St → St) (ct : St → St → St) (c : CExpr S)

/-- **The data of the subterms at the tokens of their roots, at the lifts**: those of `WalkLayout`, the permutations
of the input and output words of every subterm (`inPT`, `outPT`), the top label at a lift of the second arm of every
tensor product (`topT`), and the permutations of the input words of composites and tensor products from those of
their arms. -/
structure WalkLayoutL : Prop where
  tag_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → tag (rootAt q (.comp f g)) = 8
  tag_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → tag (rootAt q (.tensor f g)) = 9
  tag_leaf : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → tag (rootAt q s) ≠ 8 ∧ tag (rootAt q s) ≠ 9
  start_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → start (rootAt q (.comp f g) - 1) = q + f.tokens.length
  start_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v →
    start (rootAt q (.tensor f g) - 1) = q + f.tokens.length
  nV_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → nV (rootAt q f) = nVars f
  nV_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → nV (rootAt q f) = nVars f
  iL_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → iL (rootAt q f) = inLen ws f
  island_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → island (rootAt q (.comp f g)) = isIslandC (.comp f g)
  occ_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → occR (rootAt q (.comp f g)) = occReadNode carries f g
  inP_root : ∀ s q v, SubAt c 0 0 s q v → inPT (rootAt q s) = inProgram s
  outP_root : ∀ s q v, SubAt c 0 0 s q v → outPT (rootAt q s) = outP s
  top_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → ∀ ρ,
    topT (rootAt q (.tensor f g) - 1) ρ = topCL code act inProgram outP g (yseg y (v + nVars f) g) ρ
  inP_comp : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → inProgram (.comp f g) = inProgram f
  inP_tensor : ∀ f g q v, SubAt c 0 0 (.tensor f g) q v → inProgram (.tensor f g) = inProgram g * inProgram f

/-- **The blocks read by the leaf functions at a state.** -/
structure WalkLeavesL : Prop where
  leafF : ∀ s q v, SubAt c 0 0 s q v → BlockL carries isIslandC s → ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
    C s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
      leafR (rootAt q s) v off st (enc σ) =
        resFL code act inProgram outP ws AL HoutL T HL carries isIslandC enc y s v off st σ
  leafO : ∀ s q v, SubAt c 0 0 s q v → IsLeafC s → ∀ off (st : LiftSt H R.Perms) τ, Inv τ →
    C' s (yseg y v s) off st.1 τ →
      leafO (rootAt q s) v off st (enc τ) = resOL code act inProgram outP ws AL HoutL T enc y s v off st τ
  island : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → isIslandC (.comp f g) = true →
    ∀ off (st : LiftSt H R.Perms) σ, Inv σ →
      islandCol (rootAt q (.comp f g)) v off st (enc σ)
          (enc (outOL code act inProgram outP ws AL HoutL (.comp f g) (yseg y v (.comp f g)) off st.1
            (AL.move st.2.1 (permLift (inProgram (.comp f g)) st.1) σ))) =
        fun col => HL (.comp f g) (yseg y v (.comp f g)) off st.1 st.2.1 st.2.2 σ col

/-- **The term operations on the encoding and the moves at the lifts**: a cut keeps the lift of the start, the rest
after `k` letters is moved at the lift after them, and a move at one lift followed by a move at another is the move at
the second lift by the product of its label with the first label carried by the action of the lift between them.
These move laws are the change of frame of the lifted rows Lemma 14.24: in `LiftedRowLaws.row_tensor` the first
arm of a tensor product is read on its part of the input moved by `top g · act t h` at the left lift of that part,
which by these laws is the part of the input moved by `h` at the left lift of the whole input and then by `top g`. -/
structure WalkOpsL : Prop where
  tk_enc : ∀ σ k, Inv σ → tk (enc σ) k = enc (AL.take k σ)
  dr_enc : ∀ σ k, Inv σ → dr (enc σ) k = enc (AL.drop k σ)
  mv_enc : ∀ g l σ, Inv σ → mvS g l (enc σ) = enc (AL.move g l σ)
  ct_enc : ∀ a b, Inv a → Inv b → ct (enc a) (enc b) = enc (AL.cat a b)
  inv_take : ∀ k σ, Inv σ → Inv (AL.take k σ)
  inv_drop : ∀ k σ, Inv σ → Inv (AL.drop k σ)
  inv_move : ∀ g l σ, Inv σ → Inv (AL.move g l σ)
  inv_cat : ∀ a b, Inv a → Inv b → Inv (AL.cat a b)
  inv_out : ∀ e y' off ρ σ, Inv σ → Inv (HoutL e y' off ρ σ)
  take_move : ∀ k g l σ, AL.take k (AL.move g l σ) = AL.move g l (AL.take k σ)
  drop_move : ∀ k g l σ, AL.drop k (AL.move g l σ) =
    AL.move g (wordPerm lift (((AL.den σ).take k).map Sigma.fst) * l) (AL.drop k σ)
  move_move_lift : ∀ a b l l' σ, AL.move a l' (AL.move b l σ) = AL.move (a * act (l'⁻¹ * l) b) l' σ

variable {code act inProgram outP ws AL HoutL enc Inv lift tk dr mvS ct}

/-- The outputs at the lifts keep the invariant of the terms. -/
theorem inv_outOL (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct) :
    ∀ (s : CExpr S) (y' : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel), Inv τ →
      Inv (outOL code act inProgram outP ws AL HoutL s y' off ρ τ)
  | .comp f g, _, _, _, _, h => by
      simp only [outOL]
      exact inv_outOL ops g _ _ _ _ (inv_outOL ops f _ _ _ _ h)
  | .tensor f g, _, _, _, _, h => by
      simp only [outOL]
      exact ops.inv_cat _ _ (inv_outOL ops f _ _ _ _ (ops.inv_move _ _ _ (ops.inv_take _ _ h)))
        (inv_outOL ops g _ _ _ _ (ops.inv_drop _ _ h))
  | .occ _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .read _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .table _ _ _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .identity _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .cup _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .cap _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h
  | .select _, _, _, _, _, h => ops.inv_out _ _ _ _ _ h

/-! ## The runs of the walk at the lifts -/

variable {T HL carries isIslandC C C' y tag start nV iL inPT outPT topT island occR leafR leafO islandCol c}

/-- The walk at the lifts with all its data. -/
local notation "WL" => wStepL act start inPT outPT topT mvS tag nV iL island occR leafR leafO islandCol tk dr ct
  (compCol T) (tensCol T) (noneCol T)

/-- **The output-only walk at the lifts of a subterm returns its output selected word and its number of word
nodes.** -/
theorem walk_outL
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y leafR leafO islandCol c)
    (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (st : LiftSt H R.Perms) (τ : AL.Sel)
      (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)), Inv τ →
      FlowOutL code act inProgram outP ws AL HoutL C' s (yseg y v s) off st.1 τ →
      WL^[stepsO s] ((5, rootAt q s, v, off, st, enc τ) :: K, Rs) =
        (K, resOL code act inProgram outP ws AL HoutL T enc y s v off st τ :: Rs) := by
  unfold wStepL
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off st τ K Rs hτ hfl
      have hf := SubAt.compL hs
      have hg := SubAt.compR hs
      have hfl' : FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off st.1 τ ∧
          FlowOutL code act inProgram outP ws AL HoutL C' g (yseg y (v + nVars f) g) (off + nWord f) st.1
            (outOL code act inProgram outP ws AL HoutL f (yseg y v f) off st.1 τ) := by
        have := hfl
        simp only [FlowOutL] at this
        rwa [yseg_comp_left, yseg_comp_right] at this
      have e : stepsO (CExpr.comp f g) = 1 + (stepsO g + (1 + (stepsO f + 1))) := by simp only [stepsO]; omega
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        stepG_visitO_comp (lay.tag_comp f g q v hs), lay.start_comp f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, ihf q v hf off st τ _ Rs hτ hfl'.1, stepG_compMidO,
        lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_comp f g q v hs,
        ← rootAt_comp_g]
      simp only [resOL]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ st _ _ _ (inv_outOL ops f _ _ _ _ hτ) hfl'.2, stepG_compEndO]
      simp only [resOL, outOL, nWord, yseg_comp_left, yseg_comp_right]
  | tensor f g ihf ihg =>
      intro q v hs off st τ K Rs hτ hfl
      have hf := SubAt.tens_l hs
      have hg := SubAt.tens_r hs
      have hfl' : FlowOutL code act inProgram outP ws AL HoutL C' f (yseg y v f) off (permLift (outP g) st.1)
            (AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
              (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) τ)) ∧
          FlowOutL code act inProgram outP ws AL HoutL C' g (yseg y (v + nVars f) g) (off + nWord f) st.1
            (AL.drop (inLen ws f) τ) := by
        have := hfl
        simp only [FlowOutL] at this
        rwa [yseg_tensor_left, yseg_tensor_right] at this
      have e : stepsO (CExpr.tensor f g) = 1 + (stepsO g + (1 + (stepsO f + 1))) := by simp only [stepsO]; omega
      have hτ1 : Inv (AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
          (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) τ)) :=
        ops.inv_move _ _ _ (ops.inv_take _ _ hτ)
      have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
      have hO : liftTenO outPT (rootAt q (CExpr.tensor f g)) st = (permLift (outP g) st.1, st.2.1, st.2.2) := by
        simp only [liftTenO, hp, lay.outP_root g _ _ hg]
      have hM : liftMvO start inPT outPT topT mvS (rootAt q (CExpr.tensor f g)) st
            (tk (enc τ) (iL (start (rootAt q (CExpr.tensor f g) - 1) - 1))) =
          enc (AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
            (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) τ)) := by
        simp only [liftMvO]
        rw [lay.top_tensor f g q v hs, lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl,
          lay.iL_tensor f g q v hs, lay.inP_root f _ _ hf, hp, lay.outP_root g _ _ hg, ops.tk_enc τ _ hτ,
          ops.mv_enc _ _ _ (ops.inv_take _ _ hτ)]
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        stepG_visitO_tensor (lay.tag_tensor f g q v hs), hO, hM, lay.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl,
        ihf q v hf off (permLift (outP g) st.1, st.2.1, st.2.2) _ _ Rs hτ1 hfl'.1, stepG_tensMidO,
        lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_tensor f g q v hs,
        lay.iL_tensor f g q v hs, ← rootAt_tensor_g, ops.dr_enc τ _ hτ]
      simp only [resOL]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ st _ _ _ (ops.inv_drop _ _ hτ) hfl'.2, stepG_tensEndO]
      simp only [resOL, outOL, nWord, yseg_tensor_left, yseg_tensor_right]
      rw [ops.ct_enc _ _ (inv_outOL ops f _ _ _ _ hτ1) (inv_outOL ops g _ _ _ _ (ops.inv_drop _ _ hτ))]
  | occ k =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.occ k : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | read a =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.read a : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | table l s t =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.table l s t : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | identity w =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.identity w : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | cup w =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.cup w : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | cap w =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.cap w : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]
  | select ls =>
      intro q v hs off st τ K Rs hτ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsO (CExpr.select ls : CExpr S) = 1 from rfl, Function.iterate_one, stepG_visitO_leaf h8 h9,
        lv.leafO _ q v hs trivial off st τ hτ hfl]

/-- **The walk at the lifts of a subterm returns its column of `evalOL`, its output at the input moved by its label
at the left lift of its input, and its number of word nodes** (Lemma 14.37), when at every composite visited
by its arms the output of the first arm is kept by the move by `1` at the left lift of the input of the second arm, the
re-lift of that input (Lemma 14.37; `hone`). -/
theorem walk_fullL
    (lay : WalkLayoutL code act inProgram outP ws carries isIslandC y tag start nV iL inPT outPT topT island occR c)
    (lv : WalkLeavesL code act inProgram outP ws AL HoutL T HL carries isIslandC enc Inv C C' y leafR leafO islandCol c)
    (ops : WalkOpsL act AL HoutL enc Inv lift tk dr mvS ct)
    (hone : CompRelifts code act inProgram outP ws AL HoutL carries isIslandC Inv C C' lift) :
    ∀ (s : CExpr S) (q v : ℕ), SubAt c 0 0 s q v → ∀ (off : ℕ) (st : LiftSt H R.Perms) (σ : AL.Sel)
      (K : List (WFrame (LiftSt H R.Perms) St)) (Rs : List (WRes (Fin M.blocks → T.Entry) St)), Inv σ →
      FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift s (yseg y v s) off st.1 st.2.1 st.2.2 σ →
      WL^[stepsF isIslandC carries s] ((0, rootAt q s, v, off, st, enc σ) :: K, Rs) =
        (K, resFL code act inProgram outP ws AL HoutL T HL carries isIslandC enc y s v off st σ :: Rs) := by
  have hwo := walk_outL lay lv ops
  unfold wStepL at hwo ⊢
  intro s
  induction s with
  | comp f g ihf ihg =>
      intro q v hs off st σ K Rs hσ hfl
      have hf := SubAt.compL hs
      have hg := SubAt.compR hs
      have h8 := lay.tag_comp f g q v hs
      by_cases hI : isIslandC (CExpr.comp f g) = true
      · have hflO : FlowOutL code act inProgram outP ws AL HoutL C' (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off st.1
            (AL.move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ) := by
          have := hfl
          simp only [FlowIL, hI, ↓reduceIte] at this
          exact this
        have e : stepsF isIslandC carries (CExpr.comp f g) = 1 + (stepsO (CExpr.comp f g) + 1) := by
          simp only [stepsF, hI, ↓reduceIte]
          omega
        have hM : liftMvI inPT mvS (rootAt q (CExpr.comp f g)) st (enc σ) =
            enc (AL.move st.2.1 (permLift (inProgram (CExpr.comp f g)) st.1) σ) := by
          rw [liftMvI, lay.inP_root _ q v hs, ops.mv_enc _ _ _ hσ]
        rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
          stepG_visit_island h8 (by rw [lay.island_comp f g q v hs]; exact hI), hM,
          hwo (CExpr.comp f g) q v hs off (liftCompR (rootAt q (CExpr.comp f g)) st) _ _ Rs
            (ops.inv_move _ _ _ hσ) hflO,
          stepG_islandEnd]
        simp only [resOL, resFL, liftCompR]
        rw [lv.island f g q v hs hI off st σ hσ]
        simp only [evalOL, hI, Bool.true_or, ↓reduceIte]
      · have hI' : isIslandC (CExpr.comp f g) = false := by simpa using hI
        by_cases hO : occReadNode carries f g = true
        · have hC : C (CExpr.comp f g) (yseg y v (CExpr.comp f g)) off st.1 st.2.1 st.2.2 σ := by
            have := hfl
            simp only [FlowIL, hI', hO, Bool.false_eq_true, ↓reduceIte] at this
            exact this
          rw [show stepsF isIslandC carries (CExpr.comp f g) = 1 by simp [stepsF, hI', hO], Function.iterate_one,
            stepG_visit_block (fun _ => ⟨by rw [lay.island_comp f g q v hs]; exact hI',
              by rw [lay.occ_comp f g q v hs]; exact hO⟩) (by rw [h8]; decide),
            lv.leafF _ q v hs ⟨hI', hO⟩ off st σ hσ hC]
        · have hO' : occReadNode carries f g = false := by simpa using hO
          have hfl' : FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift f (yseg y v f) off st.1 st.2.1
                st.2.2 σ ∧
              FlowIL code act inProgram outP ws AL HoutL carries isIslandC C C' lift g (yseg y (v + nVars f) g)
                (off + nWord f) st.1 1 1
                (outOL code act inProgram outP ws AL HoutL f (yseg y v f) off st.1
                  (AL.move st.2.1 (permLift (inProgram f) st.1) σ)) := by
            have := hfl
            simp only [FlowIL, hI', hO', Bool.false_eq_true, ↓reduceIte] at this
            rwa [yseg_comp_left, yseg_comp_right] at this
          have e : stepsF isIslandC carries (CExpr.comp f g) =
              1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
            simp only [stepsF, hI', hO', Bool.false_eq_true, ↓reduceIte]
            omega
          have hσg := inv_outOL (code := code) (inProgram := inProgram) (outP := outP) (ws := ws) ops f (yseg y v f) off st.1 _
            (ops.inv_move st.2.1 (permLift (inProgram f) st.1) σ hσ)
          rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            Function.iterate_add_apply, Function.iterate_one,
            stepG_visit_comp h8 (by rw [lay.island_comp f g q v hs]; exact hI')
              (by rw [lay.occ_comp f g q v hs]; exact hO'), lay.start_comp f g q v hs,
            show q + f.tokens.length - 1 = rootAt q f from rfl, ihf q v hf off st σ _ Rs hσ hfl'.1, stepG_compMid,
            lay.start_comp f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_comp f g q v hs,
            ← rootAt_comp_g]
          simp only [resFL]
          rw [ihg (q + f.tokens.length) (v + nVars f) hg _ (liftCompR (rootAt q (CExpr.comp f g)) st) _ _ _ hσg
            hfl'.2, stepG_compEnd]
          have h1 := hone f g _ off st.1 st.2.1 st.2.2 σ hσ hI' hO' hfl
          rw [yseg_comp_left] at h1
          simp only [resFL, outOL, nWord, yseg_comp_left, yseg_comp_right, liftCompR, h1, lay.inP_comp f g q v hs]
          unfold compCol
          simp only [evalOL, hI', hO', Bool.false_eq_true, Bool.or_false, ↓reduceIte, yseg_comp_left,
            yseg_comp_right]
  | tensor f g ihf ihg =>
      intro q v hs off st σ K Rs hσ hfl
      have hf := SubAt.tens_l hs
      have hg := SubAt.tens_r hs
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
      have e : stepsF isIslandC carries (CExpr.tensor f g) =
          1 + (stepsF isIslandC carries g + (1 + (stepsF isIslandC carries f + 1))) := by
        simp only [stepsF]
        omega
      have hσ1 := ops.inv_take (inLen ws f) σ hσ
      have hσ2 := ops.inv_drop (inLen ws f) σ hσ
      have hp : rootAt q (CExpr.tensor f g) - 1 = rootAt (q + f.tokens.length) g := (rootAt_tensor_g q f g).symm
      have hL : liftTenL act inPT outPT topT (rootAt q (CExpr.tensor f g)) st =
          (permLift (outP g) st.1,
            topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 * act (permTwist (inProgram g) (outP g) st.1) st.2.1,
            permTwist (inProgram g) (outP g) st.1 * st.2.2) := by
        simp only [liftTenL]
        rw [lay.top_tensor f g q v hs, hp, lay.inP_root g _ _ hg, lay.outP_root g _ _ hg]
      have hA : AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1)
            (permLift (inProgram f) (permLift (outP g) st.1))
            (AL.take (inLen ws f) (AL.move st.2.1 (permLift (inProgram (CExpr.tensor f g)) st.1) σ)) =
          AL.move (topCL code act inProgram outP g (yseg y (v + nVars f) g) st.1 *
              act (permTwist (inProgram g) (outP g) st.1) st.2.1)
            (permLift (inProgram f) (permLift (outP g) st.1)) (AL.take (inLen ws f) σ) := by
        rw [ops.take_move, ops.move_move_lift, lay.inP_tensor f g q v hs, permLift_twist_tensor]
      have hB : AL.drop (inLen ws f) (AL.move st.2.1 (permLift (inProgram (CExpr.tensor f g)) st.1) σ) =
          AL.move st.2.1 (permLift (inProgram g) st.1) (AL.drop (inLen ws f) σ) := by
        rw [ops.drop_move, hfl'.1, lay.inP_tensor f g q v hs, permLift_drop_tensor]
      rw [e, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_one,
        stepG_visit_tensor (lay.tag_tensor f g q v hs), hL, lay.start_tensor f g q v hs,
        show q + f.tokens.length - 1 = rootAt q f from rfl, lay.iL_tensor f g q v hs,
        ops.tk_enc σ _ hσ, ihf q v hf off _ _ _ Rs hσ1 hfl'.2.1, stepG_tensMid,
        lay.start_tensor f g q v hs, show q + f.tokens.length - 1 = rootAt q f from rfl, lay.nV_tensor f g q v hs,
        lay.iL_tensor f g q v hs, ← rootAt_tensor_g, ops.dr_enc σ _ hσ]
      simp only [resFL]
      rw [ihg (q + f.tokens.length) (v + nVars f) hg _ st _ _ _ hσ2 hfl'.2.2, stepG_tensEnd]
      simp only [resFL, outOL, nWord, yseg_tensor_left, yseg_tensor_right]
      rw [ops.ct_enc _ _ (inv_outOL ops f _ _ _ _ (ops.inv_move _ _ _ hσ1))
        (inv_outOL ops g _ _ _ _ (ops.inv_move _ _ _ hσ2)), hA, hB]
      unfold tensCol
      simp only [evalOL, yseg_tensor_left, yseg_tensor_right]
  | occ k =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.occ k : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | read a =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.read a : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | table l s t =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.table l s t : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | identity w =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.identity w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | cup w =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.cup w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | cap w =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.cap w : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]
  | select ls =>
      intro q v hs off st σ K Rs hσ hfl
      obtain ⟨h8, h9⟩ := lay.tag_leaf _ q v hs trivial
      rw [show stepsF isIslandC carries (CExpr.select ls : CExpr S) = 1 from rfl, Function.iterate_one,
        stepG_visit_block (fun e => absurd e h8) h9, lv.leafF _ q v hs trivial off st σ hσ hfl]

end SpecL

end SymPlGH.Evaluation.Odd.Record.EvenProg
