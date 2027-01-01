module

public import SymPlGH.Paper.Section14LoopsClosureWord
public import SymPlGH.Paper.Section14Loops

/-!
# Lemma 14.49 in full

At a record datum with Morita lines `M`, lifted letters `T` with twists `A` and the genuine cups and caps of their pair
words (`LoopCaps`): a closed labelled diagram `D` with the list `1` at its root defines an element `ζ` of the centre
of `R` (`twValue`), with the scalar `ζ(c)` at every block `c` (`twReadAt`). Enclosing `D` in the loop of the string of a
word `W` gives at the block `c'` the scalar `∑_c m_{c c'} ζ(c)` with
`m_{c c'} = n_{c'}^{-2} dim(the part of N ⊗ S between c and c')`; for a numbered string the part is that of the pure
numbered string, and the sum has the one term at the block that the matching assigns, with a positive weight; and for
every map `Ψ` of `N ⊗ S` commuting with both actions, its closure by the cup and the pairing of `S` drawn round its left
is the multiplication by an element of the centre whose scalar at `c'` is `n_{c'}^{-2} tr(Ψ on (N ⊗ S) · 1_{c'})`.
The enclosed diagram is the closure of the left multiplication by `ζ` (`loopU_eq_wordLoop`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.LoopsBridge

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker ComplexOrder

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} (K : LoopCaps R laws T S mat A) {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a} {act : H → R.Perms → R.Perms}
  (M : MoritaLines R laws)

theorem trace_blockPart_lifted (W : List (Fin n)) (l : H) (c c' : Fin M.blocks) :
    trace (M.blockPart (wordPassageAt T.σ (T.passage laws) W l) c c') =
      trace (M.blockPart (wordPassage (R.refPassage laws) (T.word W l)) c c') := by
  rw [T.wordPassageAt_eq_reindex laws, blockPart_reindex M, trace_submatrix_equiv]

/-- The trace of a left multiplication by a central element against a right action, in the blocks. -/
theorem traceL_central {W : Type} [Fintype W] [DecidableEq W] {Sm : Matrix (R.Reg × W) (R.Reg × W) L.K}
    (hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K)) * Sm =
      Sm * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix W W L.K))) {ζ : R.Reg → L.K} (hζ : R.IsCentral ζ) :
    traceL laws Sm ζ = ∑ c, M.coord ζ c (M.i0 c) (M.i0 c) * traceL laws Sm (M.blockUnit c) := by
  rw [traceL_expand M hS]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [M.coord_central hζ c j j, if_pos rfl]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn := M.size_ne c
  field_simp

include K in
/-- **The enclosed diagram is the closure of the left multiplication by its central element**: the reading of the
nested loops of `W` around `D` at `c'` is the scalar at `c'` of the closure round the left of the string of `W` of
`L_ζ ⊗ I`, `ζ` the value of `D` at the inner lift. -/
theorem loopU_eq_wordLoop (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n)) (ρ : H)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1) (c' : Fin M.blocks) :
    twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) =
      M.coord (wordLoopP (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ))
        (leftMulR (R.regAlgebra laws)
          (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ W ρ) D ℓ) ⊗ₖ
          (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) *ᵥ R.unit) c' (M.i0 c') (M.i0 c') := by
  have hζ := LoopCaps.isCentral_twValue (laws := laws) (mat := mat) (hreaders := hreaders) hA (leftLift T.σ W ρ) D ℓ htop
  set ζ := twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ W ρ) D ℓ with hζdef
  have hL : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) *
      (leftMulR (R.regAlgebra laws) ζ ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) =
      (leftMulR (R.regAlgebra laws) ζ ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) := by
    intro x
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← R.leftMulR_prod laws, ← R.leftMulR_prod laws,
      RecordDatum.IsCentral.prod_comm R hζ x]
  have hR := leftMul_kron_rightLin (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ))
    (passLeft_lifted T W _) ζ
  rw [(wordLoop_closure K M hA W _ hL hR).2.2 c', K.twReadAt_loopU M hA hT W ρ D ℓ htop c']
  have hS : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) *
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ)) (M.blockUnit c') =
      passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ)) (M.blockUnit c') *
        (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) := fun x =>
    leftMul_comm_rightAct _ (R.regAlgebra_assoc laws) _ (passLeft_lifted T W _) x _
  have e := traceL_central M hS hζ
  simp only [traceL] at e
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [unselWeight_eq_trace M T, ← trace_blockPart_lifted M W, MoritaLines.blockPart]
  simp only [twReadAt, ← hζdef, sq]
  ring

/-- **The weight of the loop of a string between two blocks**, `m_{c c'} = n_{c'}^{-2} dim(part of N ⊗ S between c
and c')`, the string `S` the word `W` at the lift `l`. -/
def stringWeight (T : LiftedLetters R n H) (W : List (Fin n)) (l : H) (c c' : Fin M.blocks) : L.K :=
  ((M.size c' : L.K) ^ 2)⁻¹ * (Module.finrank L.K (LinearMap.range (Matrix.toLin'
    (M.blockPart (wordPassageAt T.σ (T.passage laws) W l) c c'))) : L.K)

/-- **The weight of the loop of a numbered string**: the part is that of the pure numbered string, the range of the
transported readers at the slots `pos`. -/
def numbered_weight (T : LiftedLetters R n H) (W : List (Fin n)) (l : H)
    (pos : (i : Fin (T.word W l).length) → Fin (R.readerCount ((T.word W l).get i))) (c c' : Fin M.blocks) : L.K :=
  ((M.size c' : L.K) ^ 2)⁻¹ * (Module.finrank L.K (LinearMap.range (Matrix.toLin'
    (M.blockPart (wordPassageAt T.σ (T.passage laws) W l) c c' * T.selAtL laws W l (posNat T W l pos)))) : L.K)

include K in
/-- **Lemma 14.49** (Step 11, loops). Let `D` be a closed labelled diagram with the list `1` at its root, and
`W` a word whose string is closed round `D` by its bend, the loops ending at the lift `ρ`. Then:

* `D` defines an element `ζ` of the centre of `R`, with the scalar `ζ(c)` at the block `c`;
* the enclosed diagram has at the block `c'` the scalar `∑_c m_{c c'} ζ(c)`, with
  `m_{c c'} = n_{c'}^{-2} dim(the part of N ⊗ S between c and c')` (`stringWeight`), a nonnegative real, nonzero exactly
  when the word joins `c` to `c'`;
* if the letters of the string are given numbers (reader slots `pos`, on line letters), the part is that of the pure
  numbered string (`numbered_weight`), and the sum has the one term at the block `c` that the matching assigns to `c'`,
  with a positive weight, and is zero when it assigns none;
* more generally, for every map `Ψ` of `N ⊗ S` commuting with both actions, the closure of `Ψ` by the cup and the
  pairing of `S` drawn round its left is the multiplication by an element of the centre of `R` whose scalar at `c'` is
  `n_{c'}^{-2} tr(Ψ ρ(z_{c'}))`, the trace of `Ψ` on `(N ⊗ S) · 1_{c'}` (14.closure);
* the enclosed diagram is the closure of the left multiplication by `ζ`. -/
theorem loops_full_core (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (W : List (Fin n)) (ρ : H)
    (D : Expr S [] []) (ℓ : Expr.Labels R.Perms readers D) (htop : Expr.top D ℓ = 1) :
    R.IsCentral (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ W ρ) D ℓ) ∧
    (∀ c', twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) =
      ∑ c, stringWeight M T W (leftLift T.σ W ρ) c c' *
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ) ∧
    (∀ c c', 0 ≤ L.complexEmbedding (stringWeight M T W (leftLift T.σ W ρ) c c') ∧
      (stringWeight M T W (leftLift T.σ W ρ) c c' ≠ 0 ↔ T.wordLinks M W ρ c c')) ∧
    (∀ (pos : (i : Fin (T.word W (leftLift T.σ W ρ)).length) →
        Fin (R.readerCount ((T.word W (leftLift T.σ W ρ)).get i))),
      (∀ x ∈ T.word W (leftLift T.σ W ρ), M.isLine x) → ∀ c',
      (∀ c, M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = some c →
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
            (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) =
          numbered_weight M T W (leftLift T.σ W ρ) pos c c' *
            twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c (leftLift T.σ W ρ) D ℓ ∧
        0 < L.complexEmbedding (numbered_weight M T W (leftLift T.σ W ρ) pos c c')) ∧
      (M.leftOf (selectedAt (T.word W (leftLift T.σ W ρ)) pos) c' = none →
        twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopS W D)
          (K.loopLS hreaders W (leftLift T.σ W ρ) pos ℓ) = 0)) ∧
    (∀ (l : H) (Ψ : Matrix (R.Reg × WordIdx T.dim W) (R.Reg × WordIdx T.dim W) L.K),
      (∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) * Ψ =
        Ψ * (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K))) →
      RightLin (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l)
        (wordPassageAt T.σ (T.passage laws) W l) Ψ →
      wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ =
          R.leftMul (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) ∧
        R.IsCentral (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) ∧
        ∀ c', M.coord (wordLoopP (wordPassageAt T.σ (T.passage laws) W l) Ψ *ᵥ R.unit) c' (M.i0 c') (M.i0 c') =
          ((M.size c' : L.K) ^ 2)⁻¹ *
            trace (Ψ * passRightAct (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) W l) (M.blockUnit c'))) ∧
    (∀ c', twReadAt R laws T mat A readers (T.liftedReader readers hreaders) M c' ρ (K.loopU W D) (K.loopLU W ℓ) =
      M.coord (wordLoopP (wordPassageAt T.σ (T.passage laws) W (leftLift T.σ W ρ))
        (leftMulR (R.regAlgebra laws)
          (twValue R laws T mat A readers (T.liftedReader readers hreaders) (leftLift T.σ W ρ) D ℓ) ⊗ₖ
          (1 : Matrix (WordIdx T.dim W) (WordIdx T.dim W) L.K)) *ᵥ R.unit) c' (M.i0 c') (M.i0 c')) := by
  have hU := fun c' => SymPlGH.Paper.Loops.loops_unnumbered (hreaders := hreaders) K M hA hT W ρ D ℓ c'
  have hm : ∀ c c', stringWeight M T W (leftLift T.σ W ρ) c c' = T.unselWeight M W ρ c c' := fun c c' => by
    unfold stringWeight; exact (unselWeight_eq_partDim M T W ρ c c').symm
  have hs : ∀ pos c c', numbered_weight M T W (leftLift T.σ W ρ) pos c c' =
      T.selWeight M W (leftLift T.σ W ρ) pos c c' := fun pos c c' => by
    unfold numbered_weight; exact (selWeight_eq_partDim M T W (leftLift T.σ W ρ) pos c c').symm
  refine ⟨LoopCaps.isCentral_twValue (laws := laws) (mat := mat) (hreaders := hreaders) hA _ D ℓ htop,
    fun c' => ?_, fun c c' => ?_, fun pos hline c' => ?_, fun l Ψ hL hR => wordLoop_closure K M hA W l hL hR,
    fun c' => loopU_eq_wordLoop K M hA hT W ρ D ℓ htop c'⟩
  · simp only [hm]; exact (hU c').1 htop
  · simp only [hm]; exact ⟨(hU c').2.2.1 c, (hU c').2.2.2 c⟩
  · have hN := SymPlGH.Paper.Loops.loops_numbered (hreaders := hreaders) K M hA hT W ρ pos hline D ℓ htop c'
    refine ⟨fun c hc => ?_, hN.2⟩
    rw [hs pos c c']
    exact hN.1 c hc

end SymPlGH.Paper.LoopsBridge
