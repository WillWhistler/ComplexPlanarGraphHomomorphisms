module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLeftOld

/-!
# The pairs of slots and the relations of their images in the new codes (Section 15)

See Section 15.

For a family `F` of COPY codes on two sorts:

* `codePassPair F s`: the code `s` passing a pair of slots (one of each sort); `pairPassPair F`: a pair passing a pair;
  `openedPassPair F Pcar u`: an opened word (its pair beside its cell word) passing a pair;
* `pairLeftMul F p`: the left multiplication by a point of a pair, in the frame of one slot of each sort;
* `FrameChain.RelLeft`, `FrameChain.RelMix`, `FrameChain.RelCross`: for maps `rel t` from the pairs to the new codes,
  the left multiplication by the image of a point of the pair is the left multiplication by the point in the frame of
  the pair, and the crossings of the image of the pair with the old and the new codes are those of the pair;
* `FrameChain.relLeft_proj`, `FrameChain.relMix_proj`, `FrameChain.relCross_proj`: the same holds for the images
  projected onto the codes;
* `FrameChain.RelLeftOn B`, `FrameChain.relLeftOn_of_relLeft`, `FrameChain.relLeftOn_proj`: the left multiplication
  rule at the codes satisfying `B` only.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

/-! ### The crossings of the pairs -/

section PairCross

variable (F : CodeFamily Bool)

/-- **An old code passing a pair of slots**: the code `s` crossing the slot of sort `false`, then that of sort
`true`, from the left. -/
def codePassPair (s : Bool) :
    Matrix ((F.X false × F.X true) × (F.toFrob.code s).H) ((F.toFrob.code s).H × (F.X false × F.X true)) ℂ :=
  (successiveCablePassage (F.cross false s) (F.cross true s))ᴴ

/-- **A pair of slots passing another pair**, from the left. -/
def pairPassPair : Matrix ((F.X false × F.X true) × (F.X false × F.X true))
    ((F.X false × F.X true) × (F.X false × F.X true)) ℂ :=
  successiveCablePassage (codePassPair F false) (codePassPair F true)

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))

/-- **An opened word passing a pair of slots**, from the left: its pair passes the pair, then its cell word. -/
def openedPassPair (u : Word L) :
    Matrix ((F.X false × F.X true) × ((F.X false × F.X true) × Fine.wordTy Yl u))
      (((F.X false × F.X true) × Fine.wordTy Yl u) × (F.X false × F.X true)) ℂ :=
  successiveCablePassage (pairPassPair F) (slotPairPass (Fine.wordCar Pcar u))ᴴ

/-- **The left multiplication by a point of a pair**, in the frame of one slot of each sort, on the points of the
pairs. -/
def pairLeftMul (p : F.X false × F.X true) : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ :=
  (leftMulM (F.frameMul ![false, true]) (fun x => if pairTupEquiv' F x = p then 1 else 0)).submatrix
    (pairTupEquiv' F).symm (pairTupEquiv' F).symm

end PairCross

/-- A projection of the column put in front of a unit: the projection beside the identity. -/
theorem insertLeftUnit_proj {X : Type} [Fintype X] [DecidableEq X] (P : Matrix X X ℂ) (a : Matrix X Unit ℂ) :
    insertLeftUnit (P * a) = (P ⊗ₖ (1 : Matrix X X ℂ)) * insertLeftUnit a := by
  ext ⟨x₁, x₂⟩ y
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type, id,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  by_cases h : x₂ = y <;> simp [h]

/-- Moving a projection through a crossing and a map commuting with it. -/
theorem mul_proj_comm_aux {A B C D E H : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype H]
    (Em : Matrix A B ℂ) (T : Matrix B C ℂ) (P₁ : Matrix C C ℂ) (R : Matrix C D ℂ) (P₂ : Matrix B B ℂ)
    (P₃ : Matrix A A ℂ) (Q : Matrix A E ℂ) (O : Matrix E H ℂ) (W : Matrix H D ℂ) (hsupp : T * P₁ = P₂ * T)
    (hc : Em * P₂ = P₃ * Em) (h : Em * T * R = Q * O * W) : Em * T * (P₁ * R) = P₃ * Q * O * W :=
  calc Em * T * (P₁ * R) = Em * (T * P₁) * R := by simp only [Matrix.mul_assoc]
    _ = Em * (P₂ * T) * R := by rw [hsupp]
    _ = Em * P₂ * T * R := by simp only [Matrix.mul_assoc]
    _ = P₃ * Em * T * R := by rw [hc]
    _ = P₃ * (Em * T * R) := by simp only [Matrix.mul_assoc]
    _ = P₃ * (Q * O * W) := by rw [h]
    _ = P₃ * Q * O * W := by simp only [Matrix.mul_assoc]

namespace FrameChain

/-! ### The relations of the images of the pairs -/

section Relations

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- The multiplication relation at the codes satisfying `B`: the left multiplication by the image of a point of the
pair is, in the opened coordinates, the left multiplication by that point in the frame of the pair, at every code
`t` with `B t`. -/
def RelLeftOn (B : τ → Prop) : Prop :=
  ∀ t, B t → ∀ p : F.X false × F.X true,
    emb t * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) =
      (ofEquiv (eI t))ᴴ * (pairLeftMul F p ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ)) * ofEquiv (eI t) * emb t * (G.code t).P

/-- The crossing relation, old codes: the image of the pair passing an old code is the pair passing the code. -/
def RelMix : Prop :=
  ∀ (s : Bool) t, (M.mix s t)ᴴ * (rel t ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) =
    ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ rel t) * (codePassPair F s)ᴴ

/-- The crossing relation, new codes: the image of the pair passing a new code is, in the opened coordinates of the
code, the pair passing its opened word. -/
def RelCross : Prop :=
  ∀ t' t, (emb t' ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) * G.T t t' *
      (rel t ⊗ₖ (1 : Matrix (G.code t').H (G.code t').H ℂ)) =
    ((1 : Matrix (I t') (I t') ℂ) ⊗ₖ rel t) *
      ((openedPassPair F Pcar (lw t')).submatrix (Prod.map id (eI t')) (Prod.map (eI t') id))ᴴ *
      ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ emb t')

variable {F G M Pcar emb lw eI rel}

/-- The left multiplication by the image of a point, at the codes satisfying `B`, is unchanged by the projection onto
the code. -/
theorem relLeftOn_proj {B : τ → Prop} (h : RelLeftOn F G emb lw eI rel B) :
    RelLeftOn F G emb lw eI (fun t => (G.code t).P * rel t) B := by
  intro t hB p
  have e : (Matrix.of fun x (_ : Unit) => ((G.code t).P * rel t) x p) =
      (G.code t).P * Matrix.of fun x (_ : Unit) => rel t x p := by
    ext x u
    simp only [of_apply, Matrix.mul_apply]
  rw [e, frobeniusLeftAction, insertLeftUnit_proj, ← Matrix.mul_assoc (G.code t).m, (G.code t).supp.left_input]
  exact h t hB p

/-- The image of the pair passing an old code is unchanged by the projection onto the code. -/
theorem relMix_proj (h : RelMix F G M rel) : RelMix F G M (fun t => (G.code t).P * rel t) := by
  intro s t
  have e : ((G.code t).P * rel t) ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) =
      ((G.code t).P ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) *
        (rel t ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e' : (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ ((G.code t).P * rel t) =
      ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ (G.code t).P) *
        ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ rel t) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  rw [e, e', ← Matrix.mul_assoc, (M.laws_adj s t).support, Matrix.mul_assoc, h s t, Matrix.mul_assoc]

/-- The image of the pair passing a new code is unchanged by the projection onto the code. -/
theorem relCross_proj (h : RelCross F G Pcar emb lw eI rel) :
    RelCross F G Pcar emb lw eI (fun t => (G.code t).P * rel t) := by
  intro t' t
  have e : ((G.code t).P * rel t) ⊗ₖ (1 : Matrix (G.code t').H (G.code t').H ℂ) =
      ((G.code t).P ⊗ₖ (1 : Matrix (G.code t').H (G.code t').H ℂ)) *
        (rel t ⊗ₖ (1 : Matrix (G.code t').H (G.code t').H ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e' : (1 : Matrix (I t') (I t') ℂ) ⊗ₖ ((G.code t).P * rel t) =
      ((1 : Matrix (I t') (I t') ℂ) ⊗ₖ (G.code t).P) * ((1 : Matrix (I t') (I t') ℂ) ⊗ₖ rel t) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hc : (emb t' ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
      ((1 : Matrix (G.code t').H (G.code t').H ℂ) ⊗ₖ (G.code t).P) =
      ((1 : Matrix (I t') (I t') ℂ) ⊗ₖ (G.code t).P) * (emb t' ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, e']
  exact mul_proj_comm_aux _ _ _ _ _ _ _ _ _ (G.laws t t').support hc (h t' t)

end Relations

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
