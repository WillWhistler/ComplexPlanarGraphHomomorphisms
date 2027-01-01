module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitLawsA

/-!
# The balanced bit laws: the copy, the split, the cup and the cap

Section 17, Clifford summands (the balanced actions, their associativity and the Frobenius law),
Lemma 17.16.

On a word `x y w` the right multiplication of `x` and the left multiplication of `y` by a vector at their common label
are the two products out of the word with the vector inserted between `x` and `y`: through the right action of `x` after
the inverse associator (`balR`) and through the left action on the head of `y w` (`balL`). A map out of the word
equalizing these two products therefore sees the two multiplications alike (`balance_in`). On self-adjoint blocks the
operators at the positions of a word are self-adjoint (`shapeAt_conjTranspose`), so a map into the word whose adjoint
equalizes them is seen alike by the two multiplications (`balance_out`). A map from a word to the empty word that
factors through a word of one letter by a map of left and right modules, the factor seeing only the range of a family
`Pn` on whose letter the two generators agree after `Pn` at equal labels, sees the left generator at the head and the
right generator at the end alike (`rot_in`).

At the cut these give the balanced conjuncts of the copy, the split and the cup from the balance of their adjoints, a
product (`QMidNatAdj`), and the cap from its own balance (`QMidNat`) and its factorization through the strand by the
counit (`QCapFactor`), which sees only the neutral fibre; with `QBitLawsA` the fields `hmCopy`, `hmSplit`, `hmCup` and
`hmCap` at the odd generator (`bit_copy`, `bit_split`, `bit_cup`, `bit_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- The word with a word `N` inserted after its first letter. -/
def insWord (N : Word L) : List (Fin n) → Word L
  | [] => .empty
  | x :: W => .tensor (.letter (σ x)) (.tensor N (ofList σ W))

/-- **The product of the inserted word through the right action of the first letter.** -/
def balR {N : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) :
    ∀ U : List (Fin n), F.homSpan (insWord σ N U) (ofList σ U)
  | [] => 0
  | x :: W => ⟨((actR x).1 ⊗ₖ (1 : Mat F.dim (ofList σ W) (ofList σ W))) * (assocInv (.letter (σ x)) N (ofList σ W)).1,
      F.comp_mem (assocInv _ _ _).2 (F.tensor_mem (actR x).2 (F.one_mem _))⟩

/-- **The product of the inserted word through the left action on the head of the rest.** -/
def balL {N : Word L} (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x))) :
    ∀ U : List (Fin n), F.homSpan (insWord σ N U) (ofList σ U)
  | [] => 0
  | x :: W => ⟨(1 : Mat F.dim (.letter (σ x)) (.letter (σ x))) ⊗ₖ (headActW σ actL W).1,
      F.tensor_mem (F.one_mem _) (headActW σ actL W).2⟩

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)
  (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

/-- **The operator at a position of a word, adjoint**, is the operator of the adjoint blocks. -/
theorem shapeAt_conjTranspose :
    ∀ (w : List (Fin n)) (k : ℕ) (a c : Lab),
      (shapeAt Pp.fibre σ H w k a c)ᴴ = shapeAt Pp.fibre σ (fun x a b => (H x a b)ᴴ) w k a c
  | [], _, _, _ => conjTranspose_one
  | x :: u, 0, a, c => by
    simp only [shapeAt, relKron, conjTranspose_mul, conjTranspose_conjTranspose, blockDiagonal'_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]
  | x :: u, m + 1, a, c => by
    simp only [shapeAt, relKron, conjTranspose_mul, conjTranspose_conjTranspose, blockDiagonal'_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, shapeAt_conjTranspose u m]

/-- The right balanced action applied to a vector. -/
theorem balR_mulVec {N : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (x : Fin n) (W : List (Fin n)) {a b m c : Lab} (v : R.Idx (.letter (σ x)) a b → ℂ) (e : R.Idx N b m → ℂ)
    (t : R.Idx (ofList σ W) m c → ℂ) :
    R.map (balR σ actR (x :: W)) a c *ᵥ (R.J (.letter (σ x)) (.tensor N (ofList σ W)) a c *ᵥ
        relTensorVec b v (R.J N (ofList σ W) b c *ᵥ relTensorVec m e t)) =
      R.J (.letter (σ x)) (ofList σ W) a c *ᵥ relTensorVec m (R.rightMul (actR x) e a v) t := by
  have hm := R.map_comp (assocInv (.letter (σ x)) N (ofList σ W))
    (⟨_, F.tensor_mem (actR x).2 (F.one_mem (ofList σ W))⟩ :
      F.homSpan (.tensor (.tensor (.letter (σ x)) N) (ofList σ W)) (.tensor (.letter (σ x)) (ofList σ W))) a c
  change R.map (⟨_, F.comp_mem (assocInv _ _ _).2 (F.tensor_mem (actR x).2 (F.one_mem _))⟩ :
      F.homSpan (.tensor (.letter (σ x)) (.tensor N (ofList σ W))) (.tensor (.letter (σ x)) (ofList σ W))) a c *ᵥ
    (R.J (.letter (σ x)) (.tensor N (ofList σ W)) a c *ᵥ
        relTensorVec b v (R.J N (ofList σ W) b c *ᵥ relTensorVec m e t)) =
      R.J (.letter (σ x)) (ofList σ W) a c *ᵥ relTensorVec m (R.rightMul (actR x) e a v) t
  rw [hm, ← mulVec_mulVec, R.assocInv_mulVec _ _ _ a b m c v e t]
  have hn := R.j_natural (actR x) ⟨1, F.one_mem (ofList σ W)⟩ a c m
    (R.J (.letter (σ x)) N a m *ᵥ relTensorVec b v e) t
  rw [R.map_one, one_mulVec] at hn
  exact hn

/-- The left balanced action applied to a vector. -/
theorem balL_mulVec {N : Word L} (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (x y : Fin n) (W : List (Fin n)) {a b c : Lab} (v : R.Idx (.letter (σ x)) a b → ℂ) (e : R.Idx N b b → ℂ)
    (t : R.Idx (ofList σ (y :: W)) b c → ℂ) :
    R.map (balL σ actL (x :: y :: W)) a c *ᵥ (R.J (.letter (σ x)) (.tensor N (ofList σ (y :: W))) a c *ᵥ
        relTensorVec b v (R.J N (ofList σ (y :: W)) b c *ᵥ relTensorVec b e t)) =
      R.J (.letter (σ x)) (ofList σ (y :: W)) a c *ᵥ
        relTensorVec b v (R.leftMul (headAct (actL y) (ofList σ W)) e c t) := by
  have hn := R.j_natural ⟨1, F.one_mem (.letter (σ x))⟩ (headActW σ actL (y :: W)) a c b v
    (R.J N (ofList σ (y :: W)) b c *ᵥ relTensorVec b e t)
  rw [R.map_one, one_mulVec] at hn
  exact hn

/-- **A map equalizing the two products of the inserted word sees the right multiplication of the first letter and
the left multiplication of the second alike.** -/
theorem balance_in {N Z : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x))) (u : ∀ a, R.Idx N a a → ℂ)
    {U : List (Fin n)} (g : F.homSpan (ofList σ U) Z) (hg : g.1 * (balR σ actR U).1 = g.1 * (balL σ actL U).1)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x y : Fin n) (w : List (Fin n)) (hU : U = x :: y :: w)
    (hx : ∀ a b, H x a b = R.rightMulMat (actR x) (u b) a) (hy : ∀ a b, H' y a b = R.leftMulMat (actL y) (u a) b)
    (a c : Lab) :
    R.map g a c * shapeAt Pp.fibre σ H U 0 a c = R.map g a c * shapeAt Pp.fibre σ H' U 1 a c := by
  subst hU
  refine RegularFermionFibre.matrix_ext_joined Pp.fibre _ _ fun b v t => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have e0 := RegularFermionFibre.shapeAt_cons_zero_mulVec Pp.fibre σ H x (y :: w) a c b v t
  have e1 := RegularFermionFibre.shapeAt_cons_succ_mulVec Pp.fibre σ H' x (y :: w) 0 a c b v t
  rw [e0, e1, R.shapeAt_head Pp σ H' y w (actL y) u hy b c, hx, R.rightMulMat_mulVec, R.leftMulMat_mulVec]
  erw [← R.balR_mulVec σ actR x (y :: w) v (u b) t, ← R.balL_mulVec σ actL x y w v (u b) t]
  rw [mulVec_mulVec, mulVec_mulVec, ← R.map_comp, ← R.map_comp]
  congr 2
  exact Subtype.ext hg

/-- **A map into a word whose adjoint equalizes the two products of the inserted word is seen alike by the right
multiplication of the first letter and the left multiplication of the second**, for self-adjoint blocks. -/
theorem balance_out {N Z : Word L} (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x))) (u : ∀ a, R.Idx N a a → ℂ)
    {W : List (Fin n)} (g : F.homSpan Z (ofList σ W))
    (hg : g.1ᴴ * (balR σ actR W).1 = g.1ᴴ * (balL σ actL W).1)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x y : Fin n) (w : List (Fin n)) (hW : W = x :: y :: w)
    (hx : ∀ a b, H x a b = R.rightMulMat (actR x) (u b) a) (hy : ∀ a b, H' y a b = R.leftMulMat (actL y) (u a) b)
    (hsx : ∀ a b, (H x a b)ᴴ = H x a b) (hsy : ∀ a b, (H' y a b)ᴴ = H' y a b) (a c : Lab) :
    shapeAt Pp.fibre σ H W 0 a c * R.map g a c = shapeAt Pp.fibre σ H' W 1 a c * R.map g a c := by
  have hb := R.balance_in σ Pp H actR actL u ⟨g.1ᴴ, F.adjoint_mem g.2⟩ hg H' x y w hW hx hy a c
  rw [R.map_adjoint] at hb
  subst hW
  have e0 : (shapeAt Pp.fibre σ H (x :: y :: w) 0 a c)ᴴ = shapeAt Pp.fibre σ H (x :: y :: w) 0 a c := by
    rw [R.shapeAt_conjTranspose σ Pp H]
    exact congrFun (congrFun (shapeAt_congr Pp.fibre σ _ H (x :: y :: w) 0 (by simp)
      (funext fun a => funext fun b => hsx a b)) a) c
  have e1 : (shapeAt Pp.fibre σ H' (x :: y :: w) 1 a c)ᴴ = shapeAt Pp.fibre σ H' (x :: y :: w) 1 a c := by
    rw [R.shapeAt_conjTranspose σ Pp H']
    exact congrFun (congrFun (shapeAt_congr Pp.fibre σ _ H' (x :: y :: w) 1 (by simp)
      (funext fun a => funext fun b => hsy a b)) a) c
  calc shapeAt Pp.fibre σ H (x :: y :: w) 0 a c * R.map g a c
      = ((R.map g a c)ᴴ * (shapeAt Pp.fibre σ H (x :: y :: w) 0 a c)ᴴ)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    _ = ((R.map g a c)ᴴ * (shapeAt Pp.fibre σ H' (x :: y :: w) 1 a c)ᴴ)ᴴ := by rw [e0, e1, hb]
    _ = shapeAt Pp.fibre σ H' (x :: y :: w) 1 a c * R.map g a c := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- **A map to the empty word factoring through a word of one letter by a map of left and right modules** sees the
left generator at the head of its word and the right generator at the end alike, when the factor sees only the range of
a family `Pn` and the two agree after `Pn` on the letter at equal labels. -/
theorem rot_in {N : Word L} (actL : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (actR : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) (u : ∀ a, R.Idx N a a → ℂ)
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    {U Z : List (Fin n)} (g : F.homSpan (ofList σ U) (ofList σ Z)) (z : Fin n)
    (Φ : F.homSpan (ofList σ U) (ofList σ [z])) (e : F.homSpan (ofList σ [z]) (ofList σ Z)) (hge : g.1 = e.1 * Φ.1)
    (hΦL : Φ.1 * (headActW σ actL U).1 = (headActW σ actL [z]).1 * ((1 : Mat F.dim N N) ⊗ₖ Φ.1))
    (hΦR : Φ.1 * (tailActW σ actR U).1 = (tailActW σ actR [z]).1 * (Φ.1 ⊗ₖ (1 : Mat F.dim N N)))
    (hZ : Z = []) (x y : Fin n) (U' : List (Fin n)) (hU0 : U = x :: U') (hU1 : U = (x :: U').dropLast ++ [y])
    (hx : ∀ a b, H x a b = R.leftMulMat (actL x) (u a) b) (hzL : ∀ a b, H z a b = R.leftMulMat (actL z) (u a) b)
    (hy : ∀ a b, H' y a b = R.rightMulMat (actR y) (u b) a) (hzR : ∀ a b, H' z a b = R.rightMulMat (actR z) (u b) a)
    (Pn : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (hzz : ∀ a, Pn z a a * H z a a = Pn z a a * H' z a a) (a c : Lab)
    (hGe : R.map e a c * shapeAt Pp.fibre σ Pn [z] 0 a c = R.map e a c) :
    R.map g a c * shapeAt Pp.fibre σ H U 0 a c =
      R.map g a c * shapeAt Pp.fibre σ H' U ((x :: U').dropLast.length) a c := by
  have hg : g = ⟨e.1 * Φ.1, F.comp_mem Φ.2 e.2⟩ := Subtype.ext hge
  rw [hg, R.map_comp, Matrix.mul_assoc, Matrix.mul_assoc,
    ← R.head_comm σ Pp H actL u Φ hΦL x z U' [] hU0 rfl hx hzL a c,
    ← R.tail_comm σ Pp H' actR u Φ hΦR y z _ [] hU1 rfl hy hzR a c, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  first | refine congrArg (fun t => t * _) ?_ | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact R.counit_diag σ Pp H H' Pn z rfl hZ hzz a c (R.map e a c) hGe

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- **The coupon map of a role equalizes the two products of its input word with the generator inserted after the
first letter** (the balanced identity on the input). -/
def QMidNat {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1 * (RegularFibre.balR (someL (physLetterT T R))
      (fun x => actR (someL (physLetterT T R) x)) (cutSigIn T R k)).1 =
    (cutCoupon T R k h).1 * (RegularFibre.balL (someL (physLetterT T R))
      (fun x => actL (someL (physLetterT T R) x)) (cutSigIn T R k)).1

/-- **The adjoint of the coupon map of a role equalizes the two products of its output word with the generator
inserted after the first letter** (the balanced identity of the adjoint, a product). -/
def QMidNatAdj {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1ᴴ * (RegularFibre.balR (someL (physLetterT T R))
      (fun x => actR (someL (physLetterT T R) x)) (cutSigOut T R k)).1 =
    (cutCoupon T R k h).1ᴴ * (RegularFibre.balL (someL (physLetterT T R))
      (fun x => actL (someL (physLetterT T R) x)) (cutSigOut T R k)).1

/-- **The cap factors through the strand by a map of left and right modules** (the cap is the counit after the adjoint
cup): the factor has every property of the counit. -/
def QCapFactor {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cap o)))) : Prop :=
  ∃ (Φ : (cutPalB pd).homSpan (ofList (someL (physLetterT T R)) (cutSigIn T R (.cap o)))
      (ofList (someL (physLetterT T R)) [(physRoles T R).letter .even]))
    (e : (cutPalB pd).homSpan (ofList (someL (physLetterT T R)) [(physRoles T R).letter .even])
      (ofList (someL (physLetterT T R)) (cutSigOut T R (.cap o)))),
    (cutCoupon T R (.cap o) h).1 = e.1 * Φ.1 ∧
    Φ.1 * (RegularFibre.headActW (someL (physLetterT T R)) (fun x => actL (someL (physLetterT T R) x))
        (cutSigIn T R (.cap o))).1 =
      (RegularFibre.headActW (someL (physLetterT T R)) (fun x => actL (someL (physLetterT T R) x))
        [(physRoles T R).letter .even]).1 *
        ((1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) ⊗ₖ Φ.1) ∧
    Φ.1 * (RegularFibre.tailActW (someL (physLetterT T R)) (fun x => actR (someL (physLetterT T R) x))
        (cutSigIn T R (.cap o))).1 =
      (RegularFibre.tailActW (someL (physLetterT T R)) (fun x => actR (someL (physLetterT T R) x))
        [(physRoles T R).letter .even]).1 *
        (Φ.1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL))) ∧
    ∀ Q : (∀ {W₁ W₂ : List (Fin (physTables T R).letters)}, (cutPalB pd).homSpan
        (ofList (someL (physLetterT T R)) W₁) (ofList (someL (physLetterT T R)) W₂) → Prop),
      (∀ hco : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit)), Q (cutCoupon T R .counit hco)) → Q e

variable {T carrier actL actR u}

section Laws

variable (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
  (hsL : ∀ y, carrier y → ∀ a b, (Rg.leftMulMat (actL y) (u a) b)ᴴ = Rg.leftMulMat (actL y) (u a) b)
  (hsR : ∀ y, carrier y → ∀ a b, (Rg.rightMulMat (actR y) (u b) a)ᴴ = Rg.rightMulMat (actR y) (u b) a)
include hcA hcX

/-- The left odd generators are self-adjoint when the left multiplications are. -/
theorem oddGenL_selfAdjoint (hs : ∀ y, carrier y → ∀ a b, (Rg.leftMulMat (actL y) (u a) b)ᴴ =
      Rg.leftMulMat (actL y) (u a) b) {y : PLetter Lf.period} (hy : carrier y) {i : Unit} {p q : Fin 1} (a b : J₀) :
    (oddGenL (Rg := Rg) carrier actL u y i p q a b)ᴴ = oddGenL (Rg := Rg) carrier actL u y i p q a b := by
  rw [oddGenL_carrier hy]
  exact hs y hy a b

/-- The right odd generators are self-adjoint when the right multiplications are. -/
theorem oddGenR_selfAdjoint (hs : ∀ y, carrier y → ∀ a b, (Rg.rightMulMat (actR y) (u b) a)ᴴ =
      Rg.rightMulMat (actR y) (u b) a) {y : PLetter Lf.period} (hy : carrier y) {i : Unit} {p q : Fin 1} (a b : J₀) :
    (oddGenR (Rg := Rg) carrier actR u y i p q a b)ᴴ = oddGenR (Rg := Rg) carrier actR u y i p q a b := by
  rw [oddGenR_carrier hy]
  exact hs y hy a b

include hsL hsR

/-- **The bit law of the copy** (`hmCopy` at the odd generator). -/
theorem bit_copy
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QHeadNat T actL R .copy h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QTailNat T actR R .copy h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h, QMidNatAdj T actL actR R .copy h) :
    UnitLawCopy T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R h i p q a c
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  exact ⟨bit_copy_left Pp hcA hcX hL R h a c, bit_copy_right Pp hcA hcX hR R h a c,
    RegularFibre.balance_out Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x))
      (fun x => actL (someL (physLetterT T R) x)) u (cutCoupon T R .copy h) (hM R h) _ _ _ []
      (cutSigOut_copy T R) (oddGenR_carrier hcA) (oddGenL_carrier hcA) (oddGenR_selfAdjoint hcA hcX hsR hcA)
      (oddGenL_selfAdjoint hcA hcX hsL hcA) a c⟩

/-- **The bit law of the split** (`hmSplit` at the odd generator). -/
theorem bit_split
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QHeadNat T actL R (.split o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QTailNat T actR R (.split o) h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNatAdj T actL actR R (.split o) h) :
    UnitLawSplit T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R o h i p q a c
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  exact ⟨bit_split_left Pp hcA hcX hL R o h a c, bit_split_right Pp hcA hcX hR R o h a c,
    RegularFibre.balance_out Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x))
      (fun x => actL (someL (physLetterT T R) x)) u (cutCoupon T R (.split o) h) (hM R o h) _ _ _ []
      (cutSigOut_split T R o) (oddGenR_carrier (hcX o)) (oddGenL_carrier hcA)
      (oddGenR_selfAdjoint hcA hcX hsR (hcX o)) (oddGenL_selfAdjoint hcA hcX hsL hcA) a c⟩

/-- **The bit law of the cup** (`hmCup` at the odd generator). -/
theorem bit_cup
    (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QHeadNat T actL R (.cup o) h)
    (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QTailNat T actR R (.cup o) h)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QMidNatAdj T actL actR R (.cup o) h) :
    UnitLawCup T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R o h i p q a c
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  exact ⟨bit_cup_left Pp hcA hcX hL R o h a c, bit_cup_right Pp hcA hcX hR R o h a c,
    RegularFibre.balance_out Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x))
      (fun x => actL (someL (physLetterT T R) x)) u (cutCoupon T R (.cup o) h) (hM R o h) _ _ _ []
      (cutSigOut_cup T R o) (oddGenR_carrier (hcX o)) (oddGenL_carrier (hcX (!o)))
      (oddGenR_selfAdjoint hcA hcX hsR (hcX o)) (oddGenL_selfAdjoint hcA hcX hsL (hcX (!o))) a c⟩

/-- **The bit law of the cap** (`hmCap` at the odd generator), when the counit sees only the range of `Pn` and the
generators agree after `Pn` on the strand at equal labels. -/
theorem bit_cap (Pn : ∀ y : PLetter Lf.period, ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)
    (hcen : ∀ a, Pn (cutL .even) a a * Rg.leftMulMat (actL (cutL .even)) (u a) a =
      Pn (cutL .even) a a * Rg.rightMulMat (actR (cutL .even)) (u a) a)
    (hco : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (a c : J₀),
      cutRoleF T R Pp .counit h a c *
          shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
            (cutSigIn T R .counit) 0 a c = cutRoleF T R Pp .counit h a c)
    (hM : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QMidNat T actL actR R (.cap o) h)
    (hF : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h, QCapFactor T actL actR R o h) :
    UnitLawCap T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R o h i p q a c
  obtain rfl : p = 0 := Subsingleton.elim _ _
  obtain rfl : q = 0 := Subsingleton.elim _ _
  obtain ⟨Φ, e, hge, hΦL, hΦR, hQ⟩ := hF R o h
  have hGe := hQ (fun {W₁ _} g => ∀ a c, Rg.map g a c *
      shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x)) W₁ 0 a c = Rg.map g a c)
    (fun hk a c => hco R hk a c)
  exact ⟨RegularFibre.balance_in Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x))
      (fun x => actL (someL (physLetterT T R) x)) u (cutCoupon T R (.cap o) h) (hM R o h) _ _ _ []
      (cutSigIn_cap T R o) (oddGenR_carrier (hcX o)) (oddGenL_carrier (hcX (!o))) a c,
    RegularFibre.rot_in Rg (someL (physLetterT T R)) Pp
      (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) i 0 0 a b)
      (fun x => actL (someL (physLetterT T R) x))
      (fun x => actR (someL (physLetterT T R) x)) u
      (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) i 0 0 a b) (cutCoupon T R (.cap o) h)
      ((physRoles T R).letter .even) Φ e hge hΦL hΦR
      (cutSigOut_cap T R o) _ _ _ (cutSigIn_cap T R o) (cutSigIn_cap T R o) (oddGenL_carrier (hcX o))
      (oddGenL_carrier hcA) (oddGenR_carrier (hcX (!o))) (oddGenR_carrier hcA)
      (fun x => Pn (someL (physLetterT T R) x))
      (fun a => by
        have hcA' : carrier (someL (physLetterT T R) ((physRoles T R).letter .even)) := hcA
        rw [oddGenL_carrier hcA' a a, oddGenR_carrier hcA' a a]
        exact hcen a) a c (hGe a c)⟩

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
