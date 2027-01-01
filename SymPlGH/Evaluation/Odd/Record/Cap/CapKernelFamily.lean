module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelRecords
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKernelCapsPlanar
public import SymPlGH.Evaluation.Odd.Record.Cap.CapLegNorm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The kernel of the local cap order lies in the family

Lemma 15.23 (the kernel `Tr(M_z M_w)` drawn as two trees in disjoint discs, the root of
each ending in its own `h`, one of them reflected), Lemma 15.19 (a norm or a kernel uses
these drawings, each tree keeping its own root section and `h`).

The kernel before the `j`-th cap is `Tr(L_h) ζ(z)`, `z` the value at the unit of `W^* W` for the root term `W` of the
cap layer at the values `A`, `A'` of the two prefixes (`capK0Loc_eq`). Expanding the adjoints of the two prefixes over
their inner labels (`termX_adjExpr`), `W^* W` is a sum of the kernel terms
`Z = B' · (1_l ⊗ Ccap · sandwich(A L_h B) · Ccap^*) ⊗ 1_r · A'` (`layerKernZ`, `adj_mul_layerKernW`), each a planar
map with free code legs: the values of the prefix and of its adjoint expression at their labels with any slot
permutations inverted, the root `L_h` with no leg, the caps around the layer and their adjoint through the pivotal
relation of the bends (`holds_kernT_cap`). The root value of the left extension of a right-linear closed map is
`E(γ) h`, central (`rootValue_leftExtend_eq_expect`), and the root reading of the left extension of `W^* W` is `ζ(z)`
(`readRoot_leftExtend_adj_mul`, by the scalar assertion at the root). On the labels of the doubled prefix taken twice,
resolved at its three comp labels (`kernT`), the copied codes are read on the two halves of the legs, each half by the
bookkeeping of the norms (`condK_iff`, `sum_condF_eq_of_last`). The states start with `σ = π_1^*` at the root
(Section 15), so the roots of the two halves are read by two identities on the empty word before the kernel diagram,
whose records vanish unless their labels are `1` (`kernTR`, `kernSrcR`, `sum_kernTR_eq`). So the kernel is `Tr(L_h)`
times a doubled record on the two halves, hence a member of the family with zero adjoined (`kernels_capK0Loc`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation Shape LabShape
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### Root values of left extensions -/

include laws in
/-- **The root value of the left extension of a right-linear closed map** `X = L_γ` is `E(γ) h`, `E` the central
expectation. -/
theorem rootValue_leftExtend_eq_expect
    {X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K}
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    R.rootValue (leftExtend (R.regAlgebra laws) X) =
      R.prod (R.centralExpect fun t => ∑ u, R.unit u * X (t, ()) (u, ())) R.root := by
  set γ : R.Reg → L.K := fun t => ∑ u, R.unit u * X (t, ()) (u, ()) with hγ
  have hXe : ∀ s b, X (s, ()) (b, ()) = R.prod γ (R.ev b) s := fun s b => by
    rw [R.closed_eq_leftMul laws hX, R.prod_ev_right]
  have hA : R.rootValue (leftExtend (R.regAlgebra laws) X) =
      ∑ a, ∑ b, (R.comul *ᵥ R.root) (a, b) • R.prod (R.ev a) (R.prod γ (R.ev b)) := by
    funext i
    simp only [rootValue, leftExtend, regAlgebra, of_apply, Fintype.sum_prod_type, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, R.prod_ev_left]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hXe, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hB : ∀ a b, (R.comul *ᵥ R.root) (a, b) = ∑ t, R.copair (a, t) * R.prod (R.ev t) R.root b := by
    intro a b
    simp only [mulVec, dotProduct, R.prod_ev_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← R.copair_right laws a b x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hA, R.centralExpect_eq, R.prod_sum_left]
  simp only [R.prod_sum_left, R.prod_smul_left]
  simp only [hB, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_smul]
  rw [← Finset.smul_sum]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  rw [R.prod_assoc laws, R.prod_assoc laws]
  conv_rhs => rw [R.vec_expand (R.prod (R.ev t) R.root)]
  simp only [R.prod_sum_right, R.prod_smul_right]

/-- **The root value of the left extension of a right-linear closed map is central.** -/
theorem isCentral_rootValue_leftExtend
    {X : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K}
    (hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K) X) :
    R.IsCentral (R.rootValue (leftExtend (R.regAlgebra laws) X)) := by
  rw [rootValue_leftExtend_eq_expect laws hX]
  exact R.isCentral_prod laws (R.centralExpect_central laws _) laws.root_central

/-- **The root reading of the left extension of the square of a root term** is the reading of its value at the
unit, by the scalar assertion at the root. -/
theorem readRoot_leftExtend_adj_mul (hRS : R.RootScalarAt laws) {w : List (Fin R.letters)}
    {W : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim []) L.K} (hW : R.RootTermR laws W) :
    Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (leftExtend (R.regAlgebra laws) (R.adj W * W)) =
      ∑ i, R.reading i * R.gramValue W i := by
  have hX : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
      (R.adj W * W) := (R.rightLin_adj laws (u := []) (v := w) hW.rightLin).mul hW.rightLin
  have hγ : (fun t => ∑ u, R.unit u * (R.adj W * W) (t, ()) (u, ())) = R.gramValue W := by
    funext t
    simp only [gramValue]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hc := isCentral_gramValue laws hW
  rw [R.readRoot_eq, rootValue_leftExtend_eq_expect laws hX, hγ, centralExpect_of_isCentral laws _ hc, hRS W hW hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, R.reading i * ((∑ i, R.reading i * R.gramValue W i) * R.root i) =
      (∑ i, R.reading i * R.gramValue W i) * ∑ i, R.reading i * R.root i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, laws.reading_root, mul_one]

/-! ### The kernel term of a layer -/

/-- The sandwich of a finite sum is the sum of the sandwiches. -/
theorem sandwich_sum {ι : Type} (s : Finset ι) (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : ι → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.sandwich laws l r (∑ i ∈ s, X i) = ∑ i ∈ s, R.sandwich laws l r (X i) := by
  unfold sandwich
  rw [R.extendRight_sum, RecordDatum.submatrix_sum, R.loopMap_sum, RecordDatum.submatrix_sum]

/-- Placing a finite sum between identities is the sum of the placed maps. -/
theorem between_sum {ι : Type} (s : Finset ι) (l r : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : ι → Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.between laws l r (∑ i ∈ s, X i) = ∑ i ∈ s, R.between laws l r (X i) := by
  unfold between
  rw [R.loopMap_sum, RecordDatum.submatrix_sum, R.extendRight_sum, RecordDatum.submatrix_sum]

/-- **The kernel term at a node of the spine**: at a cap layer, at values `A₁, A₂` and adjoint values `B₁, B₂`,
`B₂ · (1_l ⊗ Ccap · sandwich_{l^v r^v}(A₁ L_h B₁) · Ccap^*) ⊗ 1_r · A₂`; zero at any other node. -/
def layerKernZ : ∀ {u v : List (Fin R.letters)} (_m : Expr R.signature u v),
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K →
    Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K →
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K →
    Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K →
      Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K
  | _, _, .tensor (.tensor (.id l) (u' := u₀) _) (.id r), A₁, B₁, A₂, B₂ =>
      B₂ * R.between laws l r (R.capsAround l u₀ r *
        R.sandwich laws (R.revDual l) (R.revDual r) (A₁ * R.rootMat * B₁) * R.adj (R.capsAround l u₀ r)) * A₂
  | _, _, _, _, _, _, _ => 0

/-- **The square of the root term of a cap layer.** -/
theorem adj_mul_kernW (hself : R.star R.root = R.root) (l u r : List (Fin R.letters))
    (A A' : Matrix (R.Reg × WordIdx R.letterDim ((l ++ u) ++ r)) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.adj (R.kernW laws l u r A A') * R.kernW laws l u r A A' =
      R.adj A' * R.between laws l r (R.capsAround l u r *
        R.sandwich laws (R.revDual l) (R.revDual r) (A * R.rootMat * R.adj A) * R.adj (R.capsAround l u r)) * A' := by
  rw [kernW, R.adj_mul, adj_between, R.adj_adj laws, Matrix.mul_assoc,
    ← Matrix.mul_assoc (R.between laws l r (R.kernY laws l u r A)), between_mul, kernY_mul_adj laws hself,
    ← Matrix.mul_assoc]

/-- **The square of the root term of a layer is its kernel term at the adjoints.** -/
theorem adj_mul_layerKernW (hself : R.star R.root = R.root) {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K) :
    R.adj (R.layerKernW laws m A A').2 * (R.layerKernW laws m A A').2 =
      R.layerKernZ laws m A (R.adj A) A' (R.adj A') := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => exact adj_mul_kernW laws hself _ _ _ A A'
        all_goals exact Matrix.mul_zero _
      all_goals exact Matrix.mul_zero _
    all_goals exact Matrix.mul_zero _
  all_goals exact Matrix.mul_zero _

/-- **The kernel term is linear in the adjoint values.** -/
theorem layerKernZ_sum {ι κ : Type} [Fintype ι] [Fintype κ] {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    (A₁ A₂ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K)
    (B₁ : ι → Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K)
    (B₂ : κ → Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.layerKernZ laws m A₁ (∑ x, B₁ x) A₂ (∑ y, B₂ y) = ∑ x, ∑ y, R.layerKernZ laws m A₁ (B₁ x) A₂ (B₂ y) := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          simp only [layerKernZ, Matrix.mul_sum, Matrix.sum_mul, sandwich_sum, between_sum]
        all_goals simp [layerKernZ]
      all_goals simp [layerKernZ]
    all_goals simp [layerKernZ]
  all_goals simp [layerKernZ]

/-- The root term of a layer at two record terms is a root term, or zero at a node that is not a cap layer. -/
theorem rootTermR_layerKernW_or {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    {A A' : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K}
    (hA : TermR laws A) (hA' : TermR laws A') :
    R.RootTermR laws (R.layerKernW laws m A A').2 ∨ (R.layerKernW laws m A A').2 = 0 := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r => exact Or.inl (rootTermR_kernW laws _ _ _ hA hA'.root_term_r)
        all_goals exact Or.inr rfl
      all_goals exact Or.inr rfl
    all_goals exact Or.inr rfl
  all_goals exact Or.inr rfl

/-- The kernel term of a layer at four record terms is a root term, or zero at a node that is not a cap layer. -/
theorem rootTermR_layerKernZ_or {u v : List (Fin R.letters)} (m : Expr R.signature u v)
    {A₁ A₂ : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim []) L.K}
    {B₁ B₂ : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim u) L.K}
    (hA₁ : TermR laws A₁) (hB₁ : TermR laws B₁) (hA₂ : TermR laws A₂) (hB₂ : TermR laws B₂) :
    R.RootTermR laws (R.layerKernZ laws m A₁ B₁ A₂ B₂) ∨ R.layerKernZ laws m A₁ B₁ A₂ B₂ = 0 := by
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          refine Or.inl ?_
          simp only [layerKernZ]
          rw [← sandwich_mul, ← sandwich_mul]
          exact RootTermR.mul (RootTermR.mul hB₂.root_term_r (RootTermR.between laws _ _ (RootTermR.mul
            (RootTermR.mul (termR_capsAround laws _ _ _).root_term_r (RootTermR.mul (RootTermR.mul
              (hA₁.sandwich laws _ _).root_term_r (rootTermR_sandwich_rootMat laws _ _))
              (hB₁.sandwich laws _ _).root_term_r)) (RootTermR.adj (termR_capsAround laws _ _ _).root_term_r))))
            hA₂.root_term_r
        all_goals exact Or.inr rfl
      all_goals exact Or.inr rfl
    all_goals exact Or.inr rfl
  all_goals exact Or.inr rfl

variable {laws}

/-- **The root reading of the kernel terms at the adjoint labels**, summed over the inner labels of both adjoints, is
the reading of the value at the unit of the square of the root term of the layer. -/
theorem sum_readRoot_layerKernZ (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root)
    (A : R.TermAdjoints laws) {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v) (ℓ ℓ' : Expr.Labels R.Perms R.readerCount P) :
    ∑ x : adjInner A P hG, ∑ x' : adjInner A P hG,
      Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (leftExtend (R.regAlgebra laws)
        (R.layerKernZ laws m (R.termX laws P ℓ) (R.termX laws (adjExpr A P hG) (adjLabels A P hG ℓ x))
          (R.termX laws P ℓ') (R.termX laws (adjExpr A P hG) (adjLabels A P hG ℓ' x')))) =
      ∑ i, R.reading i * R.gramValue (R.layerKernW laws m (R.termX laws P ℓ) (R.termX laws P ℓ')).2 i := by
  simp only [← map_sum, ← Expr.leftExtend_sum]
  rw [← layerKernZ_sum, termX_adjExpr A P hG ℓ, termX_adjExpr A P hG ℓ', ← adj_mul_layerKernW laws hself]
  rcases rootTermR_layerKernW_or laws m (TermR.term P ℓ) (TermR.term P ℓ') with h | h
  · exact readRoot_leftExtend_adj_mul laws hRS h
  · rw [h, Matrix.mul_zero]
    have hz : leftExtend (R.regAlgebra laws)
        (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K) = 0 := by
      ext p q
      simp [leftExtend]
    rw [hz, map_zero]
    simp [gramValue, RecordDatum.adj]

/-! ### The labelled kernel map -/

section KernMap

variable (A : R.TermAdjoints laws)

/-- **The labelled kernel map** on the labels of the doubled prefix taken twice: the left extension of the kernel term
of a node at the values of the two prefixes and of their adjoint expressions, resolved at the three comp labels. -/
def kernT {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P) (m : Expr R.signature w v)
    (ℓD : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))) :
    Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim []) L.K :=
  Expr.resolve (R.resolution ℓD.1) (Expr.resolve (R.resolution ℓD.2.1.1) (Expr.resolve (R.resolution ℓD.2.2.1)
    (leftExtend (R.regAlgebra laws) (R.layerKernZ laws m (R.termX laws P ℓD.2.1.2.1)
      (R.termX laws (adjExpr A P hG) ℓD.2.1.2.2) (R.termX laws P ℓD.2.2.2.1)
      (R.termX laws (adjExpr A P hG) ℓD.2.2.2.2)))))

/-- **The root reading of the labelled kernel map**: the root reading of the left extension of the kernel term when
the three comp labels are `1`, zero otherwise. -/
theorem readRoot_kernT {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (ℓD : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))) :
    Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓD) =
      if ℓD.1 = 1 ∧ ℓD.2.1.1 = 1 ∧ ℓD.2.2.1 = 1 then
        Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (leftExtend (R.regAlgebra laws)
          (R.layerKernZ laws m (R.termX laws P ℓD.2.1.2.1) (R.termX laws (adjExpr A P hG) ℓD.2.1.2.2)
            (R.termX laws P ℓD.2.2.2.1) (R.termX laws (adjExpr A P hG) ℓD.2.2.2.2)))
      else 0 := by
  unfold kernT
  simp only [R.readRoot_eq, R.rootValue_resolve laws]
  by_cases h0 : ℓD.1 = 1 <;> by_cases h1 : ℓD.2.1.1 = 1 <;> by_cases h2 : ℓD.2.2.1 = 1 <;>
    simp [h0, h1, h2]

/-- **The root values of the labelled kernel map are central.** -/
theorem isCentral_rootValue_kernT {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (ℓD : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))) :
    R.IsCentral (R.rootValue (kernT A P hG m ℓD)) := by
  unfold kernT
  simp only [R.rootValue_resolve laws]
  split_ifs
  · rcases rootTermR_layerKernZ_or laws m (TermR.term P ℓD.2.1.2.1) (TermR.term _ ℓD.2.1.2.2)
      (TermR.term P ℓD.2.2.2.1) (TermR.term _ ℓD.2.2.2.2) with h | h
    · exact isCentral_rootValue_leftExtend laws h.rightLin
    · rw [h, R.leftExtend_zero laws]
      have h0 : R.rootValue
          (0 : Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim []) L.K) = 0 := by
        funext i
        simp [RecordDatum.rootValue]
      rw [h0]
      exact R.isCentral_zero
  all_goals exact R.isCentral_zero

end KernMap

/-! ### The labelled kernel map with the roots read -/

section KernRoot

variable (A : R.TermAdjoints laws)

/-- **The labelled kernel map with the roots read** (`σ = π_1^*` at the root of each tree): two identities on the
empty word before the kernel diagram, whose labels read the roots of the two halves, the kernel map resolved at the
labels of the identities and of their comp nodes. -/
def kernTR {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P) (m : Expr R.signature w v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))) :
    Matrix (R.Reg × WordIdx R.letterDim []) ((R.Reg × R.Reg) × WordIdx R.letterDim []) L.K :=
  Expr.resolve (R.resolution ℓ.1) (Expr.resolve (R.resolution ℓ.2.1) (Expr.resolve (R.resolution ℓ.2.2.1)
    (Expr.resolve (R.resolution ℓ.2.2.2.1) (kernT A P hG m ℓ.2.2.2.2))))

/-- The root reading of the kernel term is that of the inner kernel term when the four outer labels
    are `1`, and zero otherwise. -/
theorem readRoot_kernTR {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))) :
    Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernTR A P hG m ℓ) =
      if ℓ.1 = 1 ∧ ℓ.2.1 = 1 ∧ ℓ.2.2.1 = 1 ∧ ℓ.2.2.2.1 = 1 then
        Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓ.2.2.2.2) else 0 := by
  unfold kernTR
  simp only [R.readRoot_eq, R.rootValue_resolve laws]
  by_cases h0 : ℓ.1 = 1 <;> by_cases h1 : ℓ.2.1 = 1 <;> by_cases h2 : ℓ.2.2.1 = 1 <;>
    by_cases h3 : ℓ.2.2.2.1 = 1 <;> simp [h0, h1, h2, h3]

/-- The root value of the kernel term is central. -/
theorem isCentral_rootValue_kernTR {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))) :
    R.IsCentral (R.rootValue (kernTR A P hG m ℓ)) := by
  unfold kernTR
  simp only [R.rootValue_resolve laws]
  split_ifs
  · exact isCentral_rootValue_kernT A P hG m _
  all_goals exact R.isCentral_zero

end KernRoot

/-! ### The labelled kernel map holds -/

section KernHolds

variable {q : ℕ} (CL : RecordCodeLegs R laws q) (A : R.TermAdjoints laws)

/-- The planar condition respects pointwise equality of the matrices. -/
theorem holds_congr {σ : LabShape R.letters} {s t : Shape R.letters}
    {M M' : LabShape.Idx R.Perms R.readerCount σ → Matrix (Idx R.Reg R.letterDim t) (Idx R.Reg R.letterDim s) L.K}
    (h : (legCalculus R laws CL).Holds M) (e : M = M') : (legCalculus R laws CL).Holds M' := e ▸ h

/-- The rearrangement of the labels of the kernel map: the top label and the two doubled prefixes
`(g, ((g₁, (a₁, b₁)), (g₂, (a₂, b₂))))` to the order of the factors `(((((b₂, (a₁, b₁)), a₂), g₂), g₁), g)`. -/
def kernRearr (σP σQ : LabShape R.letters) :
    Rearr (.prod .perm (.prod (.prod .perm (.prod σP σQ)) (.prod .perm (.prod σP σQ))))
      (.prod (.prod (.prod (.prod (.prod σQ (.prod σP σQ)) σP) .perm) .perm) .perm) :=
  let N : LabShape R.letters := .prod σP σQ
  let v : Rearr (.prod N N) (.prod (.prod σQ N) σP) :=
    (Rearr.congr (Rearr.refl N) (Rearr.comm σP σQ)).trans ((Rearr.assoc N σQ σP).symm.trans
      (Rearr.congr (Rearr.comm N σQ) (Rearr.refl σP)))
  let t : Rearr (.prod N (.prod .perm N)) (.prod (.prod (.prod σQ N) σP) .perm) :=
    (Rearr.congr (Rearr.refl N) (Rearr.comm .perm N)).trans ((Rearr.assoc N N .perm).symm.trans
      (Rearr.congr v (Rearr.refl .perm)))
  let s : Rearr (.prod (.prod .perm N) (.prod .perm N)) (.prod (.prod (.prod (.prod σQ N) σP) .perm) .perm) :=
    (Rearr.congr (Rearr.comm .perm N) (Rearr.refl (.prod .perm N))).trans
      ((Rearr.assoc N .perm (.prod .perm N)).trans
        ((Rearr.congr (Rearr.refl N) (Rearr.comm .perm (.prod .perm N))).trans
          ((Rearr.assoc N (.prod .perm N) .perm).symm.trans (Rearr.congr t (Rearr.refl .perm)))))
  (Rearr.comm .perm (.prod (.prod .perm N) (.prod .perm N))).trans (Rearr.congr s (Rearr.refl .perm))

/-- **The labelled kernel map at a cap layer holds** at the labels with the slot permutations of any set of positions
inverted: the prefix and its adjoint expression at inverted labels, the root and the caps around the layer with no leg,
the three resolutions at the comp labels. -/
theorem holds_kernT_cap (hp : R.PivotalBends') {l u₀ r v₀ : List (Fin R.letters)} (X : Expr R.signature u₀ v₀)
    (P : Expr R.signature [] ((l ++ u₀) ++ r)) (hG : A.Good P) (mm : ℕ → Bool) :
    (legCalculus R laws CL).Holds
      (σ := Expr.labelShape (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))))
      (s := .prod (.prod .ref .ref) (.word [])) (t := .prod .ref (.word []))
      fun x => kernT A P hG (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))
        (Expr.invAt (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))) mm
          (Expr.labelsEquiv R.Perms R.readerCount
            (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))) x)) := by
  have hA1 := lholds_termX_invAt (laws := laws) (CL := CL) P (fun j => mm (1 + (1 + j)))
  have hB1 := lholds_termX_invAt (laws := laws) (CL := CL) (adjExpr A P hG)
    (fun j => mm (1 + (1 + Expr.arity P + j)))
  have hA2 := lholds_termX_invAt (laws := laws) (CL := CL) P
    (fun j => mm (1 + Expr.arity (Expr.comp P (adjExpr A P hG)) + (1 + j)))
  have hB2 := lholds_termX_invAt (laws := laws) (CL := CL) (adjExpr A P hG)
    (fun j => mm (1 + Expr.arity (Expr.comp P (adjExpr A P hG)) + (1 + Expr.arity P + j)))
  have hin := (hA1.mul_const (lholds_rootMat (laws := laws) (CL := CL))).mul hB1
  have hC := ((lholds_capsAround hp l u₀ r).const_mul (LHolds.sandwich (R.revDual l) (R.revDual r) hin)).mul_const
    (lholds_adj_capsAround hp l u₀ r)
  have hZ := (hB2.mul (LHolds.between l r hC)).mul hA2
  have hE := hZ.extendLeft
  have hR := fun b => (legCalculus R laws CL).kron_one (w := []) (holds_resolution_invIf R laws CL b)
  have h3 := (legCalculus R laws CL).mul ((legCalculus R laws CL).mul ((legCalculus R laws CL).mul hE
    (hR (mm (1 + Expr.arity (Expr.comp P (adjExpr A P hG)) + 0)))) (hR (mm (1 + 0)))) (hR (mm 0))
  refine holds_congr CL ((legCalculus R laws CL).relabel (kernRearr (Expr.labelShape P)
    (Expr.labelShape (adjExpr A P hG))) h3) (funext fun x => ?_)
  rfl

/-- The rearrangement of the labels of the kernel map with the roots read: `(g₀, (g_A, (g₁, (g_B, ℓ))))` to the
order of the factors `((((ℓ, g_B), g₁), g_A), g₀)`. -/
def kernRearrR (σK : LabShape R.letters) :
    Rearr (.prod .perm (.prod .perm (.prod .perm (.prod .perm σK))))
      (.prod (.prod (.prod (.prod σK .perm) .perm) .perm) .perm) :=
  let r1 : Rearr (.prod .perm σK) (.prod σK .perm) := Rearr.comm .perm σK
  let r2 : Rearr (.prod .perm (.prod .perm σK)) (.prod (.prod σK .perm) .perm) :=
    (Rearr.comm .perm (.prod .perm σK)).trans (Rearr.congr r1 (Rearr.refl .perm))
  let r3 : Rearr (.prod .perm (.prod .perm (.prod .perm σK))) (.prod (.prod (.prod σK .perm) .perm) .perm) :=
    (Rearr.comm .perm (.prod .perm (.prod .perm σK))).trans (Rearr.congr r2 (Rearr.refl .perm))
  (Rearr.comm .perm (.prod .perm (.prod .perm (.prod .perm σK)))).trans (Rearr.congr r3 (Rearr.refl .perm))

/-- **The labelled kernel map with the roots read holds** at a cap layer, at the labels with the slot permutations of
any set of positions inverted. -/
theorem holds_kernTR_cap (hp : R.PivotalBends') {l u₀ r v₀ : List (Fin R.letters)} (X : Expr R.signature u₀ v₀)
    (P : Expr R.signature [] ((l ++ u₀) ++ r)) (hG : A.Good P) (mm : ℕ → Bool) :
    (legCalculus R laws CL).Holds
      (σ := Expr.labelShape (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
        (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))))))
      (s := .prod (.prod .ref .ref) (.word [])) (t := .prod .ref (.word []))
      fun x => kernTR A P hG (Expr.tensor (Expr.tensor (Expr.id l) X) (Expr.id r))
        (Expr.invAt (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
          (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))))) mm
          (Expr.labelsEquiv R.Perms R.readerCount (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
            (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))))) x)) := by
  have hK := holds_kernT_cap CL A hp X P hG (fun j => mm (1 + 1 + (1 + 1 + j)))
  have hR := fun b => (legCalculus R laws CL).kron_one (w := []) (holds_resolution_invIf R laws CL b)
  have h4 := (legCalculus R laws CL).mul ((legCalculus R laws CL).mul ((legCalculus R laws CL).mul
    ((legCalculus R laws CL).mul hK (hR (mm (1 + 1 + (1 + 0))))) (hR (mm (1 + 1 + 0)))) (hR (mm (1 + 0)))) (hR (mm 0))
  refine holds_congr CL ((legCalculus R laws CL).relabel (kernRearrR _) h4) (funext fun x => ?_)
  rfl

end KernHolds

/-! ### The masked records of the kernel map -/

section KernMem

variable {d q : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, R.readerCount a ≤ d) (CL : RecordCodeLegs R laws q)
  (A : R.TermAdjoints laws)

omit hr in
/-- The masked record of the zero function vanishes. -/
theorem maskedLegRecordF_zero (D : Expr R.signature [] []) (mask : Fin (Expr.arity D) → Bool) :
    R.maskedLegRecordF code CL D (fun _ => 0) mask = 0 := by
  funext z
  simp only [maskedLegRecordF, blockRecord, Pi.zero_apply]
  split_ifs
  · unfold Expr.tupleRecord
    split <;> rfl
  · rfl

include laws in
/-- The root reading of the left extension of zero is zero. -/
theorem readRoot_leftExtend_zero :
    Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (leftExtend (R.regAlgebra laws)
      (0 : Matrix (R.Reg × WordIdx R.letterDim []) (R.Reg × WordIdx R.letterDim []) L.K)) = 0 := by
  rw [R.leftExtend_zero laws, map_zero]

/-- The root readings of the kernel map vanish at a node whose kernel term vanishes. -/
theorem readRoot_kernT_eq_zero {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v) (h : ∀ A₁ B₁ A₂ B₂, R.layerKernZ laws m A₁ B₁ A₂ B₂ = 0)
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))) :
    Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓ) = 0 := by
  rw [readRoot_kernT]
  split_ifs
  · rw [h]
    exact readRoot_leftExtend_zero (laws := laws)
  · rfl

include hr in
/-- **The masked records of the root readings of the kernel map are zero or members of the family.** -/
theorem kernF_mem (hp : R.PivotalBends') {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (mask : Fin (Expr.arity (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))) → Bool)
    (hmask : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt (Expr.comp (Expr.comp P (adjExpr A P hG))
      (Expr.comp P (adjExpr A P hG))) i) = LabShape.perm) :
    R.maskedLegRecordF code CL (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓ)) mask = 0 ∨
      R.maskedLegRecordF code CL (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓ)) mask ∈
        (planarFamily R laws CL).scaled.functions (R.legArity laws CL (Expr.comp (Expr.comp P (adjExpr A P hG))
          (Expr.comp P (adjExpr A P hG)))) := by
  have hzero : ∀ {m' : Expr R.signature w v}, (∀ A₁ B₁ A₂ B₂, R.layerKernZ laws m' A₁ B₁ A₂ B₂ = 0) →
      R.maskedLegRecordF code CL (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m' ℓ)) mask = 0 := by
    intro m' h
    rw [show (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m' ℓ)) =
      fun _ => 0 from funext (readRoot_kernT_eq_zero A P hG m' h)]
    exact maskedLegRecordF_zero code CL _ mask
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          exact R.maskedLegRecordF_mem code hr CL _ _ (holds_kernT_cap CL A hp X P hG)
            (isCentral_rootValue_kernT A P hG _) mask hmask
        all_goals exact Or.inl (hzero fun _ _ _ _ => rfl)
      all_goals exact Or.inl (hzero fun _ _ _ _ => rfl)
    all_goals exact Or.inl (hzero fun _ _ _ _ => rfl)
  all_goals exact Or.inl (hzero fun _ _ _ _ => rfl)

include hr in
/-- **The masked records of the root readings of the kernel map with the roots read are zero or members of the
family.** -/
theorem kernFR_mem (hp : R.PivotalBends') {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (mask : Fin (Expr.arity (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))) → Bool)
    (hmask : ∀ i, mask i = true → Expr.kindShape (Expr.kindAt (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))))) i) = LabShape.perm) :
    R.maskedLegRecordF code CL (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
        (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernTR A P hG m ℓ)) mask = 0 ∨
      R.maskedLegRecordF code CL (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
        (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernTR A P hG m ℓ)) mask ∈
        (planarFamily R laws CL).scaled.functions (R.legArity laws CL (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
          (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))) := by
  have hzero : ∀ {m' : Expr R.signature w v}, (∀ ℓ, Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      (kernTR A P hG m' ℓ) = 0) →
      R.maskedLegRecordF code CL (Expr.comp (Expr.id []) (Expr.comp (Expr.id [])
        (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG)))))
        (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernTR A P hG m' ℓ)) mask = 0 := by
    intro m' h
    rw [show (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernTR A P hG m' ℓ)) =
      fun _ => 0 from funext h]
    exact maskedLegRecordF_zero code CL _ mask
  have hz : ∀ (m' : Expr R.signature w v), (∀ ℓK, Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
      (kernT A P hG m' ℓK) = 0) → ∀ ℓ, Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (kernTR A P hG m' ℓ) = 0 := by
    intro m' h ℓ
    rw [readRoot_kernTR, h]
    simp
  cases m
  case tensor f g =>
    cases f
    case tensor f₁ X =>
      cases f₁
      case id l =>
        cases g
        case id r =>
          exact R.maskedLegRecordF_mem code hr CL _ _ (holds_kernTR_cap CL A hp X P hG)
            (isCentral_rootValue_kernTR A P hG _) mask hmask
        all_goals exact Or.inl (hzero (hz _ (readRoot_kernT_eq_zero A P hG _ fun _ _ _ _ => rfl)))
      all_goals exact Or.inl (hzero (hz _ (readRoot_kernT_eq_zero A P hG _ fun _ _ _ _ => rfl)))
    all_goals exact Or.inl (hzero (hz _ (readRoot_kernT_eq_zero A P hG _ fun _ _ _ _ => rfl)))
  all_goals exact Or.inl (hzero (hz _ (readRoot_kernT_eq_zero A P hG _ fun _ _ _ _ => rfl)))

end KernMem

/-! ### Sums over the labels of a doubled prefix read on one half -/

section HalfSum

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
variable {A : R.TermAdjoints laws} {S : AdjSources A code hr}
variable {e : Expr R.signature [] []} {j : ℕ} (hj : j + 1 < R.capCount e) {hG : A.Good (R.spinePrefix e (j + 1)).2}
variable {q : ℕ} {CL : RecordCodeLegs R laws q}

open Classical in
include hj in
/-- **At the labels read before the cap, with the last label `1`**, a sum over the labels of the doubled prefix whose
copied codes are read on a tuple of legs is the sum at the adjoint labels. -/
theorem sum_condF_eq_of_last {M : Type} [AddCommMonoid M] {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (hℓ : R.capLabels code hr CL e j t = some ℓ)
    (hl : R.lastLab e ℓ (j + 1) = 1) (f : Expr.Labels R.Perms R.readerCount (normD e j hG) → M) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then f ℓD else 0) =
      ∑ x, f ((1 : R.Perms), R.spinePrefixLabels e ℓ (j + 1),
        adjLabels A _ hG (R.spinePrefixLabels e ℓ (j + 1)) x) := by
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG) =>
      ∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p)) =
      Finset.univ.image fun x => ((1 : R.Perms), R.spinePrefixLabels e ℓ (j + 1),
        adjLabels A _ hG (R.spinePrefixLabels e ℓ (j + 1)) x) := by
    ext ℓD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [cond_iff_normLC hj hℓ, normLC_iff_image hj hl]
    exact ⟨fun ⟨x, h⟩ => ⟨x, h.symm⟩, fun ⟨x, h⟩ => ⟨x, h.symm⟩⟩
  rw [hf, Finset.sum_image]
  intro x _ y _ hxy
  exact adjLabels_injective S _ hG _ (congrArg (fun z => z.2.2) hxy)

open Classical in
include hj in
/-- With the last label not `1`, a sum over the labels of the doubled prefix read on a tuple of legs vanishes for a
function vanishing off the top label `1`. -/
theorem sum_condF_eq_zero_of_not_last {M : Type} [AddCommMonoid M] {t : Fin (R.legArity laws CL e) → Fin q}
    {ℓ : Expr.Labels R.Perms R.readerCount e} (hℓ : R.capLabels code hr CL e j t = some ℓ)
    (hl : R.lastLab e ℓ (j + 1) ≠ 1) (f : Expr.Labels R.Perms R.readerCount (normD e j hG) → M)
    (hf : ∀ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG), ℓD.1 ≠ 1 → f ℓD = 0) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then f ℓD else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓD _ => ?_
  split_ifs with hc
  · rw [cond_iff_normLC hj hℓ] at hc
    obtain ⟨g0, a, bb⟩ := ℓD
    have ht := ((normLC_iff ℓ g0 a bb).1 hc).1
    rw [R.encode_getD_spineOffset code hr e ℓ (j + 1) hj] at ht
    have hg := code.injective ht
    exact hf _ fun h1 => hl (hg.symm.trans h1)
  · rfl

open Classical in
include hj in
/-- Without labels read before the cap, no labelling of the doubled prefix is read on the legs. -/
theorem sum_condF_eq_zero_of_none {M : Type} [AddCommMonoid M] (hn : Nonempty (Expr.Labels R.Perms R.readerCount e))
    {t : Fin (R.legArity laws CL e) → Fin q} (hℓ : R.capLabels code hr CL e j t = none)
    (f : Expr.Labels R.Perms R.readerCount (normD e j hG) → M) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (normD e j hG),
      if (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD i)) = some (blocksOf (CL.termWidth e) t p))
      then f ℓD else 0) = 0 := by
  refine Finset.sum_eq_zero fun ℓD _ => ?_
  split_ifs with hc
  · exfalso
    obtain ⟨g0, a, bb⟩ := ℓD
    have harP := R.arity_spinePrefix e (j + 1) hj
    set ℓ' := R.prefixWith e (Classical.choice hn) (j + 1) a with hℓ'
    have henc := R.encode_prefixWith code hr e (Classical.choice hn) (j + 1) a hj
    have hlenP : (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).length = R.spineOffset e (j + 1) + 1 := by
      rw [Expr.length_encode, harP]
    have H1 : ∀ i : Fin (Expr.arity e), i.val < R.capPre e j →
        CL.termBlocks code e i (Expr.codeTuple code hr e ℓ' i) = some (blocksOf (CL.termWidth e) t i) := by
      intro i hi
      have hi' : i.val < Expr.arity (R.spinePrefix e (j + 1)).2 := by rw [harP]; exact hi
      have hc' := hc ⟨1 + i.val, by change _ < 1 + _ + _; omega⟩ i false (normSrc_of_eq hj (normSrcN_prefix hi'))
      have e1 := R.getD_encode_eq_codeTuple code hr (normD e j hG) (g0, a, bb)
        ⟨1 + i.val, by change _ < 1 + _ + _; omega⟩
      have e2 := R.getD_encode_eq_codeTuple code hr e ℓ' i
      simp only at e1
      have e3 : (Expr.encode code hr (normD e j hG) (g0, a, bb)).getD (1 + i.val) (code 1) =
          (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD i.val (code 1) :=
        getD_cons_append_left (by rw [Expr.length_encode]; exact hi')
      have e4 : (Expr.encode code hr e ℓ').getD i.val (code 1) =
          (Expr.encode code hr (R.spinePrefix e (j + 1)).2 a).getD i.val (code 1) := by
        rw [henc, List.getD_append _ _ _ _ (by rw [hlenP]; exact hi)]
      rw [← e2, e4, ← e3, e1]
      exact hc'
    have H2 : ∀ i : Fin (Expr.arity e), R.capPre e j ≤ i.val →
        Expr.codeTuple code hr e ℓ' i = Expr.codeTuple code hr e (Classical.choice hn) i := by
      intro i hi
      have e2 := R.getD_encode_eq_codeTuple code hr e ℓ' i
      have e5 := R.getD_encode_eq_codeTuple code hr e (Classical.choice hn) i
      rw [← e2, ← e5, henc, List.getD_append_right _ _ _ _ (by rw [hlenP]; exact hi), hlenP, getD_drop]
      congr 1
      simp only [capPre] at hi
      omega
    obtain ⟨ℓ'', h''⟩ := R.capLabels_isSome code hr CL (t := t) (j := j) hn ℓ' H1 H2
    rw [hℓ] at h''
    cases h''
  · rfl

end HalfSum

/-! ### The kernel diagram read on the two halves of the legs -/

section KernSrc

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
variable {A : R.TermAdjoints laws} (S : AdjSources A code hr)
variable (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2)

/-- **The kernel diagram**: the doubled prefix taken twice. -/
abbrev kernD : Expr R.signature [] [] := Expr.comp (normD e j hG) (normD e j hG)

/-- **The positions of the expression read by the kernel diagram**: the first doubled prefix on the first half of
the legs, the second on the second half, the top label free. -/
def kernSrc (i : Fin (Expr.arity (kernD e j hG))) : Option ((Bool × Fin (Expr.arity e)) × Bool) :=
  if h1 : 1 ≤ i.val ∧ i.val - 1 < Expr.arity (normD e j hG) then
    (normSrc S e j hG ⟨i.val - 1, h1.2⟩).map fun pb => ((false, pb.1), pb.2)
  else if h2 : 1 + Expr.arity (normD e j hG) ≤ i.val then
    (normSrc S e j hG ⟨i.val - 1 - Expr.arity (normD e j hG), by
      have hi : i.val < 1 + Expr.arity (normD e j hG) + Expr.arity (normD e j hG) := i.isLt
      omega⟩).map fun pb => ((true, pb.1), pb.2)
  else none

variable {e j hG}

/-- The three kinds of positions of the kernel diagram. -/
theorem kernD_cases (i : Fin (Expr.arity (kernD e j hG))) :
    i.val = 0 ∨ (∃ i', i.val = 1 + i' ∧ i' < Expr.arity (normD e j hG)) ∨
      ∃ i', i.val = 1 + Expr.arity (normD e j hG) + i' ∧ i' < Expr.arity (normD e j hG) := by
  have hi : i.val < 1 + Expr.arity (normD e j hG) + Expr.arity (normD e j hG) := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h0 | h0
  · exact Or.inl h0
  by_cases hp : i.val - 1 < Expr.arity (normD e j hG)
  · exact Or.inr (Or.inl ⟨i.val - 1, by omega, hp⟩)
  · exact Or.inr (Or.inr ⟨i.val - 1 - Expr.arity (normD e j hG), by omega, by omega⟩)

/-- The first coupon of the kernel diagram has no source. -/
theorem kernSrc_of_zero {i : Fin (Expr.arity (kernD e j hG))} (h : i.val = 0) : kernSrc S e j hG i = none := by
  unfold kernSrc
  split_ifs with h1 h2
  · exact absurd h1.1 (by omega)
  · exact absurd h2 (by omega)
  · rfl

/-- The sources of the kernel diagram at coupon `1 + i'` are those of the normal diagram at `i'`,
    tagged as the left copy. -/
theorem kernSrc_of_left {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ} (h : i.val = 1 + i')
    (hi' : i' < Expr.arity (normD e j hG)) :
    kernSrc S e j hG i = (normSrc S e j hG ⟨i', hi'⟩).map fun pb => ((false, pb.1), pb.2) := by
  unfold kernSrc
  split_ifs with h1 h2
  · have e1 : (⟨i.val - 1, h1.2⟩ : Fin (Expr.arity (normD e j hG))) = ⟨i', hi'⟩ := Fin.ext (by simp only; omega)
    rw [e1]
  · exact absurd ⟨by omega, by omega⟩ h1
  · exact absurd ⟨by omega, by omega⟩ h1

/-- The sources of the kernel diagram at coupon `1 + arity + i'` are those of the normal diagram at
    `i'`, tagged as the right copy. -/
theorem kernSrc_of_right {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ}
    (h : i.val = 1 + Expr.arity (normD e j hG) + i') (hi' : i' < Expr.arity (normD e j hG)) :
    kernSrc S e j hG i = (normSrc S e j hG ⟨i', hi'⟩).map fun pb => ((true, pb.1), pb.2) := by
  have hi : i.val < 1 + Expr.arity (normD e j hG) + Expr.arity (normD e j hG) := i.isLt
  unfold kernSrc
  split_ifs with h1 h2
  · exact absurd h1.2 (by omega)
  · have e1 : (⟨i.val - 1 - Expr.arity (normD e j hG), by omega⟩ : Fin (Expr.arity (normD e j hG))) =
        ⟨i', hi'⟩ := Fin.ext (by simp only; omega)
    rw [e1]
  · exact absurd (by omega) h2

omit S in
/-- The kind of the kernel diagram at coupon `1 + i'` is the kind of the normal diagram at `i'`. -/
theorem kindAt_kernD_left {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ} (h : i.val = 1 + i')
    (hi' : i' < Expr.arity (normD e j hG)) : Expr.kindAt (kernD e j hG) i = Expr.kindAt (normD e j hG) ⟨i', hi'⟩ := by
  rw [kindAt_eq_getD, kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (normD e j hG) ++ Expr.kindIdx (normD e j hG))).getD i.val 0 = _
  rw [h]
  exact getD_cons_append_left (by rw [Expr.length_kindIdx]; exact hi')

omit S in
/-- The kind of the kernel diagram at coupon `1 + arity + i'` is the kind of the normal diagram at
    `i'`. -/
theorem kindAt_kernD_right {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ}
    (h : i.val = 1 + Expr.arity (normD e j hG) + i') (hi' : i' < Expr.arity (normD e j hG)) :
    Expr.kindAt (kernD e j hG) i = Expr.kindAt (normD e j hG) ⟨i', hi'⟩ := by
  rw [kindAt_eq_getD, kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (normD e j hG) ++ Expr.kindIdx (normD e j hG))).getD i.val 0 =
    (Expr.kindIdx (normD e j hG)).getD i' 0
  rw [h, ← Expr.length_kindIdx (normD e j hG)]
  exact getD_cons_append_right _

omit S in
/-- The code tuples of the left copy in the kernel diagram. -/
theorem codeTuple_kernD_left {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ} (h : i.val = 1 + i')
    (hi' : i' < Expr.arity (normD e j hG)) (ℓD : Expr.Labels R.Perms R.readerCount (kernD e j hG)) :
    Expr.codeTuple code hr (kernD e j hG) ℓD i = Expr.codeTuple code hr (normD e j hG) ℓD.2.1 ⟨i', hi'⟩ := by
  rw [← R.getD_encode_eq_codeTuple code hr, ← R.getD_encode_eq_codeTuple code hr]
  change (code ℓD.1 :: (Expr.encode code hr (normD e j hG) ℓD.2.1 ++ Expr.encode code hr (normD e j hG) ℓD.2.2)).getD
    i.val (code 1) = _
  rw [h]
  exact getD_cons_append_left (by rw [Expr.length_encode]; exact hi')

omit S in
/-- The code tuples of the right copy in the kernel diagram. -/
theorem codeTuple_kernD_right {i : Fin (Expr.arity (kernD e j hG))} {i' : ℕ}
    (h : i.val = 1 + Expr.arity (normD e j hG) + i') (hi' : i' < Expr.arity (normD e j hG))
    (ℓD : Expr.Labels R.Perms R.readerCount (kernD e j hG)) :
    Expr.codeTuple code hr (kernD e j hG) ℓD i = Expr.codeTuple code hr (normD e j hG) ℓD.2.2 ⟨i', hi'⟩ := by
  rw [← R.getD_encode_eq_codeTuple code hr, ← R.getD_encode_eq_codeTuple code hr]
  change (code ℓD.1 :: (Expr.encode code hr (normD e j hG) ℓD.2.1 ++ Expr.encode code hr (normD e j hG) ℓD.2.2)).getD
    i.val (code 1) = (Expr.encode code hr (normD e j hG) ℓD.2.2).getD i' (code 1)
  rw [h, ← Expr.length_encode code hr (normD e j hG) ℓD.2.1]
  exact getD_cons_append_right _

/-- The copied position of a source of the kernel diagram is the copied position of a source of a doubled prefix. -/
theorem kernSrc_some {i : Fin (Expr.arity (kernD e j hG))} {hb : Bool} {p : Fin (Expr.arity e)} {b : Bool}
    (h : kernSrc S e j hG i = some ((hb, p), b)) :
    (hb = false ∧ ∃ i', i.val = 1 + i' ∧ ∃ hi' : i' < Expr.arity (normD e j hG),
        normSrc S e j hG ⟨i', hi'⟩ = some (p, b)) ∨
      (hb = true ∧ ∃ i', i.val = 1 + Expr.arity (normD e j hG) + i' ∧ ∃ hi' : i' < Expr.arity (normD e j hG),
        normSrc S e j hG ⟨i', hi'⟩ = some (p, b)) := by
  rcases kernD_cases i with h0 | ⟨i', h1, hi'⟩ | ⟨i', h1, hi'⟩
  · rw [kernSrc_of_zero S h0] at h
    cases h
  · rw [kernSrc_of_left S h1 hi'] at h
    cases hN : normSrc S e j hG ⟨i', hi'⟩ with
    | none => rw [hN] at h; cases h
    | some pb =>
      obtain ⟨p', b'⟩ := pb
      rw [hN] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inl ⟨rfl, i', h1, hi', hN⟩
  · rw [kernSrc_of_right S h1 hi'] at h
    cases hN : normSrc S e j hG ⟨i', hi'⟩ with
    | none => rw [hN] at h; cases h
    | some pb =>
      obtain ⟨p', b'⟩ := pb
      rw [hN] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact Or.inr ⟨rfl, i', h1, hi', hN⟩

/-- **The kinds of the copied positions of the kernel diagram agree.** -/
theorem kernSrc_kind (hj : j + 1 < R.capCount e) (i : Fin (Expr.arity (kernD e j hG))) (hb : Bool)
    (p : Fin (Expr.arity e)) (b : Bool) (h : kernSrc S e j hG i = some ((hb, p), b)) :
    Expr.kindAt (kernD e j hG) i = Expr.kindAt e p := by
  rcases kernSrc_some S h with ⟨-, i', h1, hi', hN⟩ | ⟨-, i', h1, hi', hN⟩
  · rw [kindAt_kernD_left h1 hi']
    exact normSrc_kind hj _ p b hN
  · rw [kindAt_kernD_right h1 hi']
    exact normSrc_kind hj _ p b hN

/-- **The inverted copies of the kernel diagram are slot permutations.** -/
theorem kernSrc_perm (i : Fin (Expr.arity (kernD e j hG))) (hb : Bool) (p : Fin (Expr.arity e))
    (h : kernSrc S e j hG i = some ((hb, p), true)) : Expr.kindAt (kernD e j hG) i = 0 := by
  rcases kernSrc_some S h with ⟨-, i', h1, hi', hN⟩ | ⟨-, i', h1, hi', hN⟩
  · rw [kindAt_kernD_left h1 hi']
    exact normSrc_perm _ p hN
  · rw [kindAt_kernD_right h1 hi']
    exact normSrc_perm _ p hN

variable {q : ℕ} {CL : RecordCodeLegs R laws q}

/-- **The copied codes of the kernel diagram are read on the two halves** exactly when those of the first doubled
prefix are read on the first half and those of the second on the second half. -/
theorem condK_iff (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q)
    (ℓD : Expr.Labels R.Perms R.readerCount (kernD e j hG)) :
    (∀ i hb p b, kernSrc S e j hG i = some ((hb, p), b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (kernD e j hG) ℓD i)) =
          some (blocksOf (CL.termWidth e) (halfT CL e hb u) p)) ↔
      (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD.2.1 i)) =
          some (blocksOf (CL.termWidth e) (halfT CL e false u) p)) ∧
      (∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓD.2.2 i)) =
          some (blocksOf (CL.termWidth e) (halfT CL e true u) p)) := by
  constructor
  · intro H
    refine ⟨fun i p b hN => ?_, fun i p b hN => ?_⟩
    · have hlt : 1 + i.val < Expr.arity (kernD e j hG) := by
        show 1 + i.val < 1 + Expr.arity (normD e j hG) + Expr.arity (normD e j hG)
        omega
      have h1 : (⟨1 + i.val, hlt⟩ : Fin (Expr.arity (kernD e j hG))).val = 1 + i.val := rfl
      have hK : kernSrc S e j hG ⟨1 + i.val, hlt⟩ = some ((false, p), b) := by
        rw [kernSrc_of_left S h1 i.isLt]
        change (normSrc S e j hG i).map _ = _
        rw [hN]
        rfl
      have := H _ false p b hK
      rwa [codeTuple_kernD_left h1 i.isLt] at this
    · have hlt : 1 + Expr.arity (normD e j hG) + i.val < Expr.arity (kernD e j hG) := by
        show 1 + Expr.arity (normD e j hG) + i.val < 1 + Expr.arity (normD e j hG) + Expr.arity (normD e j hG)
        omega
      have h1 : (⟨1 + Expr.arity (normD e j hG) + i.val, hlt⟩ :
          Fin (Expr.arity (kernD e j hG))).val = 1 + Expr.arity (normD e j hG) + i.val := rfl
      have hK : kernSrc S e j hG ⟨1 + Expr.arity (normD e j hG) + i.val, hlt⟩ = some ((true, p), b) := by
        rw [kernSrc_of_right S h1 i.isLt]
        change (normSrc S e j hG i).map _ = _
        rw [hN]
        rfl
      have := H _ true p b hK
      rwa [codeTuple_kernD_right h1 i.isLt] at this
  · rintro ⟨H1, H2⟩ i hb p b hK
    rcases kernSrc_some S hK with ⟨rfl, i', h1, hi', hN⟩ | ⟨rfl, i', h1, hi', hN⟩
    · rw [codeTuple_kernD_left h1 hi']
      exact H1 _ p b hN
    · rw [codeTuple_kernD_right h1 hi']
      exact H2 _ p b hN

end KernSrc

/-! ### The kernel diagram with the roots read -/

section KernRootSrc

variable {d : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d}
variable {A : R.TermAdjoints laws} (S : AdjSources A code hr)
variable (e : Expr R.signature [] []) (j : ℕ) (hG : A.Good (R.spinePrefix e (j + 1)).2) (h0 : 0 < Expr.arity e)

/-- **The kernel diagram with the roots read**: two identities on the empty word before the kernel diagram. -/
abbrev kernDR : Expr R.signature [] [] := Expr.comp (Expr.id []) (Expr.comp (Expr.id []) (kernD e j hG))

/-- **The positions of the expression read by the kernel diagram with the roots read**: the first identity at the
root of the first half, the second at the root of the second half, the kernel diagram by `kernSrc`, the two comp
labels free. -/
def kernSrcR (i : Fin (Expr.arity (kernDR e j hG))) : Option ((Bool × Fin (Expr.arity e)) × Bool) :=
  if i.val = 1 then some ((false, ⟨0, h0⟩), false)
  else if i.val = 3 then some ((true, ⟨0, h0⟩), false)
  else if h : 4 ≤ i.val ∧ i.val - 4 < Expr.arity (kernD e j hG) then kernSrc S e j hG ⟨i.val - 4, h.2⟩
  else none

variable {e j hG h0}

/-- A coupon of the rooted kernel diagram is one of the first four or comes from the kernel diagram. -/
theorem kernDR_cases (i : Fin (Expr.arity (kernDR e j hG))) :
    i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ ∃ i', i.val = 4 + i' ∧ i' < Expr.arity (kernD e j hG) := by
  have hi : i.val < 1 + 1 + (1 + 1 + Expr.arity (kernD e j hG)) := i.isLt
  by_cases h4 : 4 ≤ i.val
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i.val - 4, by omega, by omega⟩)))
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- The sources of the rooted kernel diagram at coupon `4 + i'` are those of the kernel diagram at
    `i'`. -/
theorem kernSrcR_of_kern {i : Fin (Expr.arity (kernDR e j hG))} {i' : ℕ} (h : i.val = 4 + i')
    (hi' : i' < Expr.arity (kernD e j hG)) : kernSrcR S e j hG h0 i = kernSrc S e j hG ⟨i', hi'⟩ := by
  unfold kernSrcR
  split_ifs with h1 h3 h4
  · exact absurd h1 (by omega)
  · exact absurd h3 (by omega)
  · have e1 : (⟨i.val - 4, h4.2⟩ : Fin (Expr.arity (kernD e j hG))) = ⟨i', hi'⟩ := Fin.ext (by simp only; omega)
    rw [e1]
  · exact absurd ⟨by omega, by omega⟩ h4

omit S in
/-- The root coupons of the rooted kernel diagram have kind `0`. -/
theorem kindAt_kernDR_root {i : Fin (Expr.arity (kernDR e j hG))} (h : i.val = 1 ∨ i.val = 3) :
    Expr.kindAt (kernDR e j hG) i = 0 := by
  rw [kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++ (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++
    Expr.kindIdx (kernD e j hG))))).getD i.val 0 = 0
  rcases h with h | h <;> rw [h] <;> rfl

omit S in
/-- The kind of the rooted kernel diagram at coupon `4 + i'` is the kind of the kernel diagram at
    `i'`. -/
theorem kindAt_kernDR_kern {i : Fin (Expr.arity (kernDR e j hG))} {i' : ℕ} (h : i.val = 4 + i')
    (hi' : i' < Expr.arity (kernD e j hG)) :
    Expr.kindAt (kernDR e j hG) i = Expr.kindAt (kernD e j hG) ⟨i', hi'⟩ := by
  rw [kindAt_eq_getD, kindAt_eq_getD]
  change (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++ (0 :: (Expr.kindIdx (Expr.id (S := R.signature) []) ++
    Expr.kindIdx (kernD e j hG))))).getD i.val 0 = (Expr.kindIdx (kernD e j hG)).getD i' 0
  have hlen : (Expr.kindIdx (Expr.id (S := R.signature) [])).length = 1 := rfl
  rw [h, show 4 + i' = 1 + (Expr.kindIdx (Expr.id (S := R.signature) [])).length +
    (1 + (Expr.kindIdx (Expr.id (S := R.signature) [])).length + i') by rw [hlen]; omega,
    getD_cons_append_right, getD_cons_append_right]

omit S in
/-- The code tuple of the rooted kernel diagram at coupon `1` is the code of the second label. -/
theorem codeTuple_kernDR_one {i : Fin (Expr.arity (kernDR e j hG))} (h : i.val = 1)
    (ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG)) :
    Expr.codeTuple code hr (kernDR e j hG) ℓ i = code ℓ.2.1 := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓ.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.1 ++
    (code ℓ.2.2.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.2.2.1 ++
      Expr.encode code hr (kernD e j hG) ℓ.2.2.2.2)))).getD i.val (code 1) = _
  rw [h]
  rfl

omit S in
/-- The code tuple of the rooted kernel diagram at coupon `3` is the code of the fourth label. -/
theorem codeTuple_kernDR_three {i : Fin (Expr.arity (kernDR e j hG))} (h : i.val = 3)
    (ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG)) :
    Expr.codeTuple code hr (kernDR e j hG) ℓ i = code ℓ.2.2.2.1 := by
  rw [← R.getD_encode_eq_codeTuple code hr]
  change (code ℓ.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.1 ++
    (code ℓ.2.2.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.2.2.1 ++
      Expr.encode code hr (kernD e j hG) ℓ.2.2.2.2)))).getD i.val (code 1) = _
  rw [h]
  rfl

omit S in
/-- The code tuples of the rooted kernel diagram at the coupons of the kernel diagram. -/
theorem codeTuple_kernDR_kern {i : Fin (Expr.arity (kernDR e j hG))} {i' : ℕ} (h : i.val = 4 + i')
    (hi' : i' < Expr.arity (kernD e j hG)) (ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG)) :
    Expr.codeTuple code hr (kernDR e j hG) ℓ i = Expr.codeTuple code hr (kernD e j hG) ℓ.2.2.2.2 ⟨i', hi'⟩ := by
  rw [← R.getD_encode_eq_codeTuple code hr, ← R.getD_encode_eq_codeTuple code hr]
  change (code ℓ.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.1 ++
    (code ℓ.2.2.1 :: (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.2.2.1 ++
      Expr.encode code hr (kernD e j hG) ℓ.2.2.2.2)))).getD i.val (code 1) =
    (Expr.encode code hr (kernD e j hG) ℓ.2.2.2.2).getD i' (code 1)
  have hlen : ∀ g : R.Perms, (Expr.encode code hr (Expr.id (S := R.signature) []) g).length = 1 := fun g => rfl
  rw [h, show 4 + i' = 1 + (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.1).length +
    (1 + (Expr.encode code hr (Expr.id (S := R.signature) []) ℓ.2.2.2.1).length + i') by rw [hlen, hlen]; omega,
    getD_cons_append_right, getD_cons_append_right]

/-- A source of the rooted kernel diagram. -/
theorem kernSrcR_some {i : Fin (Expr.arity (kernDR e j hG))} {hb : Bool} {p : Fin (Expr.arity e)} {b : Bool}
    (h : kernSrcR S e j hG h0 i = some ((hb, p), b)) :
    (i.val = 1 ∧ hb = false ∧ p = ⟨0, h0⟩ ∧ b = false) ∨ (i.val = 3 ∧ hb = true ∧ p = ⟨0, h0⟩ ∧ b = false) ∨
      ∃ i', i.val = 4 + i' ∧ ∃ hi' : i' < Expr.arity (kernD e j hG),
        kernSrc S e j hG ⟨i', hi'⟩ = some ((hb, p), b) := by
  rcases kernDR_cases i with hi | hi | hi | hi | ⟨i', hi, hi'⟩
  · unfold kernSrcR at h
    simp [hi] at h
  · unfold kernSrcR at h
    simp only [hi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨hi, h.1.1.symm, h.1.2.symm, h.2.symm⟩
  · unfold kernSrcR at h
    simp [hi] at h
  · unfold kernSrcR at h
    simp only [hi, show (3 : ℕ) ≠ 1 by omega, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr (Or.inl ⟨hi, h.1.1.symm, h.1.2.symm, h.2.symm⟩)
  · rw [kernSrcR_of_kern S hi hi'] at h
    exact Or.inr (Or.inr ⟨i', hi, hi', h⟩)

/-- **The kinds of the copied positions of the kernel diagram with the roots read agree.** -/
theorem kernSrcR_kind (hj : j + 1 < R.capCount e) (i : Fin (Expr.arity (kernDR e j hG))) (hb : Bool)
    (p : Fin (Expr.arity e)) (b : Bool) (h : kernSrcR S e j hG h0 i = some ((hb, p), b)) :
    Expr.kindAt (kernDR e j hG) i = Expr.kindAt e p := by
  rcases kernSrcR_some S h with ⟨hi, -, rfl, -⟩ | ⟨hi, -, rfl, -⟩ | ⟨i', hi, hi', hK⟩
  · rw [kindAt_kernDR_root (Or.inl hi), kindAt_zero_eq]
  · rw [kindAt_kernDR_root (Or.inr hi), kindAt_zero_eq]
  · rw [kindAt_kernDR_kern hi hi']
    exact kernSrc_kind S hj _ hb p b hK

/-- **The inverted copies of the kernel diagram with the roots read are slot permutations.** -/
theorem kernSrcR_perm (i : Fin (Expr.arity (kernDR e j hG))) (hb : Bool) (p : Fin (Expr.arity e))
    (h : kernSrcR S e j hG h0 i = some ((hb, p), true)) : Expr.kindAt (kernDR e j hG) i = 0 := by
  rcases kernSrcR_some S h with ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩ | ⟨i', hi, hi', hK⟩
  · cases h'
  · cases h'
  · rw [kindAt_kernDR_kern hi hi']
    exact kernSrc_perm S _ hb p hK

variable {q : ℕ} {CL : RecordCodeLegs R laws q}

/-- **The copied codes of the kernel diagram with the roots read are read on the two halves** exactly when the two
identities read the roots of the two halves and the kernel diagram is read. -/
theorem condKR_iff (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q)
    (ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG)) :
    (∀ i hb p b, kernSrcR S e j hG h0 i = some ((hb, p), b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (kernDR e j hG) ℓ i)) =
          some (blocksOf (CL.termWidth e) (halfT CL e hb u) p)) ↔
      CL.termBlocks code e ⟨0, h0⟩ (code ℓ.2.1) = some (blocksOf (CL.termWidth e) (halfT CL e false u) ⟨0, h0⟩) ∧
      CL.termBlocks code e ⟨0, h0⟩ (code ℓ.2.2.2.1) =
        some (blocksOf (CL.termWidth e) (halfT CL e true u) ⟨0, h0⟩) ∧
      (∀ i hb p b, kernSrc S e j hG i = some ((hb, p), b) → CL.termBlocks code e p
        (R.maskCode code b (Expr.codeTuple code hr (kernD e j hG) ℓ.2.2.2.2 i)) =
          some (blocksOf (CL.termWidth e) (halfT CL e hb u) p)) := by
  constructor
  · intro H
    refine ⟨?_, ?_, fun i hb p b hK => ?_⟩
    · have hlt : 1 < Expr.arity (kernDR e j hG) := by
        show 1 < 1 + 1 + (1 + 1 + Expr.arity (kernD e j hG)); omega
      have h1 : (⟨1, hlt⟩ : Fin (Expr.arity (kernDR e j hG))).val = 1 := rfl
      have := H ⟨1, hlt⟩ false ⟨0, h0⟩ false (by unfold kernSrcR; simp)
      rwa [codeTuple_kernDR_one h1] at this
    · have hlt : 3 < Expr.arity (kernDR e j hG) := by
        show 3 < 1 + 1 + (1 + 1 + Expr.arity (kernD e j hG)); omega
      have h3 : (⟨3, hlt⟩ : Fin (Expr.arity (kernDR e j hG))).val = 3 := rfl
      have := H ⟨3, hlt⟩ true ⟨0, h0⟩ false (by unfold kernSrcR; simp)
      rwa [codeTuple_kernDR_three h3] at this
    · have hlt : 4 + i.val < Expr.arity (kernDR e j hG) := by
        show 4 + i.val < 1 + 1 + (1 + 1 + Expr.arity (kernD e j hG)); omega
      have h4 : (⟨4 + i.val, hlt⟩ : Fin (Expr.arity (kernDR e j hG))).val = 4 + i.val := rfl
      have := H _ hb p b ((kernSrcR_of_kern S h4 i.isLt).trans hK)
      rwa [codeTuple_kernDR_kern h4 i.isLt] at this
  · rintro ⟨H1, H3, HK⟩ i hb p b h
    rcases kernSrcR_some S h with ⟨hi, rfl, rfl, rfl⟩ | ⟨hi, rfl, rfl, rfl⟩ | ⟨i', hi, hi', hK⟩
    · rw [codeTuple_kernDR_one hi]
      exact H1
    · rw [codeTuple_kernDR_three hi]
      exact H3
    · rw [codeTuple_kernDR_kern hi hi']
      exact HK _ hb p b hK

end KernRootSrc

/-! ### The kernel in the family -/

section Kernels

variable {d q : ℕ} {code : R.Perms ↪ Fin d} {hr : ∀ a, R.readerCount a ≤ d} {CL : RecordCodeLegs R laws q}
variable {A : R.TermAdjoints laws}

/-- The copied codes of a doubled prefix are read on a tuple of legs. -/
abbrev HalfCond (S : AdjSources A code hr) (e : Expr R.signature [] []) (j : ℕ)
    (hG : A.Good (R.spinePrefix e (j + 1)).2) (t : Fin (R.legArity laws CL e) → Fin q)
    (ℓN : Expr.Labels R.Perms R.readerCount (normD e j hG)) : Prop :=
  ∀ i p b, normSrc S e j hG i = some (p, b) → CL.termBlocks code e p
    (R.maskCode code b (Expr.codeTuple code hr (normD e j hG) ℓN i)) = some (blocksOf (CL.termWidth e) t p)

/-- The first half of a doubled leg tuple reads the tuple at the first block of indices. -/
theorem halfT_false (e : Expr R.signature [] []) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    halfT CL e false u = fun i => u (Fin.castAdd _ i) := rfl

/-- The second half of a doubled leg tuple reads the tuple at the second block of indices. -/
theorem halfT_true (e : Expr R.signature [] []) (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    halfT CL e true u = fun i => u (Fin.natAdd _ i) := rfl

open Classical in
/-- **The sum of the root readings of the kernel map** over labels whose two doubled prefixes satisfy two conditions:
only the top label `1` contributes, and the sum splits over the two doubled prefixes. -/
theorem sum_kernT_split {w v : List (Fin R.letters)} (P : Expr R.signature [] w) (hG : A.Good P)
    (m : Expr R.signature w v)
    (C : Expr.Labels R.Perms R.readerCount
      (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))) → Prop)
    (dec : ∀ ℓD, Decidable (C ℓD))
    (c1 c2 : Expr.Labels R.Perms R.readerCount (Expr.comp P (adjExpr A P hG)) → Prop)
    (dec1 : ∀ ℓN, Decidable (c1 ℓN)) (dec2 : ∀ ℓN, Decidable (c2 ℓN))
    (hC : ∀ ℓD, C ℓD ↔ c1 ℓD.2.1 ∧ c2 ℓD.2.2) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount
        (Expr.comp (Expr.comp P (adjExpr A P hG)) (Expr.comp P (adjExpr A P hG))),
      @ite _ (C ℓD) (dec ℓD)
        (Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (kernT A P hG m ℓD)) 0) =
      ∑ ℓN1, @ite _ (c1 ℓN1) (dec1 ℓN1) (∑ ℓN2, @ite _ (c2 ℓN2) (dec2 ℓN2) (if ℓN1.1 = 1 ∧ ℓN2.1 = 1 then
        Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading (leftExtend (R.regAlgebra laws)
          (R.layerKernZ laws m (R.termX laws P ℓN1.2.1) (R.termX laws (adjExpr A P hG) ℓN1.2.2)
            (R.termX laws P ℓN2.2.1) (R.termX laws (adjExpr A P hG) ℓN2.2.2))) else 0) 0) 0 := by
  rw [Finset.sum_congr rfl fun ℓD _ => by rw [readRoot_kernT]]
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (1 : R.Perms)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓN1 _ => ?_
    by_cases h1 : c1 ℓN1
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_congr rfl fun ℓN2 _ => ?_
      by_cases h2 : c2 ℓN2
      · simp [hC, h1, h2]
      · simp [hC, h1, h2]
    · simp only [h1, ↓reduceIte]
      exact Finset.sum_eq_zero fun ℓN2 _ => by simp [hC, h1]
  · intro g hg
    exact Finset.sum_eq_zero fun x _ => by simp [hg]

open Classical in
/-- **The doubled record of the kernel map on the two halves** is, at the labels read before the cap on both halves
with both last labels `1`, the reading of the value at the unit of the square of the root term of the cap layer at the
two prefixes; zero otherwise. -/
theorem sum_kernF_eq (hRS : R.RootScalarAt laws) (hself : R.star R.root = R.root) (S : AdjSources A code hr)
    {e : Expr R.signature [] []} {j : ℕ} (hj1 : j + 1 < R.capCount e) (hG : A.Good (R.spinePrefix e (j + 1)).2)
    (hn : Nonempty (Expr.Labels R.Perms R.readerCount e))
    (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    (∑ ℓD : Expr.Labels R.Perms R.readerCount (kernD e j hG),
      if (∀ i hb p b, kernSrc S e j hG i = some ((hb, p), b) → CL.termBlocks code e p
          (R.maskCode code b (Expr.codeTuple code hr (kernD e j hG) ℓD i)) =
            some (blocksOf (CL.termWidth e) (halfT CL e hb u) p))
      then Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (kernT A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓD) else 0) =
      match R.capLabels code hr CL e j (halfT CL e false u), R.capLabels code hr CL e j (halfT CL e true u) with
      | some ℓ, some ℓ' => if R.lastLab e ℓ (j + 1) = 1 ∧ R.lastLab e ℓ' (j + 1) = 1 then
          ∑ i, R.reading i * R.gramValue (R.layerKernW laws (R.spineNode e (j + 1)).2
            (R.termX laws (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ (j + 1)))
            (R.termX laws (R.spinePrefix e (j + 1)).2 (R.spinePrefixLabels e ℓ' (j + 1)))).2 i else 0
      | _, _ => 0 := by
  refine (sum_kernT_split (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 _ _
    (HalfCond S e j hG (halfT CL e false u)) (HalfCond S e j hG (halfT CL e true u))
    (fun _ => inferInstance) (fun _ => inferInstance) (fun ℓD => condK_iff S u ℓD)).trans ?_
  rcases h1 : R.capLabels code hr CL e j (halfT CL e false u) with _ | ℓ
  · exact sum_condF_eq_zero_of_none hj1 hn h1 _
  rcases h2 : R.capLabels code hr CL e j (halfT CL e true u) with _ | ℓ'
  · refine Finset.sum_eq_zero fun ℓN1 _ => ?_
    split_ifs
    · exact sum_condF_eq_zero_of_none hj1 hn h2 _
    · rfl
  by_cases hl : R.lastLab e ℓ (j + 1) = 1
  · by_cases hl' : R.lastLab e ℓ' (j + 1) = 1
    · simp only [hl, hl', and_self, ↓reduceIte]
      rw [sum_condF_eq_of_last hj1 h1 hl, ← sum_readRoot_layerKernZ hRS hself A _ hG]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [sum_condF_eq_of_last hj1 h2 hl']
      refine Finset.sum_congr rfl fun x2 _ => ?_
      simp
    · simp only [hl', and_false, ↓reduceIte]
      rw [sum_condF_eq_of_last hj1 h1 hl]
      refine Finset.sum_eq_zero fun x1 _ => ?_
      exact sum_condF_eq_zero_of_not_last hj1 h2 hl' _ fun ℓN2 hN2 => by simp [hN2]
  · simp only [hl, false_and, ↓reduceIte]
    exact sum_condF_eq_zero_of_not_last hj1 h1 hl _ fun ℓN1 hN1 =>
      Finset.sum_eq_zero fun ℓN2 _ => by simp [hN1]

open Classical in
/-- **The doubled record of the kernel map with the roots read** is that of the kernel map when the root blocks of
both halves are the blocks of the label `1`, zero otherwise. -/
theorem sum_kernTR_eq (S : AdjSources A code hr) {e : Expr R.signature [] []} {j : ℕ}
    (hG : A.Good (R.spinePrefix e (j + 1)).2) (h0 : 0 < Expr.arity e)
    (u : Fin (R.legArity laws CL e + R.legArity laws CL e) → Fin q) :
    (∑ ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG),
      if (∀ i hb p b, kernSrcR S e j hG h0 i = some ((hb, p), b) → CL.termBlocks code e p
          (R.maskCode code b (Expr.codeTuple code hr (kernDR e j hG) ℓ i)) =
            some (blocksOf (CL.termWidth e) (halfT CL e hb u) p))
      then Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (kernTR A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓ) else 0) =
      if CL.termBlocks code e ⟨0, h0⟩ (code 1) = some (blocksOf (CL.termWidth e) (halfT CL e false u) ⟨0, h0⟩) ∧
          CL.termBlocks code e ⟨0, h0⟩ (code 1) = some (blocksOf (CL.termWidth e) (halfT CL e true u) ⟨0, h0⟩) then
        ∑ ℓK : Expr.Labels R.Perms R.readerCount (kernD e j hG),
          if (∀ i hb p b, kernSrc S e j hG i = some ((hb, p), b) → CL.termBlocks code e p
              (R.maskCode code b (Expr.codeTuple code hr (kernD e j hG) ℓK i)) =
                some (blocksOf (CL.termWidth e) (halfT CL e hb u) p))
          then Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
            (kernT A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓK) else 0
      else 0 := by
  simp only [condKR_iff]
  have hF : ∀ ℓ : Expr.Labels R.Perms R.readerCount (kernDR e j hG),
      Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
        (kernTR A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓ) =
      if ℓ.1 = 1 ∧ ℓ.2.1 = 1 ∧ ℓ.2.2.1 = 1 ∧ ℓ.2.2.2.1 = 1 then
        Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
          (kernT A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓ.2.2.2.2) else 0 :=
    fun ℓ => readRoot_kernTR A _ hG _ ℓ
  by_cases hAB : CL.termBlocks code e ⟨0, h0⟩ (code 1) =
      some (blocksOf (CL.termWidth e) (halfT CL e false u) ⟨0, h0⟩) ∧
    CL.termBlocks code e ⟨0, h0⟩ (code 1) = some (blocksOf (CL.termWidth e) (halfT CL e true u) ⟨0, h0⟩)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hAB)]
    symm
    refine Fintype.sum_of_injective
      (fun x => ((1, 1, 1, 1, x) : Expr.Labels R.Perms R.readerCount (kernDR e j hG)))
      (fun a b h => by simpa only [Prod.mk.injEq, true_and] using h) _ _ (fun ℓ hn => ?_) (fun x => ?_)
    · obtain ⟨g0, g1, g2, g3, x⟩ := ℓ
      rw [hF]
      split_ifs with h1 h2
      · dsimp only at h2
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
        exact absurd ⟨x, rfl⟩ hn
      · rfl
      · rfl
    · rw [hF]
      split
      · rename_i hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show _ ∧ _ ∧ _ from ⟨hAB.1, hAB.2, hc⟩)),
          ite_eq_left_of_eq_true _ _ (eq_true (show (1 : R.Perms) = 1 ∧ (1 : R.Perms) = 1 ∧ (1 : R.Perms) = 1 ∧
            (1 : R.Perms) = 1 from ⟨rfl, rfl, rfl, rfl⟩))]
      · rename_i hc
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.2.2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hAB)]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    obtain ⟨g0, g1, g2, g3, x⟩ := ℓ
    rw [hF]
    split_ifs with h1 h2
    · dsimp only at h1 h2
      obtain ⟨-, rfl, -, rfl⟩ := h2
      exact absurd ⟨h1.1, h1.2.1⟩ hAB
    · rfl
    · rfl

variable (code hr CL)

/-- **The kernel of the local cap order lies in the family of the code legs with zero adjoined** (Lemma 15.23, the
kernels of `capRuleL`): it is `Tr(L_h)` times the doubled record, on the two halves of the legs, of the root readings
of the labelled kernel map with the roots of both halves read (`σ = π_1^*` at each root). -/
theorem kernels_capK0Loc (hs : R.Snake) (hb : R.StandardBends) (hpiv : R.PivotalBends') (hRS : R.RootScalarAt laws)
    (hself : R.star R.root = R.root) (S : AdjSources A code hr) {e : Expr R.signature [] []}
    (he : Bend.ReadRecordShape e) (hgood : A.Good e) {j : ℕ} (hj : j < R.capSteps e) :
    ∃ k ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL e + R.legArity laws CL e),
      ∀ u, L.complexEmbedding (k u) = R.capK0Loc code hr CL e j u := by
  classical
  have hzero : (∀ u, R.capK0Loc code hr CL e j u = 0) →
      ∃ k ∈ (planarFamily R laws CL).withZero.scaled.functions (R.legArity laws CL e + R.legArity laws CL e),
        ∀ u, L.complexEmbedding (k u) = R.capK0Loc code hr CL e j u :=
    fun h => ⟨0, ⟨1, one_ne_zero, 0, Or.inr rfl, (one_smul _ _).symm⟩, fun u => by
      rw [h u]; exact map_zero L.complexEmbedding⟩
  have hj1 : j + 1 < R.capCount e := by simp only [capSteps] at hj; omega
  have hG := good_spinePrefix A e (j + 1) hgood
  have h0 : 0 < Expr.arity e := lt_of_lt_of_le (Nat.succ_pos _) (R.le_arity_of_spinePrefix hj1)
  by_cases hn : Nonempty (Expr.Labels R.Perms R.readerCount e)
  · by_cases htr : R.rootMat.trace = 0
    · refine hzero fun u => ?_
      rw [R.capK0Loc_eq code hr CL hs hb hRS hself he hj u]
      rcases R.capLabels code hr CL e j (fun i => u (Fin.castAdd _ i)) with _ | ℓ
      · rfl
      rcases R.capLabels code hr CL e j (fun i => u (Fin.natAdd _ i)) with _ | ℓ'
      · rfl
      simp [capKernZ, htr]
    · obtain ⟨f, hf, hfe⟩ := exists_mem_withZero_of_doubledF code CL
        (doubledRecordF_of_src2 code hr CL e (kernDR e j hG) (kernSrcR S e j hG h0) (kernSrcR_kind S hj1)
          (kernSrcR_perm S)
          (fun ℓ => Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
            (kernTR A (R.spinePrefix e (j + 1)).2 hG (R.spineNode e (j + 1)).2 ℓ))
          (kernFR_mem code hr CL A hpiv _ hG _) _ htr)
      refine ⟨f, hf, fun u => ?_⟩
      rw [hfe u, R.capK0Loc_eq code hr CL hs hb hRS hself he hj u, sum_kernTR_eq S hG h0 u,
        sum_kernF_eq hRS hself S hj1 hG hn u, halfT_false, halfT_true]
      rcases h1 : R.capLabels code hr CL e j (fun i => u (Fin.castAdd _ i)) with _ | ℓ
      · simp
      rcases h2 : R.capLabels code hr CL e j (fun i => u (Fin.natAdd _ i)) with _ | ℓ'
      · simp
      simp only [root_block_iff h1 h0, root_block_iff h2 h0]
      by_cases ht1 : R.topLabel e ℓ = 1 <;> by_cases ht2 : R.topLabel e ℓ' = 1 <;>
        by_cases hl1 : R.lastLab e ℓ (j + 1) = 1 <;> by_cases hl2 : R.lastLab e ℓ' (j + 1) = 1 <;>
        simp [ht1, ht2, hl1, hl2, capKernZ]
  · refine hzero fun u => ?_
    rw [R.capK0Loc_eq code hr CL hs hb hRS hself he hj u]
    have h0' : ∀ t, R.capLabels code hr CL e j t = none := fun t => by unfold capLabels; simp [hn]
    rw [h0', h0']

end Kernels

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
