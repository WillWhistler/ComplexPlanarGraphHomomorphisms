module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeRows
public import SymPlGH.Evaluation.Odd.Record.RowsCast
public import SymPlGH.Evaluation.Odd.Record.TwistedRow
public import SymPlGH.Evaluation.Odd.Record.LiftedTwistRules
public import SymPlGH.Evaluation.Odd.Record.RowsExpr
public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# The probe rows of the nodes at the lifts

Sections 12 and 14 (the enlarged disks: for a composition the output line of the completed first child forces the
middle block, and a tensor `f ⊗ f'` reads the second child at `c` and the first at `w(c)`), read in the labelled frame
of Section 14: a node at a right lift, twisted or not, has its value at the unit through the passages of its letters
at their lifts.

The probe row of a matrix between two typed words at an output column (`MultLines.mrow`) is its row in the bases of all
slot choices, at the output lines of a selected word; the probe row of a node of the datum at a twist is the probe row
of its value after the twist (`prow_eq_mrow`). A product of matrices has the composite step on the rows
(`mrow_mul`), and a matrix on a concatenation acting on the basis vectors of pairs as the contraction of two matrices
(`TensorImage`) has the tensor step (`mrow_tensor`).

The value of a node at a right lift `ρ` after the input list `α_h A_s` is read on the typed output word at its left lift
and the typed input word at a lift `lin` (`LiftedLetters.typedVal`). Its probe rows are the probe rows at the lifts:

* `typedVal_comp`, `mrow_typedVal_comp`: **the probe row of a composite at the lifts** is the local matrix of the first
  arm at the input list, followed by the probe row of the second arm at the list `1`;
* `typedVal_tensor_image`, `mrow_typedVal_tensor`: **the probe row of a tensor product at the lifts** is the tensor
  step
  on the probe rows of the arms, the second arm at the input list `α_h A_s`, the first at the left lift of the output
  of
  the second with the list `α_(top g · t h) A_(t s)`, `t` the twist of the second arm (Lemma 13.25).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## The probe rows of a matrix -/

namespace MultLines

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe row of a matrix at an output column** (Section 14): at an input basis index of its input word, an
output
line of the selected word `sv` at the pair `(b', c)` of its partial bijection and the indices `(j', k')`, the row of
the
matrix; zero at every other index. -/
def mrow {u v : List (Fin R.letters)} (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (sv : SelWord R) (ev : sv.letters = v) (c : Fin M.blocks) : M.PRow :=
  fun p o q =>
    if hu : p.1 = u then
      if q.1 = c then
        if hb : M.leftOf sv q.1 = some o.1 then
          ML.basisRow V (hu ▸ p.2) ⟨⟨sv, ev⟩, o.1, q.1, M.lineIdx sv o.1 q.1 hb, o.2, q.2⟩
        else 0
      else 0
    else 0

/-- **The local matrix of a matrix**: its row at basis indices of its input and output words, zero elsewhere. -/
def lmatM {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) : M.LMat :=
  fun p r => if hu : p.1 = u then (if hv : r.1 = v then ML.basisRow V (hu ▸ p.2) (hv ▸ r.2) else 0) else 0

/-- The probe row of a node of the datum at a twist is the probe row of its value after the twist. -/
theorem prow_eq_mrow {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c = ML.mrow (R.unitOf laws e ℓ *
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) sv ev c := rfl

/-- The local matrix of a node of the datum at a twist is the local matrix of its value after the twist. -/
theorem lmat_eq_lmatM {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) :
    ML.lmat e ℓ h = ML.lmatM (R.unitOf laws e ℓ *
      (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := rfl

/-- The probe row of `V` at a basis index of the source word reads the basis row of `V` at the line of the selected
word, when the block matches and a left neighbour exists, and is zero otherwise. -/
theorem mrow_mk {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (p : M.BasisIdx u) (o q : M.UnitIdx) :
    ML.mrow V sv ev c ⟨u, p⟩ o q =
      if q.1 = c then
        if hb : M.leftOf sv q.1 = some o.1 then ML.basisRow V p ⟨⟨sv, ev⟩, o.1, q.1, M.lineIdx sv o.1 q.1 hb, o.2, q.2⟩
        else 0
      else 0 := by
  unfold mrow
  simp only [↓reduceDIte]

/-- The probe row of `V` vanishes at basis indices of other words. -/
theorem mrow_other {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (c : Fin M.blocks) (p : Σ w : List (Fin R.letters), M.BasisIdx w) (hp : p.1 ≠ u)
    (o q : M.UnitIdx) : ML.mrow V sv ev c p o q = 0 := by
  unfold mrow
  simp only [hp, ↓reduceDIte]

/-- The lifted matrix of `V` between basis indices of its source and target words is the basis row of `V`. -/
theorem lmatM_mk {u v : List (Fin R.letters)}
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p : M.BasisIdx u)
    (r : M.BasisIdx v) : ML.lmatM V ⟨u, p⟩ ⟨v, r⟩ = ML.basisRow V p r := by
  unfold lmatM
  simp only [↓reduceDIte]

/-- **The probe row of a product** (Sections 12 and 14): the local matrix of the first factor followed by the probe
row of the second, summed over the basis of the middle word. -/
theorem mrow_mul {u v w : List (Fin R.letters)}
    (V₁ : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (V₂ : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K) (sw : SelWord R)
    (ew : sw.letters = w) (c : Fin M.blocks) :
    ML.mrow (V₂ * V₁) sw ew c = M.compP v (ML.lmatM V₁) (ML.mrow V₂ sw ew c) := by
  funext p o q
  obtain ⟨u', p⟩ := p
  unfold MoritaLines.compP
  by_cases hu : u' = u
  · subst hu
    simp only [ML.mrow_mk, ML.lmatM_mk]
    by_cases hq : q.1 = c
    · simp only [hq, ↓reduceIte]
      by_cases hb : M.leftOf sw c = some o.1
      · subst hq
        simp only [hb, ↓reduceDIte]
        rw [ML.basisRow_mul]
      · simp only [hb, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    · simp only [hq, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  · rw [ML.mrow_other _ _ _ _ _ hu]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold lmatM
    simp only [hu, ↓reduceDIte, mul_zero]

/-- **A matrix on a concatenation is the tensor of two matrices** on the basis vectors of pairs: the image of the basis
vector of a pair is the expansion over the pairs of the output, with the contraction over the index at the middle block
of the row of the first matrix with the row of the second. -/
def TensorImage {u v u' v' : List (Fin R.letters)}
    (Vt : Matrix (R.Reg × WordIdx R.letterDim (v ++ v')) (R.Reg × WordIdx R.letterDim (u ++ u')) L.K)
    (V₁ : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (V₂ : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K) : Prop :=
  ∀ x : M.BasisPair u u', Vt *ᵥ M.basisVec hsize (M.basisOfPair x) =
    ∑ y : M.BasisPair v v', (∑ m, ML.basisRow V₁ (M.pairLeft x ⟨0, hsize _⟩) (M.pairLeft y m) *
      ML.basisRow V₂ (M.pairRight x ⟨0, hsize _⟩) (M.pairRight y m)) • M.basisVec hsize (M.basisOfPair y)

/-- **The probe row of a tensor of two matrices into words of line letters** (Section 14): at the output column `c`,
the second factor at `c` and the first at the left block `c₁` of the output word of the second factor. -/
theorem mrow_tensor {u v u' v' : List (Fin R.letters)}
    (Vt : Matrix (R.Reg × WordIdx R.letterDim (v ++ v')) (R.Reg × WordIdx R.letterDim (u ++ u')) L.K)
    (V₁ : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (V₂ : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K)
    (hT : ML.TensorImage Vt V₁ V₂) (sv₁ sv₂ : SelWord R) (ev₁ : sv₁.letters = v) (ev₂ : sv₂.letters = v')
    (hl₁ : ∀ s ∈ sv₁, M.isLine s.1) (hl₂ : ∀ s ∈ sv₂, M.isLine s.1)
    (ev : (sv₁ ++ sv₂).letters = v ++ v') (c c₁ : Fin M.blocks) (hc₁ : M.leftOf sv₂ c = some c₁) :
    ML.mrow Vt (sv₁ ++ sv₂) ev c = M.tensP hsize u u' c₁ (ML.mrow V₁ sv₁ ev₁ c₁) (ML.mrow V₂ sv₂ ev₂ c) := by
  funext p o q
  obtain ⟨w, p⟩ := p
  unfold MoritaLines.tensP
  by_cases hu : w = u ++ u'
  · subst hu
    simp only [ML.mrow_mk, ↓reduceDIte]
    set x := M.pairOfBasis p with hx
    have hpx : p = M.basisOfPair x := (M.basisOfPair_pairOfBasis p).symm
    by_cases hq : q.1 = c
    · simp only [hq, ↓reduceIte]
      have happ : M.leftOf (sv₁ ++ sv₂) c = M.leftOf sv₁ c₁ := by
        rw [MoritaLines.leftOf_append, hc₁]
        rfl
      by_cases hb : M.leftOf sv₁ c₁ = some o.1
      · have hb' : M.leftOf (sv₁ ++ sv₂) c = some o.1 := happ.trans hb
        subst hq
        simp only [hb', hb, hc₁, ↓reduceDIte]
        let y : M.BasisPair v v' := ⟨⟨sv₁, ev₁⟩, ⟨sv₂, ev₂⟩, o.1, c₁, q.1, M.lineIdx sv₁ o.1 c₁ hb,
          M.lineIdx sv₂ c₁ q.1 hc₁, o.2, q.2⟩
        have hy : (⟨⟨sv₁ ++ sv₂, ev⟩, o.1, q.1, M.lineIdx (sv₁ ++ sv₂) o.1 q.1 hb', o.2, q.2⟩ : M.BasisIdx (v ++ v')) =
            M.basisOfPair y := by
          unfold MoritaLines.basisOfPair
          rw [M.lineIdx_append sv₁ sv₂ hl₁ hl₂ o.1 c₁ q.1 hb' hb hc₁]
          rfl
        rw [hy]
        conv_lhs => rw [hpx]
        unfold basisRow
        rw [hT x, ML.basisCoef_pairSum]
        rfl
      · have hb' : ¬ M.leftOf (sv₁ ++ sv₂) c = some o.1 := fun e => hb (happ.symm.trans e)
        simp only [hb', ↓reduceDIte]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        simp only [hb, ↓reduceDIte, zero_mul]
    · simp only [hq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [mul_zero]
  · rw [ML.mrow_other _ _ _ _ _ hu]
    simp only [hu, ↓reduceDIte]

/-- **A matrix read on equal words**: the matrix with its two index sets cast along equalities of the words. -/
def castWords {u u₂ v v₂ : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim v₂) (R.Reg × WordIdx R.letterDim u₂) L.K :=
  V.submatrix (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hv.symm)))
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) hu.symm)))

/-- The probe rows do not see the casts of the words: they are indexed by the words themselves. -/
theorem mrow_castWords {u u₂ v v₂ : List (Fin R.letters)} (hu : u = u₂) (hv : v = v₂)
    (V : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (sv : SelWord R)
    (ev : sv.letters = v) (ev₂ : sv.letters = v₂) (c : Fin M.blocks) :
    ML.mrow (castWords hu hv V) sv ev₂ c = ML.mrow V sv ev c := by
  subst hu hv
  rfl

end MultLines

/-! ## The probe rows at the lifts -/

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H) {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

variable (laws mat A readers hreaders) in
/-- **The value of a node at the lifts in typed coordinates** (Section 14 in the labelled frame, Section 14): the
value at the unit at the right lift `ρ` after the input list `α_h A_s`, read on the typed output word at its left lift
and on the typed input word at the lift `lin` (the left lift of the input times `s`, where the list `A_s` carries the
input). -/
def typedVal (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) (h : R.Perms)
    (s : H) :
    Matrix (R.Reg × WordIdx R.letterDim (T.word v (leftLift T.σ v ρ))) (R.Reg × WordIdx R.letterDim (T.word u lin))
      L.K :=
  (T.unitL laws mat A readers hreaders ρ e ℓ *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))).submatrix
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv v (leftLift T.σ v ρ)))
    (Equiv.prodCongr (Equiv.refl _) (T.wordEquiv u lin))

/-- **The value of a composite at the lifts in typed coordinates** (Section 14): the value of the second arm at the list
`1` after the value of the first arm at the input list, the middle word at its left lift. -/
theorem typedVal_comp (hA : TwistLaws R A act) (lin ρ : H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ) (h : R.Perms)
    (s : H) :
    T.typedVal laws mat A readers hreaders lin ρ (Expr.comp f g) ℓ h s =
      T.typedVal laws mat A readers hreaders (leftLift T.σ v ρ) ρ g ℓ.2.2 1 1 *
        T.typedVal laws mat A readers hreaders lin ρ f ℓ.2.1 h s := by
  unfold typedVal
  rw [Matrix.submatrix_mul_equiv, laws.slotAction_one, hA.one, Matrix.mul_one, Matrix.one_kronecker_one,
    Matrix.mul_one, T.unitL_comp hA ρ f g ℓ hc, Matrix.mul_assoc]

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The probe row of a composite at the lifts** (Sections 12 and 14): the local matrix of the first arm at the input
list, followed by the probe row of the second arm at the list `1` and the same output column, the middle word at its
left lift. -/
theorem mrow_typedVal_comp (hA : TwistLaws R A act) (lin ρ : H) {u v w : List (Fin n)} (f : Expr S u v)
    (g : Expr S v w) (ℓ : Expr.Labels R.Perms readers (Expr.comp f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.comp f g) ℓ) (h : R.Perms)
    (s : H) (sw : SelWord R) (ew : sw.letters = T.word w (leftLift T.σ w ρ)) (c : Fin M.blocks) :
    ML.mrow (T.typedVal laws mat A readers hreaders lin ρ (Expr.comp f g) ℓ h s) sw ew c =
      M.compP (T.word v (leftLift T.σ v ρ)) (ML.lmatM (T.typedVal laws mat A readers hreaders lin ρ f ℓ.2.1 h s))
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ v ρ) ρ g ℓ.2.2 1 1) sw ew c) := by
  rw [T.typedVal_comp hA lin ρ f g ℓ hc h s, ML.mrow_mul]

/-! ### The tensor rule -/

/-- **The lifted coordinates of a vector on a typed word**: the vector read in the coordinates of the untyped word. -/
def liftVec (u : List (Fin n)) (l : H) (z : R.Reg × WordIdx R.letterDim (T.word u l) → L.K) :
    R.Reg × WordIdx T.dim u → L.K :=
  fun q => z (q.1, (T.wordEquiv u l).symm q.2)

/-- The value in typed coordinates on a vector, read in lifted coordinates, is the value at the unit after the list on
the lifted vector. -/
theorem liftVec_typedVal_mulVec (lin ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e)
    (h : R.Perms) (s : H) (z : R.Reg × WordIdx R.letterDim (T.word u lin) → L.K) :
    T.liftVec v (leftLift T.σ v ρ) (T.typedVal laws mat A readers hreaders lin ρ e ℓ h s *ᵥ z) =
      (T.unitL laws mat A readers hreaders ρ e ℓ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ T.liftVec u lin z := by
  funext q
  unfold liftVec typedVal
  rw [Matrix.submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.apply_symm_apply, Equiv.prodCongr_symm, Equiv.refl_symm]
  rfl

/-- **A relative tensor product in lifted coordinates** is the relative tensor product of the typed vectors over the
passage of the typed word. -/
theorem relTensorP_liftVec (u u' : List (Fin n)) (l l' : H) (X₁ : R.Reg × WordIdx R.letterDim (T.word u l) → L.K)
    (X₂ : R.Reg × WordIdx R.letterDim (T.word u' l') → L.K) (p : R.Reg) (ab : WordIdx T.dim u × WordIdx T.dim u') :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l) (T.liftVec u l X₁) (T.liftVec u' l' X₂)
        (p, ab) =
      relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) (T.word u l)) X₁ X₂
        (p, ((T.wordEquiv u l).symm ab.1, (T.wordEquiv u' l').symm ab.2)) := by
  rw [T.wordPassageAt_eq_reindex laws u l]
  have h := WordLines.relTensorP_reindex (laws := laws) (wordPassage (R.refPassage laws) (T.word u l))
    (T.wordEquiv u l).symm X₁ (T.liftVec u' l' X₂) p ab.1 ab.2
  refine h.trans ?_
  simp only [relTensorP, liftVec]

include ML in
/-- **The basis vector of a pair in lifted coordinates** (Section 14): the relative tensor product of the lifted basis
vectors of its two parts over the passage of the first word at its lift. -/
theorem basisVec_pair_lift (u u' : List (Fin n)) {l₀ l l' : H} (hl0 : l₀ = l) (hl : l' = wordPerm T.σ u * l)
    (hw : T.word (u ++ u') l₀ = T.word u l ++ T.word u' l') (x : M.BasisPair (T.word u l) (T.word u' l'))
    (p : R.Reg) (j : WordIdx T.dim (u ++ u')) :
    M.basisVec hsize (M.basisOfPair x)
        (p, Equiv.cast (congrArg (WordIdx R.letterDim) hw) ((T.wordEquiv (u ++ u') l₀).symm j)) =
      relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l)
        (T.liftVec u l (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)))
        (T.liftVec u' l' (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩))) (p, appendEquiv T.dim u u' j) := by
  rw [ML.basisVec_pair x, T.appendEquiv_wordEquiv_symm_of_eq u u' hl0 hl hw j, T.relTensorP_liftVec]
  rfl

include ML in
/-- **The relative tensor product of two expansions in lifted coordinates** (Section 14): the expansion over the pairs
of basis data of the concatenation, read in the coordinates of the untyped concatenation. -/
theorem relTensorP_expansions_lift (u u' : List (Fin n)) {l₀ l l' : H} (hl0 : l₀ = l) (hl : l' = wordPerm T.σ u * l)
    (hw : T.word (u ++ u') l₀ = T.word u l ++ T.word u' l') (D₁ : M.BasisIdx (T.word u l) → L.K)
    (D₂ : M.BasisIdx (T.word u' l') → L.K) (p : R.Reg) (j : WordIdx T.dim (u ++ u')) :
    relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u l)
        (T.liftVec u l (∑ q₁ : M.BasisIdx (T.word u l), D₁ q₁ • M.basisVec hsize q₁))
        (T.liftVec u' l' (∑ q₂ : M.BasisIdx (T.word u' l'), D₂ q₂ • M.basisVec hsize q₂))
        (p, appendEquiv T.dim u u' j) =
      (∑ y : M.BasisPair (T.word u l) (T.word u' l'), (∑ m, D₁ (M.pairLeft y m) * D₂ (M.pairRight y m)) •
          M.basisVec hsize (M.basisOfPair y))
        (p, Equiv.cast (congrArg (WordIdx R.letterDim) hw) ((T.wordEquiv (u ++ u') l₀).symm j)) := by
  rw [T.relTensorP_liftVec, ML.relTensorP_expansions]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [T.basisVec_pair_lift ML u u' hl0 hl hw y p j, T.relTensorP_liftVec]

/-- **The lifted tensor rule on relative tensor products** (Sections 12 and 14): after the input list `α_h A_s` on
the input at the lift `(left lift) · s`, the second arm reads the second factor after the same list, and the first arm
reads the first factor at the left lift of the output of the second after the list `α_(top g · t h) A_(t s)`, `t` the
twist of the second arm. -/
theorem unitL_tensor_relTensorP (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (h : R.Perms) (s : H) (x₁ : R.Reg × WordIdx T.dim u → L.K) (x₂ : R.Reg × WordIdx T.dim u' → L.K) :
    (T.unitL laws mat A readers hreaders ρ (Expr.tensor f g) ℓ *
        ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim (u ++ u')) (WordIdx T.dim (u ++ u')) L.K))) *ᵥ
        (fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
          x₁ x₂ (q.1, appendEquiv T.dim u u' q.2)) =
      fun q => relTensorP (R.regAlgebra laws)
        (wordPassageAt T.σ (T.passage laws) v (leftLift T.σ v (leftLift T.σ v' ρ)))
        ((T.unitL laws mat A readers hreaders (leftLift T.σ v' ρ) f ℓ.2.1 *
          ((R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) * A (nodeTwist T.σ u' v' ρ * s)) ⊗ₖ
            (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K))) *ᵥ x₁)
        ((T.unitL laws mat A readers hreaders ρ g ℓ.2.2 *
          ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u') (WordIdx T.dim u') L.K))) *ᵥ x₂)
        (q.1, appendEquiv T.dim v v' q.2) := by
  have hP : (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ)).c *
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K)) =
      ((1 : Matrix (WordIdx T.dim u) (WordIdx T.dim u) L.K) ⊗ₖ (R.slotAction h * A s)) *
        (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)).c := by
    have hp := passesAt_wordPassageAt T.σ (T.passage laws) (storedList R A h s) s
      (fun a b' d' hbd => by rw [← hbd]; exact passesAt_twistLetter hT hA a b' d' h) u
      (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ (u ++ u') ρ) (by rw [inv_mul_cancel_left])
    exact (passesAt_iff _ _ _).mp hp
  have hrel := wordPassageAt_twist hT hA u (leftLift T.σ (u ++ u') ρ) (leftLift T.σ u (leftLift T.σ v' ρ))
    (Expr.top g ℓ.2.2)
  rw [arm_twist] at hrel
  have hφ : (R.slotAction h * A s) * R.mul = R.mul * ((R.slotAction h * A s) ⊗ₖ (R.slotAction h * A s)) :=
    R.mulHom_mul (R.slotAction_mul_eq laws h) (hA.mul_hom s)
  have right := T.unitL_rightLin (laws := laws) (mat := mat) (readers := readers) (hreaders := hreaders) hA
    (leftLift T.σ v' ρ) f ℓ.2.1
  rw [← Matrix.mulVec_mulVec, T.unitL_tensor hA hT ρ f g ℓ hc, WordLines.kron_one_mulVec_comp,
    Matrix.submatrix_mulVec_equiv]
  have back : ((fun q : R.Reg × WordIdx T.dim (u ++ u') =>
      (((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)) x₁ x₂)
        (q.1, appendEquiv T.dim u u' q.2)) ∘
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv T.dim u u')).symm) =
      ((R.slotAction h * A s) ⊗ₖ (1 : Matrix (WordIdx T.dim u × WordIdx T.dim u')
        (WordIdx T.dim u × WordIdx T.dim u') L.K)) *ᵥ
        relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s)) x₁ x₂ := by
    funext q
    simp
  rw [back, tensorConjAt_twist _ hP hφ hrel _ _ (T.unitL_twistedBy hA ρ g ℓ.2.2) right]
  have hst : storedList R A (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) * (R.slotAction h * A s) =
      R.slotAction (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) * A (nodeTwist T.σ u' v' ρ * s) :=
    storedList_mul laws hA (Expr.top g ℓ.2.2) h (nodeTwist T.σ u' v' ρ) s
  funext q
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl]
  rw [Matrix.mulVec_mulVec (M := storedList R A (Expr.top g ℓ.2.2) (nodeTwist T.σ u' v' ρ) ⊗ₖ _),
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, hst, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

/-- The typed input word of a tensor product at the lift of its input times `s`, split at its two arms. -/
theorem word_tensorIn (u u' : List (Fin n)) (ρ s : H) :
    T.word (u ++ u') (leftLift T.σ (u ++ u') ρ * s) =
      T.word u (leftLift T.σ (u ++ u') ρ * s) ++ T.word u' (leftLift T.σ u' ρ * s) :=
  T.word_append' u u' _ _ (by rw [← mul_assoc, wordPerm_mul_leftLift_append])

/-- The typed output word of a tensor product split at its two arms, the first arm at the right lift after the
second. -/
theorem word_tensorOut (v v' : List (Fin n)) (ρ : H) :
    T.word (v ++ v') (leftLift T.σ (v ++ v') ρ) =
      T.word v (leftLift T.σ v (leftLift T.σ v' ρ)) ++ T.word v' (leftLift T.σ v' ρ) :=
  (T.word_tensor_out v v' ρ).symm

include ML in
/-- **The value of a tensor product at the lifts acts on the basis vectors of pairs as the tensor of the values of its
arms** (Sections 12 and 14), its words split at the arms: the second arm at the input list `α_h A_s`, the first at
the left lift of the output of the second with the list `α_(top g · t h) A_(t s)`, `t` the twist of the second arm. -/
theorem typedVal_tensor_image (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (h : R.Perms) (s : H) :
    ML.TensorImage
      (MultLines.castWords (T.word_tensorIn u u' ρ s) (T.word_tensorOut v v' ρ)
        (T.typedVal laws mat A readers hreaders (leftLift T.σ (u ++ u') ρ * s) ρ (Expr.tensor f g) ℓ h s))
      (T.typedVal laws mat A readers hreaders (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ v' ρ) f ℓ.2.1
        (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s))
      (T.typedVal laws mat A readers hreaders (leftLift T.σ u' ρ * s) ρ g ℓ.2.2 h s) := by
  intro x
  have hl' : leftLift T.σ u' ρ * s = wordPerm T.σ u * (leftLift T.σ (u ++ u') ρ * s) := by
    rw [← mul_assoc, wordPerm_mul_leftLift_append]
  have hlv0 : leftLift T.σ (v ++ v') ρ = leftLift T.σ v (leftLift T.σ v' ρ) := leftLift_append T.σ v v' ρ
  have hlv : leftLift T.σ v' ρ = wordPerm T.σ v * leftLift T.σ v (leftLift T.σ v' ρ) := by
    rw [← hlv0, wordPerm_mul_leftLift_append]
  -- a vector in typed coordinates is its lifted vector read back
  have hback : ∀ (z : R.Reg × WordIdx R.letterDim (T.word (v ++ v') (leftLift T.σ (v ++ v') ρ)) → L.K) i,
      z i = T.liftVec (v ++ v') (leftLift T.σ (v ++ v') ρ) z
        (i.1, T.wordEquiv (v ++ v') (leftLift T.σ (v ++ v') ρ) i.2) := by
    intro z i
    simp only [liftVec, Equiv.symm_apply_apply]
  funext q'
  unfold MultLines.castWords
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_apply]
  refine (hback _ _).trans ?_
  rw [liftVec_typedVal_mulVec]
  have hin : T.liftVec (u ++ u') (leftLift T.σ (u ++ u') ρ * s)
      (M.basisVec hsize (M.basisOfPair x) ∘ (Equiv.prodCongr (Equiv.refl R.Reg)
        (Equiv.cast (congrArg (WordIdx R.letterDim) (T.word_tensorIn u u' ρ s).symm))).symm) =
      fun q => relTensorP (R.regAlgebra laws) (wordPassageAt T.σ (T.passage laws) u (leftLift T.σ (u ++ u') ρ * s))
        (T.liftVec u (leftLift T.σ (u ++ u') ρ * s) (M.basisVec hsize (M.pairLeft x ⟨0, hsize _⟩)))
        (T.liftVec u' (leftLift T.σ u' ρ * s) (M.basisVec hsize (M.pairRight x ⟨0, hsize _⟩)))
        (q.1, appendEquiv T.dim u u' q.2) := by
    funext q
    exact T.basisVec_pair_lift ML u u' rfl hl' (T.word_tensorIn u u' ρ s) x q.1 q.2
  rw [hin, T.unitL_tensor_relTensorP hA hT ρ f g ℓ hc h s, ← liftVec_typedVal_mulVec, ← liftVec_typedVal_mulVec,
    ML.image_basisVec, ML.image_basisVec]
  dsimp only
  rw [T.relTensorP_expansions_lift ML v v' hlv0 hlv (T.word_tensorOut v v' ρ)]
  simp only [Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.cast_apply]
  obtain ⟨r, i⟩ := q'
  simp only [Prod.map_apply, id_eq, Equiv.cast_apply, cast_cast, cast_eq]

/-- **The probe row of a tensor product at the lifts** (Sections 12 and 14): at the output column `c`,
the tensor step on the probe row of the second arm at `c` after the input list `α_h A_s`, and the probe row of the
first
arm at the left block `c₁` of the output word of the second, read at the left lift of the output of the second after
the list `α_(top g · t h) A_(t s)`, `t` the twist of the second arm. -/
theorem mrow_typedVal_tensor (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) (ρ : H)
    {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (ℓ : Expr.Labels R.Perms readers (Expr.tensor f g))
    (hc : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ (Expr.tensor f g) ℓ)
    (h : R.Perms) (s : H) (sv₁ sv₂ : SelWord R) (ev₁ : sv₁.letters = T.word v (leftLift T.σ v (leftLift T.σ v' ρ)))
    (ev₂ : sv₂.letters = T.word v' (leftLift T.σ v' ρ)) (hl₁ : ∀ x ∈ sv₁, M.isLine x.1)
    (hl₂ : ∀ x ∈ sv₂, M.isLine x.1) (ev : (sv₁ ++ sv₂).letters = T.word (v ++ v') (leftLift T.σ (v ++ v') ρ))
    (c c₁ : Fin M.blocks) (hc₁ : M.leftOf sv₂ c = some c₁) :
    ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (u ++ u') ρ * s) ρ (Expr.tensor f g) ℓ h s)
        (sv₁ ++ sv₂) ev c =
      M.tensP hsize (T.word u (leftLift T.σ (u ++ u') ρ * s)) (T.word u' (leftLift T.σ u' ρ * s)) c₁
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ (u ++ u') ρ * s) (leftLift T.σ v' ρ) f ℓ.2.1
          (Expr.top g ℓ.2.2 * act (nodeTwist T.σ u' v' ρ) h) (nodeTwist T.σ u' v' ρ * s)) sv₁ ev₁ c₁)
        (ML.mrow (T.typedVal laws mat A readers hreaders (leftLift T.σ u' ρ * s) ρ g ℓ.2.2 h s) sv₂ ev₂ c) := by
  rw [← ML.mrow_castWords (T.word_tensorIn u u' ρ s) (T.word_tensorOut v v' ρ) _ (sv₁ ++ sv₂) ev
    (by rw [SelWord.letters_append, ev₁, ev₂]) c]
  exact ML.mrow_tensor _ _ _ (T.typedVal_tensor_image ML hA hT ρ f g ℓ hc h s) sv₁ sv₂ ev₁ ev₂ hl₁ hl₂ _ c c₁ hc₁

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
