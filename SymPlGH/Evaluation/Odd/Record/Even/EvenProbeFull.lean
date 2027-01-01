module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeDoubling
public import SymPlGH.Evaluation.Odd.Record.ProbeBankFull

@[expose] public section

attribute [local simp] Function.swap

/-!
# The doubled probe rows from the full frame

Lemma 14.37 (`x x^*` is the reading of a native test at a bounded boundary, and a rank-one positive operator
determines the line of `x`; for a long output the bank is obtained by facing it against its mirror along one interval,
projecting through the same reader layer.
The matching matrix indices of the selected line are summed, and the resulting native test has bounded free
boundary and thus finitely many rays), Lemma 14.37, Lemma 14.24 (its projection is imposed once at the exterior),
Theorem 13.16 and Lemma 13.19 (the multiplication by a pattern indicator is a central projection), Lemma 13.28 (when
every pattern variable is reached, the product needs no interior regular cut).

The tensors of a record datum are the compressions of the readings of a full alphabet on the same generators, by
isometries `κ` at the letters (`ι` at the reference, unitary at the physical letters), every full generator rooted,
all but the unit two-sided, and the full product absorbing the regular projection on its left factor. A probe row `x`
of an expression from the word `u`, at a twist `h`, an output selected word `sv` of line letters and an output column
`c` with left block `b'`, satisfies, for `Y` the twisted node and `S` the readers of `sv`,

  `x(p, j, k) · conj x(p', j', k') · conj N = ⟨Y e_p', L(e_(b',j',j)) Rt(e_(c,k,k')) S Y e_p⟩`

(`MultLines.doubled_formula`). The two matrix units are fed as two further reference inputs of one diagram from
`R ⊗ ((R ⊗ Y_u) ⊗ R)` to `R ⊗ Y_u` (`RecordDatum.doubledDiagram`): the disk with its readers, the left product and
the right action along the long word `v`, the reflected disk. Its compressed reading is the compression of its full
reading at the bounded boundary (`RecordDatum.read_doubledDiagram`): the interior regular cut at `v` is absorbed by
the left product with the regular unit `e_(b',j',j)`. So the doubled rows are fixed linear readings of the full
readings of diagrams between two words fixed by `u`, which lie on finitely many rays when the full alphabet has
finite type (`RecordDatum.probeDoubling_of_compression`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Decision.Spaces SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

namespace RecordDatum

/-! ## Diagrams reading a matrix over the record field -/

variable (R) in
/-- **A diagram reads a matrix over the record field** at identifications of the coordinates of its two words. -/
def ReadsAs {X Y : R.TWord} {α β : Type} (D : Diagram R.alph.Gen X Y) (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β)
    (M : Matrix β α L.K) : Prop :=
  R.alph.read' D = (M.map L.complexEmbedding).submatrix eY eX

/-- Readings of diagrams compose: if `D` reads as `A` and `E` as `B`, then `D ≫ E` reads as `B A`. -/
theorem ReadsAs.comp {α β γ : Type} [Fintype β] {X Y Z : R.TWord} {D : Diagram R.alph.Gen X Y}
    {E : Diagram R.alph.Gen Y Z} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ} {M : Matrix β α L.K}
    {N : Matrix γ β L.K} (hD : R.ReadsAs D eX eY M) (hE : R.ReadsAs E eY eZ N) :
    R.ReadsAs (.comp D E) eX eZ (N * M) := by
  unfold ReadsAs at *
  change R.alph.read' E * R.alph.read' D = _
  rw [hD, hE]
  show ((N.map L.complexEmbedding).submatrix eZ eY * (M.map L.complexEmbedding).submatrix eY eX :
    Matrix (R.IX Z) (R.IX X) ℂ) = _
  rw [submatrix_mul_equiv, ← Matrix.map_mul]

/-- Readings of diagrams are compatible with tensor products. -/
theorem ReadsAs.tensor {α β γ δ : Type} {X Y Z W : R.TWord} {D : Diagram R.alph.Gen X Y}
    {E : Diagram R.alph.Gen Z W} {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {eZ : R.IX Z ≃ γ} {eW : R.IX W ≃ δ}
    {M : Matrix β α L.K} {N : Matrix δ γ L.K} (hD : R.ReadsAs D eX eY M) (hE : R.ReadsAs E eZ eW N) :
    R.ReadsAs (.tensor D E) (eX.prodCongr eZ) (eY.prodCongr eW) (M ⊗ₖ N) := by
  unfold ReadsAs at *
  change R.alph.read' D ⊗ₖ R.alph.read' E = _
  rw [hD, hE]
  show ((M.map L.complexEmbedding).submatrix eY eX ⊗ₖ (N.map L.complexEmbedding).submatrix eW eZ :
    Matrix (R.IX Y × R.IX W) (R.IX X × R.IX Z) ℂ) = _
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Matrix.map_apply, Equiv.prodCongr_apply,
    Prod.map_apply, map_mul]

/-- The adjoint of a diagram reads as the adjoint matrix. -/
theorem ReadsAs.adjoint (laws : R.Laws) {α β : Type} {X Y : R.TWord} {D : Diagram R.alph.Gen X Y}
    {eX : R.IX X ≃ α} {eY : R.IX Y ≃ β} {M : Matrix β α L.K} (hD : R.ReadsAs D eX eY M) :
    R.ReadsAs (.adjoint D) eY eX (R.adj M) := by
  unfold ReadsAs at *
  change (R.alph.read' D)ᴴ = _
  rw [hD]
  show (((M.map L.complexEmbedding).submatrix eY eX)ᴴ : Matrix (R.IX X) (R.IX Y) ℂ) = _
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.map_apply, RecordDatum.adj,
    Matrix.transpose_apply, laws.conj_embedding, starRingEnd_apply]

/-- The identity diagram reads as the identity matrix. -/
theorem ReadsAs.id {α : Type} [DecidableEq α] (X : R.TWord) (eX : R.IX X ≃ α) :
    R.ReadsAs (.id X) eX eX (1 : Matrix α α L.K) := by
  unfold ReadsAs
  show (1 : Matrix (R.IX X) (R.IX X) ℂ) = _
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.submatrix_one_equiv]

/-! ## The right action and the left product with their elements as inputs -/

variable (R)

/-- **The right action along a word, the acting element an input**: at `(o, (q, c))` the entry of the right
action of the matrix unit coordinate `e_c` at `(o, q)`. -/
def rtMat (laws : R.Laws) (v : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim v) ((R.Reg × WordIdx R.letterDim v) × R.Reg) L.K :=
  Matrix.of fun o qc =>
    passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (Pi.single qc.2 1) o qc.1

/-- **The left product, the multiplier an input**: at `((i, y), (a, (b, y')))` the product coefficient
`m(i; a, b)` if `y = y'`. -/
def lftMat (v : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × (R.Reg × WordIdx R.letterDim v)) L.K :=
  Matrix.of fun o aq => R.mul o.1 (aq.1, aq.2.1) * (if aq.2.2 = o.2 then 1 else 0)

/-- **The left product after the right action**, both elements inputs. -/
def lrMat (laws : R.Laws) (v : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × ((R.Reg × WordIdx R.letterDim v) × R.Reg)) L.K :=
  R.lftMat v * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.rtMat laws v)

/-- The vector `e ⊗ (w ⊗ e')`. -/
def tripleVec {W : Type} (e : R.Reg → L.K) (w : R.Reg × W → L.K) (e' : R.Reg → L.K) :
    R.Reg × ((R.Reg × W) × R.Reg) → L.K :=
  fun t => e t.1 * (w t.2.1 * e' t.2.2)

variable {R}

/-- The right multiplication matrix applied to a vector of a word. -/
theorem rtMat_mulVec (laws : R.Laws) (v : List (Fin R.letters)) (w : R.Reg × WordIdx R.letterDim v → L.K)
    (e' : R.Reg → L.K) :
    R.rtMat laws v *ᵥ (fun qc => w qc.1 * e' qc.2) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) e' *ᵥ w := by
  rw [← R.passRightAct_sum (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) e']
  funext o
  have h : ∀ (F : (R.Reg × WordIdx R.letterDim v) × R.Reg → L.K), ∑ qc, F qc = ∑ q, ∑ c, F (q, c) :=
    fun F => Fintype.sum_prod_type F
  simp only [Matrix.mulVec, dotProduct]
  rw [h]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [rtMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- The left multiplication matrix applied to a vector of a word. -/
theorem lftMat_mulVec (laws : R.Laws) (v : List (Fin R.letters)) (e : R.Reg → L.K)
    (z : R.Reg × WordIdx R.letterDim v → L.K) :
    R.lftMat v *ᵥ (fun aq => e aq.1 * z aq.2) =
      (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ z := by
  funext o
  obtain ⟨i, y⟩ := o
  have h : ∀ (F : R.Reg × (R.Reg × WordIdx R.letterDim v) → L.K), ∑ aq, F aq = ∑ a, ∑ q, F (a, q) :=
    fun F => Fintype.sum_prod_type F
  simp only [Matrix.mulVec, dotProduct]
  rw [h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨b, y'⟩ := q
  simp only [lftMat, Matrix.of_apply, Matrix.kroneckerMap_apply, leftMulR, regAlgebra, Matrix.one_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hy : y = y'
  · subst hy
    simp only [↓reduceIte]
    ring
  · simp only [hy, Ne.symm hy, ↓reduceIte]
    ring

/-- `1 ⊗ N` applied to a vector of pairs. -/
theorem one_kron_mulVec_pair {Λ W W' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype W]
    (N : Matrix W' W L.K) (e : Λ → L.K) (y : W → L.K) :
    ((1 : Matrix Λ Λ L.K) ⊗ₖ N) *ᵥ (fun t => e t.1 * y t.2) = fun t => e t.1 * (N *ᵥ y) t.2 := by
  funext t
  obtain ⟨a, w'⟩ := t
  have h : ∀ (F : Λ × W → L.K), ∑ t, F t = ∑ b, ∑ w, F (b, w) := fun F => Fintype.sum_prod_type F
  simp only [Matrix.mulVec, dotProduct]
  rw [h, Finset.sum_eq_single a]
  · simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, one_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro b _ hb
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hb, ↓reduceIte, zero_mul,
      Finset.sum_const_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- `N ⊗ 1` applied to a vector of pairs. -/
theorem kron_one_mulVec_pair {W W' Λ : Type} [Fintype W] [Fintype Λ] [DecidableEq Λ]
    (N : Matrix W' W L.K) (y : W → L.K) (e : Λ → L.K) :
    (N ⊗ₖ (1 : Matrix Λ Λ L.K)) *ᵥ (fun t => y t.1 * e t.2) = fun t => (N *ᵥ y) t.1 * e t.2 := by
  funext ⟨w', a⟩
  rw [kron_one_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- **The left product after the right action on `e ⊗ (w ⊗ e')`** is `L(e) Rt(e') w`. -/
theorem lrMat_mulVec (laws : R.Laws) (v : List (Fin R.letters)) (e : R.Reg → L.K)
    (w : R.Reg × WordIdx R.letterDim v → L.K) (e' : R.Reg → L.K) :
    R.lrMat laws v *ᵥ R.tripleVec e w e' =
      (leftMulR (R.regAlgebra laws) e ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) e' *ᵥ w) := by
  have h1 : ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.rtMat laws v) *ᵥ R.tripleVec e w e' =
      fun t => e t.1 * (R.rtMat laws v *ᵥ (fun qc => w qc.1 * e' qc.2)) t.2 :=
    one_kron_mulVec_pair (R.rtMat laws v) e (fun qc => w qc.1 * e' qc.2)
  rw [lrMat, ← Matrix.mulVec_mulVec, h1, rtMat_mulVec, lftMat_mulVec laws]

/-- **The inner product is conjugate symmetric.** -/
theorem inner_conj_symm (laws : R.Laws) {X : Type} [Fintype X] (v w : X → L.K) :
    R.inner v w = R.conj (R.inner w v) := by
  simp only [RecordDatum.inner, map_sum, map_mul, R.conj_conj laws]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The units of the line pass the readers of a word** (`selAt_leftLinear`, `selAt_rightLin`). -/
theorem units_selAt (laws : R.Laws) (v : List (Fin R.letters)) (p : ℕ → ℕ) (x z : R.Reg → L.K)
    (y : R.Reg × WordIdx R.letterDim v → L.K) :
    (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
        (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z *ᵥ (R.selAt laws v p *ᵥ y)) =
      R.selAt laws v p *ᵥ ((leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
          (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) z *ᵥ y)) := by
  have hR := R.selAt_rightLin laws v p z
  have hL := R.selAt_leftLinear laws v p x
  simp only [Matrix.mulVec_mulVec]
  rw [← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

end RecordDatum

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The doubled row at two indices of the line read through the left product and the right action** (Lemma 14.37 ,
the finiteness paragraph of Lemma 14.37): at a pair `(b', c)` of the partial bijection of a selected word `sv` of line
letters, for any map `Y`, the coefficient of `Y e_p` at `(j, k)` times the conjugate of that of `Y e_p'` at `(j', k')`,
times the conjugate norm of the line, is the inner product of `Y e_p'` with `L(e_(b',j',j)) Rt(e_(c,k,k'))` applied to
the readers of `sv` after `Y e_p`. -/
theorem doubled_formula {u v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p p' : M.BasisIdx u)
    (j j' : Fin (M.size b')) (k k' : Fin (M.size c)) :
    ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j, k⟩ (Y *ᵥ M.basisVec hsize p) *
        R.conj (ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩ (Y *ᵥ M.basisVec hsize p')) *
        R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) =
      R.inner (Y *ᵥ M.basisVec hsize p') ((leftMulR (R.regAlgebra laws) (M.unit b' j' j) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *ᵥ
          (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) v) (M.unit c k k') *ᵥ
            (R.selAt laws v (R.posOf sv) *ᵥ (Y *ᵥ M.basisVec hsize p)))) := by
  rw [R.units_selAt laws, ML.selAt_units sv ev hv b' c hb j' j k k', MultLines.inner_smul_right',
    R.inner_conj_symm laws (Y *ᵥ M.basisVec hsize p')]
  have h := ML.basisCoef_eq_inner ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩ (Y *ᵥ M.basisVec hsize p')
  have hn : ML.basisNorm ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩ =
      ML.norm sv b' c (M.lineIdx sv b' c hb) := rfl
  have hn0 := ML.norm_ne sv b' c (M.lineIdx sv b' c hb)
  rw [hn] at h
  have hi : R.inner (M.basisVec hsize ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩) (Y *ᵥ M.basisVec hsize p') =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩ (Y *ᵥ M.basisVec hsize p') *
        ML.norm sv b' c (M.lineIdx sv b' c hb) := by
    rw [h]
    field_simp
  rw [hi, map_mul]
  ring

/-- **The probe row on its line is the coefficient of the twisted node** (`prow`): at the left block `b'` of the
column `c`. -/
theorem prowAt_on_line {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u) (jx : Fin (M.size b'))
    (kx : Fin (M.size c)) :
    M.prowAt u (ML.prow e ℓ h sv ev c) (q, ⟨b', jx⟩, ⟨c, kx⟩) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, jx, kx⟩
        ((R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) *ᵥ
          M.basisVec hsize q) := by
  unfold MoritaLines.prowAt
  rw [ML.prow_mk]
  simp only [↓reduceIte]
  rw [dite_eq_left hb]
  rfl

/-- **The probe row vanishes off its line** (`prow`): off the left block `b'` and the column `c`. -/
theorem prowAt_off_line {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b') (q : M.BasisIdx u) (o o' : M.UnitIdx)
    (hn : ¬ (o.1 = b' ∧ o'.1 = c)) : M.prowAt u (ML.prow e ℓ h sv ev c) (q, o, o') = 0 := by
  obtain ⟨b₀, j₀⟩ := o
  obtain ⟨c₀, k₀⟩ := o'
  unfold MoritaLines.prowAt
  rw [ML.prow_mk]
  by_cases hc : c₀ = c
  · subst hc
    have hb₀ : ¬ M.leftOf sv c₀ = some b₀ := fun e' => hn ⟨(Option.some.inj (hb.symm.trans e')).symm, rfl⟩
    simp [hb₀]
  · simp [hc]

end MultLines

/-! ## The diagrams of the doubled test -/

namespace RecordDatum

variable (R) in
/-- **The left product on `R ⊗ (R ⊗ Y_v)`**: the reassociation, then the product of the two references. -/
def lftDiag (v : List (Fin R.letters)) :
    Diagram R.alph.Gen (.tensor (.letter none) (.tensor (.letter none) (listWord v)))
      (.tensor (.letter none) (listWord v)) :=
  .comp (.adjoint (.assoc (.letter none) (.letter none) (listWord v)))
    (.tensor (.gen (DatumTensors.Gen.mul (T := R.tensorsR))) (.id (listWord v)))

/-- The reassociation of three words reads the permutation matrix of the reassociation. -/
theorem ReadsAs.assoc {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (X Y Z : R.TWord)
    (eX : R.IX X ≃ α) (eY : R.IX Y ≃ β) (eZ : R.IX Z ≃ γ) :
    R.ReadsAs (.assoc X Y Z) ((eX.prodCongr eY).prodCongr eZ) (eX.prodCongr (eY.prodCongr eZ))
      (permMat (Equiv.prodAssoc α β γ)) := by
  unfold ReadsAs
  show (ofEquiv (Equiv.prodAssoc (R.IX X) (R.IX Y) (R.IX Z)) :
    Matrix (R.IX X × (R.IX Y × R.IX Z)) ((R.IX X × R.IX Y) × R.IX Z) ℂ) = _
  ext ⟨x, y, z⟩ ⟨⟨x', y'⟩, z'⟩
  simp only [ofEquiv_apply, Equiv.prodAssoc_apply, Prod.mk.injEq, Matrix.submatrix_apply, Matrix.map_apply,
    Equiv.prodCongr_apply, Prod.map_apply, permMat, Matrix.of_apply, eX.injective.eq_iff, eY.injective.eq_iff,
    eZ.injective.eq_iff]
  split_ifs <;> simp

/-- A reading is invariant under equality of the matrices. -/
theorem ReadsAs.congr {α β : Type} {X Y : R.TWord} {D : Diagram R.alph.Gen X Y} {eX : R.IX X ≃ α}
    {eY : R.IX Y ≃ β} {M M' : Matrix β α L.K} (hD : R.ReadsAs D eX eY M) (h : M = M') : R.ReadsAs D eX eY M' :=
  h ▸ hD

/-- The multiplication generator reads as the multiplication of the datum. -/
theorem reads_mul : R.ReadsAs (.gen (DatumTensors.Gen.mul (T := R.tensorsR))) (R.eRef.prodCongr R.eRef) R.eRef R.mul :=
  rfl

/-- The left multiplication matrix is `mul ⊗ 1` composed with the adjoint of the associativity
    permutation. -/
theorem lftMat_eq (v : List (Fin R.letters)) :
    (R.mul ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        R.adj (permMat (Equiv.prodAssoc R.Reg R.Reg (WordIdx R.letterDim v))) = R.lftMat v := by
  ext ⟨i, y⟩ ⟨a, b, y'⟩
  simp only [Matrix.mul_apply, RecordDatum.adj, permMat, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, Prod.mk.injEq, apply_ite R.conj,
    map_one, map_zero, lftMat, Matrix.one_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b, Finset.sum_eq_single y']
  · by_cases h : y = y'
    · subst h
      simp
    · simp [h, Ne.symm h]
  · intro y'' _ hy
    simp [Ne.symm hy]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro b'' _ hb
    simp [Ne.symm hb]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro a'' _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The left diagram reads as the left multiplication matrix. -/
theorem reads_lftDiag (laws : R.Laws) (v : List (Fin R.letters)) :
    R.ReadsAs (R.lftDiag v) (R.eRef.prodCongr (R.eF v)) (R.eF v) (R.lftMat v) :=
  ((ReadsAs.adjoint laws (ReadsAs.assoc (R := R) (.letter none) (.letter none) (listWord v) R.eRef R.eRef
    (R.eWord v))).comp (reads_mul.tensor (ReadsAs.id (listWord v) (R.eWord v)))).congr (lftMat_eq v)

variable (R) in
/-- **The left product after the right action**, `R ⊗ ((R ⊗ Y_v) ⊗ R) → R ⊗ Y_v`, the right action read by `rt`. -/
def lrDiag (v : List (Fin R.letters))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))) :
    Diagram R.alph.Gen (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord v)) (.letter none)))
      (.tensor (.letter none) (listWord v)) :=
  .comp (.tensor (.id (.letter none)) rt) (R.lftDiag v)

/-- The left-right diagram reads as the product of the left and right multiplication matrices. -/
theorem reads_lrDiag (laws : R.Laws) (v : List (Fin R.letters))
    {rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))}
    (hrt : R.ReadsAs rt ((R.eF v).prodCongr R.eRef) (R.eF v) (R.rtMat laws v)) :
    R.ReadsAs (R.lrDiag v rt) (R.eRef.prodCongr ((R.eF v).prodCongr R.eRef)) (R.eF v) (R.lrMat laws v) :=
  ((ReadsAs.id (.letter none) R.eRef).tensor hrt).comp (R.reads_lftDiag laws v)

/-- **The right action along a word is a rooted diagram** (Lemma 13.19: the passage of the reference through the word,
the product with the acting element, the inverse passage). -/
theorem realisedAs_rtMat (laws : R.Laws) (v : List (Fin R.letters)) :
    R.RealisedAs (X := .tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (Y := .tensor (.letter none) (listWord v)) ((R.eF v).prodCongr R.eRef) (R.eF v) (R.rtMat laws v) := by
  have h1 := (realisedAs_wordPassage_c (R := R) laws v).tensor (realisedAs_one (R := R) (.letter none) R.eRef)
  have h2 := ((realisedAs_one (R := R) (listWord v) (R.eWord v)).tensor (realisedAs_mul (R := R))).wordIn
    (Struct.assoc (R := R) (listWord v) (.letter none) (.letter none))
  have h2v := h2.ident_via (eX' := ((R.eWord v).prodCongr R.eRef).prodCongr R.eRef)
    (eY' := (R.eWord v).prodCongr R.eRef) (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm
    (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl)
  refine ((h1.comp h2v).comp (realisedAs_wordPassage_cinv (R := R) laws v)).congr ?_
  ext o ⟨q, c⟩
  rw [Matrix.mul_apply]
  simp only [rtMat, Matrix.of_apply, passRightAct]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  obtain ⟨y', i⟩ := x
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun yr _ => ?_
  obtain ⟨y, r⟩ := yr
  rw [Finset.sum_eq_single c]
  · simp only [Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, rightMulR_single, regAlgebra]
  · intro r' _ hr
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hr, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## The full reading of the doubled test -/

variable {df : Option (Fin R.letters) → ℕ} {κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ}

/-- The projection at a word of the datum's letters is the identity when the letters are compressed unitarily. -/
theorem projW_listWord (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1) :
    ∀ v : List (Fin R.letters), projW R.tensorsR.dim df κl (listWord v) = 1
  | [] => by
    show (1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
  | a :: w => by
    change projW R.tensorsR.dim df κl (.tensor (.letter (some a)) (listWord w)) = 1
    rw [projW_tensor, projW_listWord letters w]
    change (κl (some a) * (κl (some a))ᴴ) ⊗ₖ
      (1 : Matrix (Word.Index df (listWord w)) (Word.Index df (listWord w)) ℂ) = 1
    rw [letters a, Matrix.one_kronecker_one]

/-- The word projection absorbs the word compression, for isometric letter compressions. -/
theorem projW_mul_wordCompression (iso : ∀ a, (κl a)ᴴ * κl a = 1) (X : R.TWord) :
    projW R.tensorsR.dim df κl X * wordCompression R.tensorsR.dim df κl X = wordCompression R.tensorsR.dim df κl X := by
  rw [projW, Matrix.mul_assoc, wordCompression_iso iso X, Matrix.mul_one]

/-- The reassociation passes a projection on the first factor. -/
theorem kron_assoc_adj {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] (P : Matrix A A ℂ) :
    ((P ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix C C ℂ)) * (ofEquiv (Equiv.prodAssoc A B C))ᴴ =
      (ofEquiv (Equiv.prodAssoc A B C))ᴴ * (P ⊗ₖ (1 : Matrix (B × C) (B × C) ℂ)) := by
  rw [ofEquiv_adj, mul_ofEquiv, ofEquiv_mul]
  ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, id, Equiv.prodAssoc_symm_apply,
    Equiv.symm_symm, Equiv.prodAssoc_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The interior regular cut is absorbed by the left product** (Theorem 13.16 and Lemma 13.19: the multiplication by
a pattern indicator is a central projection; Lemma 13.28: when every pattern variable is reached, the product needs no
interior regular cut): when the full product absorbs the regular projection on its left factor and the letters are
compressed unitarily, the projection at the output of the left product after the right action passes to its first
reference input. -/
theorem full_lrDiag_absorb (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, R.alph.Gen X Y → Word.Mat df X Y)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (DatumTensors.Gen.mul (T := R.tensorsR)) =
      readf (DatumTensors.Gen.mul (T := R.tensorsR)) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    (v : List (Fin R.letters))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))) :
    projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) *
        (readAlphabet R.alph.Gen df readf).read' (R.lrDiag v rt) =
      (readAlphabet R.alph.Gen df readf).read' (R.lrDiag v rt) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none)))
          (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none))) ℂ)) := by
  set P := projW R.tensorsR.dim df κl (.letter none)
  set Frt := (readAlphabet R.alph.Gen df readf).read' rt
  set m := readf (DatumTensors.Gen.mul (T := R.tensorsR))
  have hF : (readAlphabet R.alph.Gen df readf).read' (R.lrDiag v rt) =
      ((m ⊗ₖ (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ)) *
        (ofEquiv (Equiv.prodAssoc (Word.Index df (.letter none)) (Word.Index df (.letter none))
          (Word.Index df (listWord v))))ᴴ) *
      ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ Frt) := rfl
  have hP : projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) =
      P ⊗ₖ (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ) := by
    rw [projW_tensor, projW_listWord letters v]
  rw [hF, hP]
  have e1 : (P ⊗ₖ (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ)) *
      (m ⊗ₖ (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ)) =
      (m ⊗ₖ (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ)) *
        ((P ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)) ⊗ₖ
          (1 : Matrix (Word.Index df (listWord v)) (Word.Index df (listWord v)) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mulAbsorb]
  have e2 := kron_assoc_adj (B := Word.Index df (.letter none)) (C := Word.Index df (listWord v)) P
  have e3 : (P ⊗ₖ (1 : Matrix (Word.Index df (.letter none) × Word.Index df (listWord v))
        (Word.Index df (.letter none) × Word.Index df (listWord v)) ℂ)) *
      ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ Frt) =
      ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ Frt) *
        (P ⊗ₖ (1 : Matrix (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none)))
          (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none))) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc (m ⊗ₖ _), e2, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (P ⊗ₖ _), e3, ← Matrix.mul_assoc]

variable (R) in
/-- **The doubled test of a probe row as one diagram** (Lemma 14.37, the finiteness paragraph of Lemma 14.37): from
`R ⊗ ((R ⊗ Y_u) ⊗ R)` to `R ⊗ Y_u`, the disk with its readers `DSY` on the middle input, the left product and the right
action along the long word `v` (read by `rt`) with the two outer references, then the reflected disk `DY`. -/
def doubledDiagram {u v : List (Fin R.letters)}
    (DY DSY : Diagram R.alph.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v)))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))) :
    Diagram R.alph.Gen (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
      (.tensor (.letter none) (listWord u)) :=
  .comp (.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none)))) (R.lrDiag v rt)) (.adjoint DY)

/-- The left diagram is rooted. -/
theorem rooted_lftDiag (v : List (Fin R.letters)) : (R.lftDiag v).Rooted R.twoGen :=
  .comp (.two (.adjoint (.assoc _ _ _))) (.tensor (.gen _) (.two (.id _)))

/-- The left-right diagram is rooted. -/
theorem rooted_lrDiag (v : List (Fin R.letters))
    {rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))} (hrt : rt.Rooted R.twoGen) : (R.lrDiag v rt).Rooted R.twoGen :=
  .comp (.tensor (.two (.id _)) hrt) (rooted_lftDiag v)

/-- **The doubled diagram reads the doubled matrix** `Y^* L Rt (1 ⊗ (S Y ⊗ 1))`. -/
theorem reads_doubledDiagram (laws : R.Laws) {u v : List (Fin R.letters)}
    {DY DSY : Diagram R.alph.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v))}
    {rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v))}
    {Y SY : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hDY : R.ReadsAs DY (R.eF u) (R.eF v) Y) (hDSY : R.ReadsAs DSY (R.eF u) (R.eF v) SY)
    (hrt : R.ReadsAs rt ((R.eF v).prodCongr R.eRef) (R.eF v) (R.rtMat laws v)) :
    R.ReadsAs (R.doubledDiagram DY DSY rt) (R.eRef.prodCongr ((R.eF u).prodCongr R.eRef)) (R.eF u)
      (R.adj Y * (R.lrMat laws v * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (SY ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))))) :=
  (((ReadsAs.id _ R.eRef).tensor (hDSY.tensor (ReadsAs.id _ R.eRef))).comp (R.reads_lrDiag laws v hrt)).comp
    (ReadsAs.adjoint laws hDY)

/-- **The compressed reading of the doubled diagram is the compression of its full reading** (Lemma 14.24: the regular
projection imposed once at the exterior; Lemma 17.24): the disk and its readers are rooted, and the regular cut at the
long word between the left product and the reflected disk is absorbed by the left product
(`full_lrDiag_absorb`). -/
theorem read_doubledDiagram (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, R.alph.Gen X Y → Word.Mat df X Y)
    (gen : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y),
      R.alph.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y), R.twoGen g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (DatumTensors.Gen.mul (T := R.tensorsR)) =
      readf (DatumTensors.Gen.mul (T := R.tensorsR)) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    {u v : List (Fin R.letters)}
    (DY DSY : Diagram R.alph.Gen (.tensor (.letter none) (listWord u)) (.tensor (.letter none) (listWord v)))
    (rt : Diagram R.alph.Gen (.tensor (.tensor (.letter none) (listWord v)) (.letter none))
      (.tensor (.letter none) (listWord v)))
    (hDY : DY.Rooted R.twoGen) (hDSY : DSY.Rooted R.twoGen) (hrt : rt.Rooted R.twoGen) :
    R.alph.read' (R.doubledDiagram DY DSY rt) =
      (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)))ᴴ *
        (readAlphabet R.alph.Gen df readf).read' (R.doubledDiagram DY DSY rt) *
        wordCompression R.tensorsR.dim df κl
          (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none))) := by
  have cd := compress_diagram (dc := R.tensorsR.dim) iso (fun g => R.alph.read g) readf (fun g => R.twoGen g) gen
    rooted twoSided
  have hRt : (Diagram.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none)))) (R.lrDiag v rt)).Rooted
      R.twoGen := .comp (.tensor (.two (.id _)) (.tensor hDSY (.two (.id _)))) (rooted_lrDiag v hrt)
  have eY := (cd.2 DY hDY).1
  have eR := (cd.2 _ hRt).1
  have hab := full_lrDiag_absorb letters readf mulAbsorb v rt
  have hPw := projW_mul_wordCompression (R := R) iso (.letter none)
  show ((readAlphabet R.alph.Gen R.tensorsR.dim (fun g => R.alph.read g)).read' DY)ᴴ *
      (readAlphabet R.alph.Gen R.tensorsR.dim (fun g => R.alph.read g)).read'
        (Diagram.comp (.tensor (.id (.letter none)) (.tensor DSY (.id (.letter none)))) (R.lrDiag v rt)) =
    (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)))ᴴ *
      (((readAlphabet R.alph.Gen df readf).read' DY)ᴴ * ((readAlphabet R.alph.Gen df readf).read' (R.lrDiag v rt) *
        ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
          ((readAlphabet R.alph.Gen df readf).read' DSY ⊗ₖ
            (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))))) *
      (wordCompression R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)) ⊗ₖ
          wordCompression R.tensorsR.dim df κl (.letter none)))
  rw [eY, eR]
  set F := readAlphabet R.alph.Gen df readf
  set wref := wordCompression R.tensorsR.dim df κl (.letter none)
  set wu := wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u))
  set wv := wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord v))
  set FLR := F.read' (R.lrDiag v rt)
  set FSY := F.read' DSY
  set FY := F.read' DY
  set Pref := projW R.tensorsR.dim df κl (.letter none)
  have hL : ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
      (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) = wref ⊗ₖ ((FSY * wu) ⊗ₖ wref) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hR : (Pref ⊗ₖ (1 : Matrix (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none)))
      (Word.Index df (.tensor (.tensor (.letter none) (listWord v)) (.letter none))) ℂ)) *
      (wref ⊗ₖ ((FSY * wu) ⊗ₖ wref)) = wref ⊗ₖ ((FSY * wu) ⊗ₖ wref) := by
    rw [← Matrix.mul_kronecker_mul, hPw, Matrix.one_mul]
  have key : projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) *
      (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) =
      FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ))) *
      (wref ⊗ₖ (wu ⊗ₖ wref)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hL, ← hR, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hab]
    simp only [Matrix.mul_assoc, hR]
  calc (wvᴴ * FY * wu)ᴴ * (wvᴴ * (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
        (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
        (wref ⊗ₖ (wu ⊗ₖ wref)))
      = wuᴴ * FYᴴ * (projW R.tensorsR.dim df κl (.tensor (.letter none) (listWord v)) *
        (FLR * ((1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ) ⊗ₖ
          (FSY ⊗ₖ (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))) *
        (wref ⊗ₖ (wu ⊗ₖ wref))) := by
        rw [projW]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rfl
    _ = _ := by
        rw [key]
        simp only [Matrix.mul_assoc]

/-- `(1 ⊗ (A ⊗ 1)) (e ⊗ (w ⊗ e')) = e ⊗ (A w ⊗ e')`. -/
theorem oneKron_tripleVec {W W' : Type} [Fintype W] (A : Matrix (R.Reg × W') (R.Reg × W) L.K)
    (e : R.Reg → L.K) (w : R.Reg × W → L.K) (e' : R.Reg → L.K) :
    ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ (A ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))) *ᵥ R.tripleVec e w e' =
      R.tripleVec e (A *ᵥ w) e' := by
  have h1 := one_kron_mulVec_pair (Λ := R.Reg) (A ⊗ₖ (1 : Matrix R.Reg R.Reg L.K)) e
    (fun qc : (R.Reg × W) × R.Reg => w qc.1 * e' qc.2)
  rw [kron_one_mulVec_pair A w e'] at h1
  exact h1

variable (R) in
/-- **The doubled matrix** `Y^* L Rt (1 ⊗ (S Y ⊗ 1))` of a map `Y` from `F(Y_u)` to `F(Y_v)`, with `S` the readers of
`sv` along `v`: the matrix read by the doubled diagram (`reads_doubledDiagram`). -/
def doubledMat (laws : R.Laws) {u : List (Fin R.letters)} (v : List (Fin R.letters)) (sv : SelWord R)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × ((R.Reg × WordIdx R.letterDim u) × R.Reg)) L.K :=
  R.adj Y * (R.lrMat laws v * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ
    ((R.selAt laws v (R.posOf sv) * Y) ⊗ₖ (1 : Matrix R.Reg R.Reg L.K))))

/-- The twisted node `(unitOf e) (α_h ⊗ I)` of a labelled expression. -/
def twistedNode (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) :
    Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K :=
  R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))

end RecordDatum

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **The doubled row read off the doubled matrix** (Lemma 14.37): the inner product of the basis vector `e_p'` with
the doubled matrix `Y^* L Rt (1 ⊗ (S Y ⊗ 1))` applied to `e_(b',j',j) ⊗ (e_p ⊗ e_(c,k,k'))` is the product of the two
entries of the row, times the conjugate norm of the line. -/
theorem doubled_read {u v : List (Fin R.letters)} (sv : SelWord R) (ev : sv.letters = v)
    (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks) (hb : M.leftOf sv c = some b')
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) (p p' : M.BasisIdx u)
    (j j' : Fin (M.size b')) (k k' : Fin (M.size c)) :
    R.inner (M.basisVec hsize p') (R.doubledMat laws v sv Y *ᵥ
        R.tripleVec (M.unit b' j' j) (M.basisVec hsize p) (M.unit c k k')) =
      ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j, k⟩ (Y *ᵥ M.basisVec hsize p) *
        R.conj (ML.basisCoef ⟨⟨sv, ev⟩, b', c, M.lineIdx sv b' c hb, j', k'⟩ (Y *ᵥ M.basisVec hsize p')) *
        R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)) := by
  rw [RecordDatum.doubledMat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, R.oneKron_tripleVec,
    R.lrMat_mulVec laws, R.inner_mulVec_adj laws, R.adj_adj laws, ← Matrix.mulVec_mulVec,
    ML.doubled_formula sv ev hv c b' hb Y p p' j j' k k']

end MultLines

namespace RecordDatum

/-! ## Fixed linear readings of the full readings -/

/-- **A fixed linear reading** `N ↦ ⟨a, N t⟩` of a complex matrix. -/
def pairRead {α β : Type} [Fintype α] [Fintype β] (a : α → ℂ) (t : β → ℂ) : Matrix α β ℂ →ₗ[ℂ] ℂ where
  toFun N := ∑ z, starRingEnd ℂ (a z) * (N *ᵥ t) z
  map_add' N N' := by
    simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' x N := by
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- The complex image of an inner product read through a matrix is a fixed linear reading of the image of the
matrix. -/
theorem complexEmbedding_inner (laws : R.Laws) {α β : Type} [Fintype α] [Fintype β] (a : α → L.K)
    (G : Matrix α β L.K) (t : β → L.K) :
    L.complexEmbedding (R.inner a (G *ᵥ t)) =
      pairRead (fun z => L.complexEmbedding (a z)) (fun z => L.complexEmbedding (t z)) (G.map L.complexEmbedding) := by
  simp only [RecordDatum.inner, pairRead, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, laws.conj_embedding]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [RingHom.map_mulVec]
  rfl

variable (R) in
/-- **The compression at the bounded boundary of the doubled test**: `κ_(R ⊗ Y_u)^* N κ_(R ⊗ ((R ⊗ Y_u) ⊗ R))`, read
on the coordinates of `F(Y_u)` and of `R ⊗ (F(Y_u) ⊗ R)`. -/
def doubledCompress (df : Option (Fin R.letters) → ℕ) (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ)
    (u : List (Fin R.letters)) :
    Word.Mat df (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
        (.tensor (.letter none) (listWord u)) →ₗ[ℂ]
      Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × ((R.Reg × WordIdx R.letterDim u) × R.Reg)) ℂ where
  toFun N := ((wordCompression R.tensorsR.dim df κl (.tensor (.letter none) (listWord u)))ᴴ * N *
      wordCompression R.tensorsR.dim df κl
        (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))).submatrix
    (R.eF u).symm (R.eRef.prodCongr ((R.eF u).prodCongr R.eRef)).symm
  map_add' N N' := by
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' x N := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

end RecordDatum

namespace MultLines

variable {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}

variable (M hsize) in
/-- **The reading of the doubled test at two probe indices** on the column `c` with the left block `b'`: the fixed
linear reading of the doubled matrix at the basis vector of the second index and the input
`e_(b',j',j) ⊗ (e_p ⊗ e_(c,k,k'))`; zero at indices off the line. -/
def doubledReadC {u : List (Fin R.letters)} (b' c : Fin M.blocks)
    (ij : (M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx)) :
    Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × ((R.Reg × WordIdx R.letterDim u) × R.Reg)) ℂ →ₗ[ℂ] ℂ :=
  if hi : ij.1.2.1.1 = b' ∧ ij.1.2.2.1 = c then
    if hj : ij.2.2.1.1 = b' ∧ ij.2.2.2.1 = c then
      RecordDatum.pairRead (fun z => L.complexEmbedding (M.basisVec hsize ij.2.1 z))
        (fun t => L.complexEmbedding (R.tripleVec (M.unit b' (hj.1 ▸ ij.2.2.1.2) (hi.1 ▸ ij.1.2.1.2))
          (M.basisVec hsize ij.1.1) (M.unit c (hi.2 ▸ ij.1.2.2.2) (hj.2 ▸ ij.2.2.2.2)) t))
    else 0
  else 0

/-- The doubled probe rows at the input word `u`, of the probe rows that do not vanish. -/
def doubledRows (ML : MultLines M hsize) (u : List (Fin R.letters)) :
    Set ((M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → L.K) :=
  {y | ∃ (v : List (Fin R.letters)) (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v), (∀ s ∈ sv, M.isLine s.1) ∧
      ∃ c : Fin M.blocks, M.prowAt u (ML.prow e ℓ h sv ev c) ≠ 0 ∧
        y = fun ij => M.prowAt u (ML.prow e ℓ h sv ev c) ij.1 * R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) ij.2)}

variable (ML : MultLines M hsize)

/-- **The doubled row at two indices of the line is the fixed linear reading of the doubled matrix**, divided by the
conjugate norm of the line. -/
theorem doubled_core {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (p p' : M.BasisIdx u) (j j' : Fin (M.size b')) (k k' : Fin (M.size c)) :
    L.complexEmbedding (M.prowAt u (ML.prow e ℓ h sv ev c) (p, ⟨b', j⟩, ⟨c, k⟩) *
        R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) (p', ⟨b', j'⟩, ⟨c, k'⟩))) =
      (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹ *
        RecordDatum.pairRead (fun z => L.complexEmbedding (M.basisVec hsize p' z))
          (fun t => L.complexEmbedding (R.tripleVec (M.unit b' j' j) (M.basisVec hsize p) (M.unit c k k') t))
          ((R.doubledMat laws v sv (R.twistedNode laws e ℓ h)).map L.complexEmbedding) := by
  rw [← R.complexEmbedding_inner laws, RecordDatum.twistedNode, ML.doubled_read sv ev hv c b' hb _ p p' j j' k k',
    ML.prowAt_on_line e ℓ h sv ev c b' hb p j k, ML.prowAt_on_line e ℓ h sv ev c b' hb p' j' k']
  have hn : L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero _).mpr (ML.norm_ne sv b' c (M.lineIdx sv b' c hb)))
  rw [map_mul (L.complexEmbedding) _ (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb)))]
  field_simp

/-- **The doubled probe row is the masked fixed linear reading of the doubled matrix** at every pair of indices. -/
theorem doubled_eq {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v) (hv : ∀ s ∈ sv, M.isLine s.1) (c b' : Fin M.blocks)
    (hb : M.leftOf sv c = some b') (i j : M.BasisIdx u × M.UnitIdx × M.UnitIdx) :
    L.complexEmbedding (M.prowAt u (ML.prow e ℓ h sv ev c) i * R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) j)) =
      (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹ *
        doubledReadC M hsize b' c (i, j)
          ((R.doubledMat laws v sv (R.twistedNode laws e ℓ h)).map L.complexEmbedding) := by
  obtain ⟨p, ⟨bo, jo⟩, ⟨cq, kq⟩⟩ := i
  obtain ⟨p', ⟨bo', jo'⟩, ⟨cq', kq'⟩⟩ := j
  unfold doubledReadC
  simp only
  by_cases hi : bo = b' ∧ cq = c
  · by_cases hj : bo' = b' ∧ cq' = c
    · obtain ⟨hb₁, hc₁⟩ := hi
      obtain ⟨hb₂, hc₂⟩ := hj
      have e₁ : b' = bo := hb₁.symm
      have e₂ : c = cq := hc₁.symm
      have e₃ : b' = bo' := hb₂.symm
      have e₄ : c = cq' := hc₂.symm
      subst e₁ e₂ e₃ e₄
      rw [dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c), dite_eq_left (⟨rfl, rfl⟩ : b' = b' ∧ c = c)]
      exact ML.doubled_core e ℓ h sv ev hv c b' hb p p' jo jo' kq kq'
    · rw [ML.prowAt_off_line e ℓ h sv ev c b' hb p' ⟨bo', jo'⟩ ⟨cq', kq'⟩ hj, map_zero, mul_zero, map_zero,
        dite_eq_left hi, dite_eq_right hj, LinearMap.zero_apply, mul_zero]
  · rw [ML.prowAt_off_line e ℓ h sv ev c b' hb p ⟨bo, jo⟩ ⟨cq, kq⟩ hi, zero_mul, map_zero, dite_eq_right hi,
      LinearMap.zero_apply, mul_zero]

end MultLines

namespace RecordDatum

/-- **The doubled probe rows lie on finitely many rays, from a full alphabet of finite type** (Lemma 14.37: `x x^*` is
the reading of a native test at a bounded boundary; a long output faces its mirror along one interval, projecting
through the same reader layer, and the resulting native test has bounded free boundary and thus finitely many rays;
Lemma 14.24, Theorem 13.16 and Lemmas 13.19 and 13.28): when the datum's tensors are the compressions of the readings
of a full alphabet of finite type on the same generators, by isometries `κ` unitary at the physical letters, every full
generator rooted, all but the unit two-sided, and the full product absorbing the regular projection
on its left factor. Every doubled probe row is, up to the conjugate norm of its line, a fixed linear
reading (one for each pair
of blocks) of the full reading of a diagram between the two words `R ⊗ ((R ⊗ Y_u) ⊗ R)` and `R ⊗ Y_u`
(`read_doubledDiagram`). -/
theorem probeDoubling_of_compression (laws : R.Laws) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
    (ML : MultLines M hsize) (df : Option (Fin R.letters) → ℕ)
    (κl : ∀ a, Matrix (Fin (df a)) (Fin (R.tensorsR.dim a)) ℂ) (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (letters : ∀ a : Fin R.letters, κl (some a) * (κl (some a))ᴴ = 1)
    (readf : ∀ {X Y : R.TWord}, R.alph.Gen X Y → Word.Mat df X Y)
    (hFT : ∀ X Y : R.TWord, (projectiveRay ℂ '' Set.range
      ((readAlphabet R.alph.Gen df readf).read' : Diagram R.alph.Gen X Y → _)).Finite)
    (gen : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y),
      R.alph.read g = (wordCompression R.tensorsR.dim df κl Y)ᴴ * readf g * wordCompression R.tensorsR.dim df κl X)
    (rooted : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y),
      projW R.tensorsR.dim df κl Y * readf g * projW R.tensorsR.dim df κl X = projW R.tensorsR.dim df κl Y * readf g)
    (twoSided : ∀ {X Y : R.TWord} (g : R.alph.Gen X Y), R.twoGen g →
      projW R.tensorsR.dim df κl Y * readf g = readf g * projW R.tensorsR.dim df κl X)
    (mulAbsorb : projW R.tensorsR.dim df κl (.letter none) * readf (DatumTensors.Gen.mul (T := R.tensorsR)) =
      readf (DatumTensors.Gen.mul (T := R.tensorsR)) * (projW R.tensorsR.dim df κl (.letter none) ⊗ₖ
        (1 : Matrix (Word.Index df (.letter none)) (Word.Index df (.letter none)) ℂ)))
    (N : ℕ) : ProbeDoubling ML N := by
  classical
  intro u _
  let dec := Fintype.equivFin (Fin M.blocks × Fin M.blocks)
  let Lin : Fin (Fintype.card (Fin M.blocks × Fin M.blocks)) →
      Word.Mat df (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
        (.tensor (.letter none) (listWord u)) →ₗ[ℂ]
        ((M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) → ℂ) := fun m =>
    LinearMap.pi (fun ij => MultLines.doubledReadC M hsize (dec.symm m).1 (dec.symm m).2 ij) ∘ₗ
      R.doubledCompress df κl u
  have real : ∀ y ∈ ML.doubledRows u, ∃ (m : Fin (Fintype.card (Fin M.blocks × Fin M.blocks)))
      (D : Diagram (readAlphabet R.alph.Gen df readf).Gen
        (.tensor (.letter none) (.tensor (.tensor (.letter none) (listWord u)) (.letter none)))
        (.tensor (.letter none) (listWord u))) (s : ℂ),
      (fun ij => L.complexEmbedding (y ij)) = s • Lin m ((readAlphabet R.alph.Gen df readf).read' D) := by
    rintro y ⟨v, e, ℓ, h, sv, ev, hl, c, hx, rfl⟩
    cases hb : M.leftOf sv c with
    | none =>
      exact absurd (by rw [ML.prow_eq_zero_of_leftOf e ℓ h sv ev c hb]; rfl) hx
    | some b' =>
      subst ev
      have hA := (realisedAs_slot (R := R) h).tensor (realisedAs_one (R := R) (listWord u) (R.eWord u))
      have hYr := hA.comp (realisedAs_unitOf laws e ℓ)
      have hSYr := hYr.comp (realisedAs_selProj laws sv)
      rw [selProj_eq_selAt] at hSYr
      obtain ⟨DY, hDY, rY⟩ := hYr
      obtain ⟨DSY, hDSY, rSY⟩ := hSYr
      obtain ⟨rt, hrt, rrt⟩ := realisedAs_rtMat laws sv.letters
      have hG := reads_doubledDiagram laws rY rSY rrt
      have hC := read_doubledDiagram iso letters readf gen rooted twoSided mulAbsorb DY DSY rt hDY hDSY hrt
      unfold ReadsAs at hG
      rw [hG] at hC
      refine ⟨dec (b', c), R.doubledDiagram DY DSY rt,
        (L.complexEmbedding (R.conj (ML.norm sv b' c (M.lineIdx sv b' c hb))))⁻¹, ?_⟩
      funext ij
      have hGm : R.doubledCompress df κl u ((readAlphabet R.alph.Gen df readf).read' (R.doubledDiagram DY DSY rt)) =
          (R.doubledMat laws sv.letters sv (R.twistedNode laws e ℓ h)).map L.complexEmbedding := by
        ext a b
        have := congrFun (congrFun hC ((R.eF u).symm a)) ((R.eRef.prodCongr ((R.eF u).prodCongr R.eRef)).symm b)
        simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at this
        exact this.symm
      simp only [Pi.smul_apply, smul_eq_mul, Lin, LinearMap.comp_apply, LinearMap.pi_apply, dec,
        Equiv.symm_apply_apply, hGm]
      exact ML.doubled_eq e ℓ h sv rfl hl c b' hb ij.1 ij.2
  obtain ⟨n, rep, -, hbank⟩ := exists_bank_of_alphabetRows (readAlphabet R.alph.Gen df readf) hFT
    (ML.doubledRows u) (fun _ => _) (fun _ => _) Lin real
  refine ⟨_, Set.range rep, id, (Set.finite_range rep).image _, ?_⟩
  intro v e ℓ _ h sv ev hl c hx
  have hy : (fun ij : (M.BasisIdx u × M.UnitIdx × M.UnitIdx) × (M.BasisIdx u × M.UnitIdx × M.UnitIdx) =>
      M.prowAt u (ML.prow e ℓ h sv ev c) ij.1 * R.conj (M.prowAt u (ML.prow e ℓ h sv ev c) ij.2)) ∈
      ML.doubledRows u := ⟨v, e, ℓ, h, sv, ev, hl, c, hx, rfl⟩
  rcases hbank _ hy with h0 | ⟨s, r, -, hsr⟩
  · exfalso
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := congrFun h0 (i, i)
    simp only [Pi.zero_apply, mul_eq_zero, map_eq_zero_iff _ (RingHom.injective R.conj), or_self] at h1
    exact hi h1
  · exact ⟨rep r, ⟨r, rfl⟩, s, fun i j => congrFun hsr (i, j)⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
