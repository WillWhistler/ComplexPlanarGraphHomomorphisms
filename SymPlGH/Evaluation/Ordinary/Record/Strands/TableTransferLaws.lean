module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.TableTransferReadings
public import SymPlGH.Evaluation.Ordinary.Record.Strands.MatrixUnitGaugeData
public import SymPlGH.Core.AlgebraicMatrixEntries
public import SymPlGH.Evaluation.Odd.Positions.Ranks

/-!
# The laws of the fibre on transferred tables

See Lemmas 17.26 and 17.29. When every
polynomial identity with algebraic coefficients of the tables of the word gauge of a regular fibre and further entries
holds at transferred values, every law the inputs at the cut state through jointly polynomial readings holds on the
transferred tables: standard cups stay standard (`CupStandard.transfer`), families of tags stay families of tags, ranks
included (the rank of an idempotent matrix is its trace; `TagFamilies.transfer`), matrix units stay matrix units, also
those resolving a projection (`MatrixUnitActs.transfer`, `MatrixUnitActsP.transfer`), transferred opened points are
orthonormal (`CodeFibre.transfer`), literal code maps stay literal (`OpsLiteral.transfer`), literal passages of the code
past a word stay literal with the transferred scalar (`PassageK.transfer`), readings of code legs depending on a label
through a function stay so (`rval_class_transfer`), and so does the loop average with the transferred weight
(`loopAvg_transfer`). Values jointly polynomial with algebraic transferred values are algebraic
(`JMat.algebraic_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Odd.Record.AlgebraicReading
open SymPlGH.Decision.RealTest (AlgC mem_algC)
open scoped Matrix Kronecker

/-! ## Algebraic values and traces -/

/-- A joint reading at an algebraic point is algebraic. -/
theorem JNum.algebraic_right {σ : Type} {z w : σ → ℂ} (hw : ∀ v, IsAlgebraic ℚ (w v)) {a b : ℂ}
    (h : JNum z w a b) : IsAlgebraic ℚ b := by
  obtain ⟨E, hE, -, rfl⟩ := h
  exact isAlgebraic_of_algPoly hE hw

/-- A joint matrix at an algebraic point has algebraic entries. -/
theorem JMat.algebraic_right {σ : Type} {z w : σ → ℂ} (hw : ∀ v, IsAlgebraic ℚ (w v)) {m n : Type}
    {A B : Matrix m n ℂ} (h : JMat z w A B) (i : m) (j : n) : IsAlgebraic ℚ (B i j) :=
  (h.entry i j).algebraic_right hw

/-- The trace of a joint matrix is a joint reading. -/
theorem JNum.trace {σ : Type} {z w : σ → ℂ} {n : Type} [Fintype n] {A B : Matrix n n ℂ} (h : JMat z w A B) :
    JNum z w A.trace B.trace :=
  JNum.sum _ fun i _ => h.entry i i

section Regular

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R₀ : RegularFibre F Lab) (B : FiniteGens F) {σ : Type} (za : σ → ℂ)
  (t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ) (wa : σ → ℂ) (ht : SameGram (R₀.gauge R₀.wordGauge) B t)

private theorem rank_cast_eq_trace {n : Type} [Fintype n] [DecidableEq n] {z : Matrix n n ℂ} (idem : z * z = z) :
    (z.rank : ℂ) = Matrix.trace z := by
  rw [← Matrix.finrank_range_mulVecLin]
  exact Odd.Positions.finrank_range_eq_trace idem

variable {R₀ B za t wa ht} in
/-- **A standard algebraic cup stays standard on the transferred tables.** -/
theorem CupStandard.transfer (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    {X Y : Word L} {ω : F.homSpan .empty (.tensor X Y)} (hω : ∀ i j, IsAlgebraic ℚ (ω.1 i j))
    (h : CupStandard (R₀.gauge R₀.wordGauge) ω) : CupStandard (tableFibre (R₀.gauge R₀.wordGauge) B t ht) ω :=
  fun l m => ⟨JMat.eq_of htr ((jmat_cupComp R₀ B za t wa ht ω hω l m).mul
      (jmat_cupComp R₀ B za t wa ht ω hω l m).conjTranspose) JMat.one (h l m).1,
    JMat.eq_of htr ((jmat_cupComp R₀ B za t wa ht ω hω l m).conjTranspose.mul
      (jmat_cupComp R₀ B za t wa ht ω hω l m)) JMat.one (h l m).2⟩

end Regular

namespace TypedRecord

namespace Ribbon

section Tags

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {R₀ : RegularFibre F Lab} {B : FiniteGens F} {σ : Type} {za : σ → ℂ}
  {t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ} {wa : σ → ℂ} {ht : SameGram (R₀.gauge R₀.wordGauge) B t}

/-- **Families of tags stay families of tags on the transferred tables** (Lemma 17.26), the ranks being the traces. -/
theorem TagFamilies.transfer (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    {G : Type} [_root_.Group G] [MulAction G Lab] {Gy : L → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
    {Tf₁ : ∀ y, Gy y → ∀ a b,
      Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b) ((R₀.gauge R₀.wordGauge).Idx (.letter y) a b) ℂ}
    {Tf₂ : ∀ y, Gy y → ∀ a b, Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b)
      ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) a b) ℂ}
    {M : L → ℕ} {grOf : ∀ y, Gy y → G} {tagged : L → Prop}
    (hT : ∀ y g a b, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (Tf₁ y g a b)
      (Tf₂ y g a b))
    (TF : TagFamilies (R₀.gauge R₀.wordGauge) Gy Tf₁ M grOf tagged) :
    TagFamilies (tableFibre (R₀.gauge R₀.wordGauge) B t ht) Gy Tf₂ M grOf tagged where
  adjoint y g a b := JMat.eq_of htr (hT y g a b).conjTranspose (hT y g a b) (TF.adjoint y g a b)
  idem y g a b := JMat.eq_of htr ((hT y g a b).mul (hT y g a b)) (hT y g a b) (TF.idem y g a b)
  orth y g h a b hgh := JMat.eq_of htr ((hT y g a b).mul (hT y h a b)) JMat.zero (TF.orth y g h a b hgh)
  sum y a b := JMat.eq_of htr (JMat.sum _ fun g _ => hT y g a b) JMat.one (TF.sum y a b)
  rank y g a b := by
    have hidem := JMat.eq_of htr ((hT y g a b).mul (hT y g a b)) (hT y g a b) (TF.idem y g a b)
    have htrace := JNum.eq_of htr (JNum.trace (hT y g a b)) (JNum.const (isAlgebraic_natCast (Tf₁ y g a b).rank))
      (rank_cast_eq_trace (TF.idem y g a b)).symm
    have e : (Tf₂ y g a b).rank = (Tf₁ y g a b).rank := by
      exact_mod_cast (rank_cast_eq_trace hidem).trans htrace
    rw [e]
    exact TF.rank y g a b
  shift y hy g a b hne := by
    by_contra hb
    have h0 : Tf₁ y g a b = 0 := by
      by_contra h1
      exact hb (TF.shift y hy g a b h1)
    exact hne (JMat.eq_of htr (hT y g a b) JMat.zero h0)

/-- **Matrix units stay matrix units on the transferred tables.** -/
theorem MatrixUnitActs.transfer (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {Bn : ℕ}
    {ML₁ MR₁ : ∀ y : L, Blk → Fin Bn → Fin Bn → ∀ l m : Lab,
      Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ℂ}
    {ML₂ MR₂ : ∀ y : L, Blk → Fin Bn → Fin Bn → ∀ l m : Lab,
      Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m)
        ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m) ℂ}
    (hL : ∀ y i p q l m, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (ML₁ y i p q l m) (ML₂ y i p q l m))
    (hR : ∀ y i p q l m, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (MR₁ y i p q l m) (MR₂ y i p q l m))
    {y : L} (h : MatrixUnitActs ML₁ MR₁ y) : MatrixUnitActs ML₂ MR₂ y where
  mulL l m i p q i' p' q' := JMat.eq_of htr ((hL y i p q l m).mul (hL y i' p' q' l m))
    (by split_ifs
        · exact hL y i p q' l m
        · exact JMat.zero) (h.mulL l m i p q i' p' q')
  mulR l m i p q i' p' q' := JMat.eq_of htr ((hR y i p q l m).mul (hR y i' p' q' l m))
    (by split_ifs
        · exact hR y i p' q l m
        · exact JMat.zero) (h.mulR l m i p q i' p' q')
  adjL l m i p q := JMat.eq_of htr (hL y i p q l m).conjTranspose (hL y i q p l m) (h.adjL l m i p q)
  adjR l m i p q := JMat.eq_of htr (hR y i p q l m).conjTranspose (hR y i q p l m) (h.adjR l m i p q)
  sumL l m := JMat.eq_of htr (JMat.sum _ fun i _ => JMat.sum _ fun p _ => hL y i p p l m) JMat.one (h.sumL l m)
  sumR l m := JMat.eq_of htr (JMat.sum _ fun i _ => JMat.sum _ fun p _ => hR y i p p l m) JMat.one (h.sumR l m)
  commLR l m i p q i' p' q' := JMat.eq_of htr ((hL y i p q l m).mul (hR y i' p' q' l m))
    ((hR y i' p' q' l m).mul (hL y i p q l m)) (h.commLR l m i p q i' p' q')

/-- **Matrix units resolving a projection stay so on the transferred tables**, resolving the transferred
projection. -/
theorem MatrixUnitActsP.transfer (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
      P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)
    {Blk : Type} [Fintype Blk] [DecidableEq Blk] {Bn : ℕ}
    {ML₁ MR₁ : ∀ y : L, Blk → Fin Bn → Fin Bn → ∀ l m : Lab,
      Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ℂ}
    {ML₂ MR₂ : ∀ y : L, Blk → Fin Bn → Fin Bn → ∀ l m : Lab,
      Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m)
        ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m) ℂ}
    (hL : ∀ y i p q l m, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (ML₁ y i p q l m) (ML₂ y i p q l m))
    (hR : ∀ y i p q l m, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (MR₁ y i p q l m) (MR₂ y i p q l m))
    {y : L} {Pr₁ : ∀ l m : Lab,
      Matrix ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ((R₀.gauge R₀.wordGauge).Idx (.letter y) l m) ℂ}
    {Pr₂ : ∀ l m : Lab, Matrix ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m)
      ((tableFibre (R₀.gauge R₀.wordGauge) B t ht).Idx (.letter y) l m) ℂ}
    (hP : ∀ l m, JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (Pr₁ l m) (Pr₂ l m))
    (h : MatrixUnitActsP ML₁ MR₁ y Pr₁) : MatrixUnitActsP ML₂ MR₂ y Pr₂ where
  mulL l m i p q i' p' q' := JMat.eq_of htr ((hL y i p q l m).mul (hL y i' p' q' l m))
    (by split_ifs
        · exact hL y i p q' l m
        · exact JMat.zero) (h.mulL l m i p q i' p' q')
  mulR l m i p q i' p' q' := JMat.eq_of htr ((hR y i p q l m).mul (hR y i' p' q' l m))
    (by split_ifs
        · exact hR y i p' q l m
        · exact JMat.zero) (h.mulR l m i p q i' p' q')
  adjL l m i p q := JMat.eq_of htr (hL y i p q l m).conjTranspose (hL y i q p l m) (h.adjL l m i p q)
  adjR l m i p q := JMat.eq_of htr (hR y i p q l m).conjTranspose (hR y i q p l m) (h.adjR l m i p q)
  sumL l m := JMat.eq_of htr (JMat.sum _ fun i _ => JMat.sum _ fun p _ => hL y i p p l m) (hP l m) (h.sumL l m)
  sumR l m := JMat.eq_of htr (JMat.sum _ fun i _ => JMat.sum _ fun p _ => hR y i p p l m) (hP l m) (h.sumR l m)
  commLR l m i p q i' p' q' := JMat.eq_of htr ((hL y i p q l m).mul (hR y i' p' q' l m))
    ((hR y i' p' q' l m).mul (hL y i p q l m)) (h.commLR l m i p q i' p' q')

end Tags

end Ribbon

namespace CodeLegs

variable {ι : Type} {F : Alphabet (Option ι)} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  {R₀ : RegularFibre F Lab} {B : FiniteGens F} {σ : Type} {za : σ → ℂ}
  {t : TabVar (R₀.gauge R₀.wordGauge) B → ℂ} {wa : σ → ℂ} {ht : SameGram (R₀.gauge R₀.wordGauge) B t}
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {line' neutral' evenSort' : Option ι → Prop} {reader' : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {P₁ : PlainPalette (R₀.gauge R₀.wordGauge) line neutral evenSort reader}
  {P₂ : PlainPalette (tableFibre (R₀.gauge R₀.wordGauge) B t ht) line' neutral' evenSort' reader'}
  {D : ℕ}

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable (htr : ∀ P : (TabVar (R₀.gauge R₀.wordGauge) B ⊕ σ → ℂ) → ℂ, AlgPoly P →
  P (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) = 0 → P (Sum.elim t wa) = 0)

include htr in
/-- **Opened points jointly polynomial with orthonormal opened points are orthonormal opened points.** -/
def CodeFibre.transfer (C₁ : CodeFibre P₁.fibre D)
    (pv₂ : ∀ a : Lab, Fin D → (R₀.gauge R₀.wordGauge).Idx codeLetter a a → ℂ)
    (hpv : ∀ a i, JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (C₁.pv a i)
      (pv₂ a i)) : CodeFibre P₂.fibre D where
  neutral := C₁.neutral
  pv := pv₂
  pv_orthonormal a i j := JNum.eq_of htr (JNum.sum _ fun k _ => ((hpv a i).entry k).star.mul ((hpv a j).entry k))
    (JNum.const (AlgEntries.indicator _)) (C₁.pv_orthonormal a i j)
  pv_card := C₁.pv_card

variable {C₁ : CodeFibre P₁.fibre D} {C₂ : CodeFibre P₂.fibre D}
  (hpv : ∀ (a : Lab) (i : Fin D),
    JVec (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) (C₁.pv a i) (C₂.pv a i))

include htr hpv in
/-- **Literal algebraic code maps stay literal at the transferred opened points.** -/
theorem OpsLiteral.transfer {O : CodeOps F} (hcounit : ∀ i j, IsAlgebraic ℚ (O.counit i j))
    (hcopy : ∀ i j, IsAlgebraic ℚ (O.copy i j)) (hKK : ∀ i j, IsAlgebraic ℚ (O.crossKK i j))
    (hKY : ∀ y i j, IsAlgebraic ℚ (O.crossKY y i j)) (h : OpsLiteral C₁ O) : OpsLiteral C₂ O where
  crossKY y a c i v := by
    have hb : ∀ k, P₂.fibre.map (O.crossKYH y) a c *ᵥ (P₂.fibre.J codeLetter (.letter (some y)) a c *ᵥ
        relTensorVec (I₁ := fun m => P₂.fibre.Idx codeLetter a m) (I₂ := fun m => P₂.fibre.Idx (.letter (some y)) m c)
          a (C₂.pv a i) (Pi.single k 1)) = P₂.fibre.J (.letter (some y)) codeLetter a c *ᵥ
        relTensorVec (I₁ := fun m => P₂.fibre.Idx (.letter (some y)) a m) (I₂ := fun m => P₂.fibre.Idx codeLetter m c)
          c (Pi.single k 1) (C₂.pv c i) := fun k =>
      JVec.eq_of htr ((jmat_map R₀ B za t wa ht (O.crossKYH y) (hKY y) a c).mulVec
          ((jmat_J R₀ B za t wa ht _ _ a c).mulVec (JVec.relTensor a (hpv a i) (JVec.single k))))
        ((jmat_J R₀ B za t wa ht _ _ a c).mulVec (JVec.relTensor c (JVec.single k) (hpv c i)))
        (h.crossKY y a c i (Pi.single k 1))
    rw [pi_eq_sum_univ' v]
    simp only [relTensorVec_sum_right', relTensorVec_sum_left', relTensorVec_smul_right', relTensorVec_smul_left',
      Matrix.mulVec_sum, Matrix.mulVec_smul, hb]
  crossKK a i j := JVec.eq_of htr ((jmat_map R₀ B za t wa ht O.crossKKH hKK a a).mulVec
      ((jmat_J R₀ B za t wa ht _ _ a a).mulVec (JVec.relTensor a (hpv a i) (hpv a j))))
    ((jmat_J R₀ B za t wa ht _ _ a a).mulVec (JVec.relTensor a (hpv a j) (hpv a i))) (h.crossKK a i j)
  copy a i := JVec.eq_of htr ((jmat_map R₀ B za t wa ht O.copyH hcopy a a).mulVec (hpv a i))
    ((jmat_J R₀ B za t wa ht _ _ a a).mulVec (JVec.relTensor a (hpv a i) (hpv a i))) (h.copy a i)
  counit a i := JVec.eq_of htr ((jmat_map R₀ B za t wa ht O.counitH hcounit a a).mulVec (hpv a i)) (JVec.single _)
    (h.counit a i)

include htr hpv in
/-- **A literal passage of `κ^m` past a word, a multiple of an algebraic map, stays literal on the transferred tables
with the transferred scalar.** -/
theorem PassageK.transfer {W : Word (Option ι)} {m : ℕ} {A : Mat F.dim (.tensor (kWord m) W) (.tensor W (kWord m))}
    (hA : A ∈ F.homSpan _ _) (hAalg : ∀ i j, IsAlgebraic ℚ (A i j)) {s s' : ℂ}
    (hs : JNum (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) s s')
    (h : PassageK C₁ m (s • A) (Submodule.smul_mem _ s hA)) : PassageK C₂ m (s' • A) (Submodule.smul_mem _ s' hA) := by
  intro a c j η
  have hmap : JMat (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa)
      (P₁.fibre.map ⟨s • A, Submodule.smul_mem _ s hA⟩ a c)
      (P₂.fibre.map ⟨s' • A, Submodule.smul_mem _ s' hA⟩ a c) := by
    have e₁ : P₁.fibre.map ⟨s • A, Submodule.smul_mem _ s hA⟩ a c = s • P₁.fibre.map ⟨A, hA⟩ a c :=
      P₁.fibre.map_smul s ⟨A, hA⟩ a c
    have e₂ : P₂.fibre.map ⟨s' • A, Submodule.smul_mem _ s' hA⟩ a c = s' • P₂.fibre.map ⟨A, hA⟩ a c :=
      P₂.fibre.map_smul s' ⟨A, hA⟩ a c
    rw [e₁, e₂]
    exact JMat.smul hs (jmat_map R₀ B za t wa ht ⟨A, hA⟩ hAalg a c)
  have hb : ∀ k, P₂.fibre.map ⟨s' • A, Submodule.smul_mem _ s' hA⟩ a c *ᵥ (P₂.fibre.J (kWord m) W a c *ᵥ
      relTensorVec (I₁ := fun b => P₂.fibre.Idx (kWord m) a b) (I₂ := fun b => P₂.fibre.Idx W b c) a
        (ptW C₂ (kWord m) a j) (Pi.single k 1)) = P₂.fibre.J W (kWord m) a c *ᵥ
      relTensorVec (I₁ := fun b => P₂.fibre.Idx W a b) (I₂ := fun b => P₂.fibre.Idx (kWord m) b c) c
        (Pi.single k 1) (ptW C₂ (kWord m) c j) := fun k =>
    JVec.eq_of htr (hmap.mulVec ((jmat_J R₀ B za t wa ht _ _ a c).mulVec
        (JVec.relTensor a (jvec_ptW hpv (kWord m) a j) (JVec.single k))))
      ((jmat_J R₀ B za t wa ht _ _ a c).mulVec (JVec.relTensor c (JVec.single k) (jvec_ptW hpv (kWord m) c j)))
      (h a c j (Pi.single k 1))
  rw [pi_eq_sum_univ' η]
  simp only [relTensorVec_sum_right', relTensorVec_sum_left', relTensorVec_smul_right', relTensorVec_smul_left',
    Matrix.mulVec_sum, Matrix.mulVec_smul, hb]

include htr hpv in
/-- **A reading of an algebraic map of code legs depending on a label through a function still does on the
transferred tables.** -/
theorem rval_class_transfer {Y : Type} (y : Lab → Y) {X : Word (Option ι)} (M : Mat F.dim X .empty)
    (hM : M ∈ F.homSpan X .empty) (hMalg : ∀ i j, IsAlgebraic ℚ (M i j)) (p : PIdx D X)
    (h : ∃ f : Y → ℂ, ∀ b, rval C₁ b M hM p = f (y b)) : ∃ f : Y → ℂ, ∀ b, rval C₂ b M hM p = f (y b) := by
  classical
  obtain ⟨f, hf⟩ := h
  have hc : ∀ b b', y b = y b' → rval C₂ b M hM p = rval C₂ b' M hM p := fun b b' hb =>
    JNum.eq_of htr (jnum_rval hpv b M hM hMalg p) (jnum_rval hpv b' M hM hMalg p)
      ((hf b).trans (by rw [hb]; exact (hf b').symm))
  refine ⟨fun y₀ => if hy : ∃ b, y b = y₀ then rval C₂ hy.choose M hM p else 0, fun b => ?_⟩
  have hex : ∃ b', y b' = y b := ⟨b, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hc b hex.choose hex.choose_spec.symm

include htr in
/-- **The loop average of an algebraic cup holds on the transferred tables with the transferred weight.** -/
theorem loopAvg_transfer {Ab A : Word (Option ι)} {ω : Mat F.dim .empty (.tensor Ab A)} (hω : ω ∈ F.homSpan _ _)
    (hωalg : ∀ i j, IsAlgebraic ℚ (ω i j)) (x₀ : Lab) {Y : Type} (y : Lab → Y) {q q' : ℂ}
    (hq : JNum (Sum.elim (fibreTables (R₀.gauge R₀.wordGauge) B) za) (Sum.elim t wa) q q')
    (h : ∀ f : Y → ℂ, ∑ b, loopWeight P₁.fibre ω hω x₀ b * f (y b) =
      q * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, f (y x))) :
    ∀ f : Y → ℂ, ∑ b, loopWeight P₂.fibre ω hω x₀ b * f (y b) = q' * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, f (y x)) := by
  classical
  have hcard : IsAlgebraic ℚ ((Fintype.card Lab : ℂ)⁻¹) := (isAlgebraic_natCast _).inv
  have hsumite : ∀ y₀ : Y, IsAlgebraic ℚ ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, (if y x = y₀ then (1 : ℂ) else 0)) :=
    fun y₀ => mem_algC.mp (mul_mem (mem_algC.mpr hcard) (sum_mem fun x _ => mem_algC.mpr (AlgEntries.indicator _)))
  have hind : ∀ y₀ : Y, ∑ b, loopWeight P₂.fibre ω hω x₀ b * (if y b = y₀ then (1 : ℂ) else 0) =
      q' * ((Fintype.card Lab : ℂ)⁻¹ * ∑ x, (if y x = y₀ then (1 : ℂ) else 0)) := fun y₀ =>
    JNum.eq_of htr (JNum.sum _ fun b _ => (jnum_loopWeight R₀ B za t wa ht P₁ P₂ ω hω hωalg x₀ b).mul
        (JNum.const (AlgEntries.indicator _)))
      (hq.mul (JNum.const (hsumite y₀))) (h fun y' => if y' = y₀ then 1 else 0)
  intro f
  have hf : ∀ b, f (y b) = ∑ y₀ ∈ Finset.univ.image y, f y₀ * (if y b = y₀ then (1 : ℂ) else 0) := fun b => by
    rw [Finset.sum_eq_single (y b)]
    · simp
    · intro y₀ _ hne
      simp [Ne.symm hne]
    · intro hb
      exact (hb (Finset.mem_image_of_mem y (Finset.mem_univ b))).elim
  have e₁ : ∑ b, loopWeight P₂.fibre ω hω x₀ b * f (y b) = ∑ y₀ ∈ Finset.univ.image y,
      f y₀ * ∑ b, loopWeight P₂.fibre ω hω x₀ b * (if y b = y₀ then (1 : ℂ) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hf b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y₀ _ => by ring
  have e₂ : ∑ x, f (y x) = ∑ y₀ ∈ Finset.univ.image y, f y₀ * ∑ x, (if y x = y₀ then (1 : ℂ) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hf x]
  rw [e₁, e₂]
  simp only [hind, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x _ => by ring

end CodeLegs

end TypedRecord

end SymPlGH.Evaluation.Ordinary
