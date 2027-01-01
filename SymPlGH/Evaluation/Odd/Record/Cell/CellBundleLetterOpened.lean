module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half-passages of a code of the cell at its opened word (Lemma 15.17, (R5))

Lemma 15.17 (the half-passages through `V` and `Vᵛ`), Lemma 15.16 (the
realization of a word inside an independent word on `W` and `Wᵛ`).

The passage of the word `U` of a code through a letter, as a map of words over the alphabet of the cell
(`wordPass`), is realized as the realized passage between the comparisons of the words (`realize_wordPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe w₁ w₂

section Generic

variable {C : Type w₁} [Category.{w₂} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **A passage realized on the concatenation with a one-letter word**: through the realization `ι` of the word and
the inclusion `ρ⁻¹` of the letter in its one-letter word, followed by a unitary comparison of the words. -/
theorem realize_tensor_letter {A X L Z Z' : C} (ι : A ⟶ X) (p : A ⊗ L ⟶ L ⊗ A) (a : Z ≅ X ⊗ (L ⊗ 𝟙_ C))
    (a' : Z' ≅ (L ⊗ 𝟙_ C) ⊗ X) (ha : d.adjoint a.inv = a.hom) :
    d.adjoint ((ι ⊗ₘ (ρ_ L).inv) ≫ a.inv) ≫ p ≫ (((ρ_ L).inv ⊗ₘ ι) ≫ a'.inv) =
      a.hom ≫ (X ◁ (ρ_ L).hom) ≫ realPass d ι p ≫ ((ρ_ L).inv ▷ X) ≫ a'.inv := by
  simp only [MonoidalCategory.tensorHom_def, Detectors.LiftDagger.adjoint_comp', ha,
    Detectors.LiftDagger.adjoint_whiskerRight', Detectors.LiftDagger.adjoint_whiskerLeft',
    Detectors.LiftDagger.adjoint_rightUnitor_inv, realPass, Category.assoc]
  rw [← whisker_exchange_assoc]

end Generic

section Entries

open SymPlGH.Evaluation.Frames.CodeFamily.Carrier OrderedCoordinateMatrix

variable {A X L α β : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Entrywise formula for `(1 ⊗ ofEquiv e) M`. -/
theorem one_kron_ofEquiv_mul_apply {n : Type} (e : α ≃ β) (M : Matrix (A × α) n ℂ) (a : A) (z : β) (j : n) :
    (((1 : Matrix A A ℂ) ⊗ₖ ofEquiv e) * M) (a, z) j = M (a, e.symm z) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply,
    ite_mul, one_mul, zero_mul]
  simp [← Equiv.symm_apply_eq]

/-- Entrywise formula for `M (1 ⊗ ofEquiv e)`. -/
theorem mul_one_kron_ofEquiv_apply {m : Type} [Fintype m] (e : α ≃ β) (M : Matrix m (A × β) ℂ) (i : m) (a : A)
    (x : α) : (M * ((1 : Matrix A A ℂ) ⊗ₖ ofEquiv e)) i (a, x) = M i (a, e x) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entrywise formula for the adjoint right unitor beside an identity, followed by `N`. -/
theorem rtensorMat_rightUnitorMat_adj_mul_apply {n : Type} (N : Matrix (A × (L × X)) n ℂ) (a : A) (y : L) (u : Unit)
    (x : X) (j : n) :
    (rtensorMat ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat L)ᴴ X * N) (a, ((y, u), x)) j = N (a, (y, x)) j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, rtensorMat, Matrix.of_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, rightUnitorMat, star_mul', apply_ite (star : ℂ → ℂ), star_one, star_zero,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Entrywise formula for `N` followed by the right unitor beside identities. -/
theorem mul_one_kron_one_kron_rightUnitorMat_apply {m : Type} [Fintype m] (N : Matrix m (A × (X × L)) ℂ) (i : m)
    (a : A) (x : X) (y : L) (u : Unit) :
    (N * ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ rightUnitorMat L))) i (a, (x, (y, u))) = N i (a, (x, y)) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, rightUnitorMat,
    Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  simp [eq_comm]

/-- **A reading conjugated by the comparisons of the words and the unitors of a letter**, at the coordinates of the
pairs: the entries of the reading. -/
theorem conj_read_apply {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    {c : Matrix (X × A) (A × X) ℂ} (hc : cᴴ * c = 1) (R : Matrix (A × (L × X)) (A × (X × L)) ℂ)
    (e₁ : Z ≃ X × (L × Unit)) (e₂ : Z' ≃ (L × Unit) × X)
    {G₀ : Matrix (A × Z') (A × Z) ℂ} {G₁ : Matrix (A × Z') (A × (X × (L × Unit))) ℂ}
    {Gd : Matrix (A × (X × (L × Unit))) (A × Z) ℂ} {G₂ : Matrix (A × Z') (A × (X × L)) ℂ}
    {Gc : Matrix (A × (X × L)) (A × (X × (L × Unit))) ℂ} {Gr : Matrix (A × L) (A × (L × Unit)) ℂ}
    {G₃ : Matrix (A × Z') (A × (L × X)) ℂ} {Ga : Matrix (A × Z') (A × ((L × Unit) × X)) ℂ}
    {Gb : Matrix (A × ((L × Unit) × X)) (A × (L × X)) ℂ} {Gr' : Matrix (A × (L × Unit)) (A × L) ℂ}
    (h₀ : G₀ = G₁ * Gd) (hd : Gd = (1 : Matrix A A ℂ) ⊗ₖ ofEquiv e₁) (h₁ : G₁ = G₂ * Gc)
    (hc' : Gc = ltensorMat c Gr) (hr : Gr = (1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat L) (h₂ : G₂ = G₃ * R)
    (h₃ : G₃ = Ga * Gb) (ha : Ga = (1 : Matrix A A ℂ) ⊗ₖ ofEquiv e₂.symm) (hb : Gb = rtensorMat Gr' X)
    (hr' : Gr' = ((1 : Matrix A A ℂ) ⊗ₖ rightUnitorMat L)ᴴ) (t t' : A) (y y' : L) (x x' : X) :
    G₀ (t, e₂.symm ((y, ()), x)) (t', e₁.symm (x', (y', ()))) = R (t, (y, x)) (t', (x', y')) := by
  subst h₀ hd h₁ hc' hr h₂ h₃ ha hb hr'
  rw [mul_one_kron_ofEquiv_apply, Equiv.apply_symm_apply, Frames.ltensorMat_one_kron c hc,
    mul_one_kron_one_kron_rightUnitorMat_apply, Matrix.mul_assoc, one_kron_ofEquiv_mul_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, rtensorMat_rightUnitorMat_adj_mul_apply]

/-- Entrywise formula for `M (ofEquiv e ⊗ 1)`. -/
theorem mul_ofEquiv_kron_one_apply {m : Type} [Fintype m] (e : α ≃ β) (M : Matrix m (β × A) ℂ) (i : m) (x : α)
    (a : A) : (M * (ofEquiv e ⊗ₖ (1 : Matrix A A ℂ))) i (x, a) = M i (e x, a) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply,
    mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **A passage conjugated by a permutation of the coordinates of the code**: the passage read along the bijection. -/
theorem conj_ofEquiv_eq (e : α ≃ β) {M : Matrix (A × α) (α × A) ℂ} {N : Matrix (A × β) (β × A) ℂ}
    (h : ∀ y a a' y', M (y, a) (a', y') = N (y, e a) (e a', y')) :
    ((1 : Matrix A A ℂ) ⊗ₖ ofEquiv e.symm)ᴴ * M * (ofEquiv e.symm ⊗ₖ (1 : Matrix A A ℂ)) = N := by
  ext ⟨y, z⟩ ⟨z', y'⟩
  rw [conjTranspose_kronecker, conjTranspose_one, ofEquiv_adj, Equiv.symm_symm, mul_ofEquiv_kron_one_apply,
    one_kron_ofEquiv_mul_apply, h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **The half-passage on renumbered points and coordinates**: the passage of the points past the letter and the
reading, both read along bijections of the points and of the coordinates of the word, give the half-passage read
along them. -/
theorem passInMat_mul_reindex_apply {T W : Type} [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
    (c : Matrix (L × T) (T × L) ℂ) (R : Matrix (T × (L × X)) (T × (X × L)) ℂ) (eA : A ≃ T) (f : W ≃ X)
    {c' : Matrix (L × A) (A × L) ℂ} (hc : c' = c.submatrix (Prod.map id eA) (Prod.map eA id))
    {R' : Matrix (A × (L × W)) ((A × W) × L) ℂ}
    (hR : ∀ p y w p' w' y', R' (p, (y, w)) ((p', w'), y') = R (eA p, (y, f w)) (eA p', (f w', y')))
    (y : L) (p : A) (w : W) (p' : A) (w' : W) (y' : L) :
    (passInMat c' W * R') (y, (p, w)) ((p', w'), y') = letterMat c R (y, (eA p, f w)) ((eA p', f w'), y') := by
  subst hc
  simp only [letterMat, Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply, Matrix.submatrix_apply,
    Prod.map_apply, id, Matrix.one_apply, Equiv.prodAssoc_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, hR]
  rw [← Equiv.sum_comp eA]

end Entries

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.EActY Notation.CRY_2 Notation.CRadj
  Notation.RngY Notation.JCY_2 Notation.BWY Notation.YB Notation.TUPY Notation.EWY Notation.WTY Notation.CRcomp
  Notation.CRwl Notation.CRaph Notation.CRapi Notation.CLcoiso Notation.CWcoiso Notation.WAY

/-- The right unitor of a word with a unitary isometry reads as the right unitor matrix beside the points. -/
theorem cellRead_rightUnitor_hom_wire {Z : EWY} (hZ : (JCY) Z) :
    (CRY) (ρ_ Z).hom = (1 : Matrix TUPY TUPY ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat (WTY Z) := by
  have h := (CRadj) ((EActY).rightUnitor_mem Z)
  have e : (EDagY).adjoint (ρ_ Z).hom = (ρ_ Z).inv := Detectors.LiftDagger.adjoint_rightUnitor_hom _ Z
  rw [e, cellRead_rightUnitor_inv_wire Y hZ] at h
  have h2 := congrArg Matrix.conjTranspose h
  simp only [conjTranspose_conjTranspose] at h2
  exact (conjTranspose_conjTranspose _).symm.trans h2.symm

variable {U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))} {e Pi : aread (AlphY).obj U ⟶ aread (AlphY).obj U}
  {mu : aread (AlphY).obj U ⊗ aread (AlphY).obj U ⟶ aread (AlphY).obj U} {u : 𝟙_ _ ⟶ aread (AlphY).obj U}

open scoped Notation.XWU

/-- **The passage of the word of a code through a letter** as a map of words over the alphabet of the cell. -/
def wordPass (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    (U ⊗ FreeMonoidalCategory.of (Sum.inl b) : Detectors.Alpha.AWords (LObjY)) ⟶
      FreeMonoidalCategory.of (Sum.inl b) ⊗ U :=
  InducedCategory.homMk (P.pass b).map

/-- **The realization of the passage of the word is the realized passage between the comparisons of the words**
(Section 15): the realization of `U ⊗ T` is the concatenation of the realization of `U` with the one-letter word. -/
theorem realize_wordPass (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    (AlphY).realize (wordPass Y P b).hom =
      ((ExtCY).appendIso ((AlphY).rword U) [b]).hom ≫ (XWU ◁ (ρ_ ((ExtCY).letter b)).hom) ≫ P.real b ≫
        ((ρ_ ((ExtCY).letter b)).inv ▷ XWU) ≫ ((ExtCY).appendIso [b] ((AlphY).rword U)).inv :=
  realize_tensor_letter (EDagY) ((AlphY).rincl U) (P.pass b).map ((ExtCY).appendIso ((AlphY).rword U) [b])
    ((ExtCY).appendIso [b] ((AlphY).rword U)) ((ExtCY).appendIso_adjoint_inv _ _)

/-- **The reading of the passage of the word through a letter is the reading of the realized passage**, at the
coordinates of the concatenations split into the coordinates of the realization word and of the letter. -/
theorem cellRead_wordPass_apply (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (t t' : TUPY)
    (y y' : WTY ((ExtCY).letter b)) (x x' : WTY (XWU)) :
    (CRY) ((AlphY).realize (wordPass Y P b).hom) (t, ((WAY) [b] ((AlphY).rword U)).symm ((y, ()), x))
        (t', ((WAY) ((AlphY).rword U) [b]).symm (x', (y', ()))) =
      cellLetterRead Y b (P.real b) (t, (y, x)) (t', (x', y')) := by
  have hρh := (EActY).rightUnitor_mem ((ExtCY).letter b)
  have hρi : (ρ_ ((ExtCY).letter b)).inv ∈ (EActY).actual := (AlphY).ι_actual (Sum.inl b)
  have hai := (ExtCY).appendIso_inv_actual [b] ((AlphY).rword U)
  have hah := (ExtCY).appendIso_hom_actual ((AlphY).rword U) [b]
  have r3 := (EActY).comp_mem ((EActY).whiskerRight_mem (XWU) hρi) hai
  have r2 := (EActY).comp_mem (P.real_actual b) r3
  have r1 := (EActY).comp_mem ((EActY).whiskerLeft_mem (XWU) hρh) r2
  exact conj_read_apply (cellFrame_unitary Y (XWU)).2 (cellLetterRead Y b (P.real b))
    ((WAY) ((AlphY).rword U) [b]) ((WAY) [b] ((AlphY).rword U))
    ((congrArg (CRY) (realize_wordPass Y P b)).trans ((CRcomp) hah r1)) ((CRaph) ((AlphY).rword U) [b])
    ((CRcomp) ((EActY).whiskerLeft_mem (XWU) hρh) r2) ((CRwl) ((CWcoiso) ((AlphY).rword U)) hρh)
    (cellRead_rightUnitor_hom_wire Y ((CLcoiso) b)) ((CRcomp) (P.real_actual b) r3)
    ((CRcomp) ((EActY).whiskerRight_mem (XWU) hρi) hai) ((CRapi) [b] ((AlphY).rword U))
    (cellRead_whiskerRight_wire Y ((CWcoiso) ((AlphY).rword U)) hρi)
    (cellRead_rightUnitor_inv_wire Y ((CLcoiso) b)) t t' y y' x x'

/-- **The reading of the passage of the word through a letter at the opened coordinates** (the reading `r̂ π` of
(R5)): rows a point of the one-slot algebra, the coordinate of the letter and the coordinates of the opened word;
columns the point, the coordinates of the opened word and of the letter. -/
def rhatPass (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) :
    Matrix (oneSlotPt S × (Fin q × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (wireKept period ((AlphY).rword U))))
      ((oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) ×
        Fin q) ℂ :=
  ((CRY) ((AlphY).realize (wordPass Y P b).hom)).submatrix
    (fun p => (pairTupEquivAt (cell_last_two Y) p.1, (cellAppendEquiv Y (FreeMonoidalCategory.of (Sum.inl b)) U).symm
      ((cellWireLetterEquiv Y b).symm p.2.1, cellKeptEquiv Y U p.2.2)))
    (fun p => (pairTupEquivAt (cell_last_two Y) p.1.1, (cellAppendEquiv Y U (FreeMonoidalCategory.of (Sum.inl b))).symm
      (cellKeptEquiv Y U p.1.2, (cellWireLetterEquiv Y b).symm p.2)))

/-- **The entries of the reading at the opened coordinates are those of the reading of the realized passage.** -/
theorem rhatPass_apply (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (p p' : oneSlotPt S) (y y' : Fin q)
    (w w' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) :
    rhatPass Y P b (p, (y, w)) ((p', w'), y') =
      cellLetterRead Y b (P.real b) (pairTupEquivAt (cell_last_two Y) p, (((cellWireLetterEquiv Y b).symm y).1,
        cellKeptEquiv Y U w)) (pairTupEquivAt (cell_last_two Y) p', (cellKeptEquiv Y U w',
          ((cellWireLetterEquiv Y b).symm y').1)) := by
  cases b
  · exact cellRead_wordPass_apply Y P false _ _ y y' _ _
  · exact cellRead_wordPass_apply Y P true _ _ y y' _ _

/-- **The half-passage at the opened word through a left letter of charge `±1`** ((R5)): the passage of the one-slot
algebra through the carrier of the letter, beside the opened word, after the reading `r̂ π` of the passage of the word
through the letter `W` or `Wᵛ` of its grade. -/
def letterPassA (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (a : Fin (Charged.dLetters period)) :
    Matrix (Fin q × (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (wireKept period ((AlphY).rword U))))
      ((oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) ×
        Fin q) ℂ :=
  Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W a))
    (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) * rhatPass Y P b

/-- **The half-passage at the opened word is the half-passage of the code at the coordinates of the opened word**:
its entries are those of `letterTq` along the points of the pair and the coordinates of the word, when the carrier of
the letter is the left carrier of the grade of the letter `W` or `Wᵛ`. -/
theorem letterPassA_apply (P : LetterPasses (AlphY) U e Pi mu u) (b : Bool) (a : Fin (Charged.dLetters period))
    (hcar : chargedDCarrier period S.V S.W a = if b then S.W (period - 1) else S.W 1) (y : Fin q) (p : oneSlotPt S)
    (w : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) (p' : oneSlotPt S)
    (w' : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period ((AlphY).rword U))) (y' : Fin q) :
    letterPassA Y P b a (y, (p, w)) ((p', w'), y') =
      letterTq Y P b (y, (pairTupEquivAt (cell_last_two Y) p, cellKeptEquiv Y U w))
        ((pairTupEquivAt (cell_last_two Y) p', cellKeptEquiv Y U w'), y') := by
  cases b
  · have h1 : (S.outer.framePassage Y.M.L1 (Fine.lastTwo Y.O.sort)).submatrix
        ((Equiv.refl (Fin q)).prodCongr (pairTupEquivAt (cell_last_two Y)))
        ((pairTupEquivAt (cell_last_two Y)).prodCongr (Equiv.refl (Fin q))) = pairPassage (S.W 1) := by
      rw [leftL1_eq Y.M]
      exact framePassage_pairTupEquivAt (cell_last_two Y) _
    have hc : pairPassage (chargedDCarrier period S.V S.W a) =
        (S.outer.framePassage Y.M.L1 (Fine.lastTwo Y.O.sort)).submatrix
          ((Equiv.refl (Fin q)).prodCongr (pairTupEquivAt (cell_last_two Y)))
          ((pairTupEquivAt (cell_last_two Y)).prodCongr (Equiv.refl (Fin q))) := by
      rw [hcar, h1]
      rfl
    exact passInMat_mul_reindex_apply _ _ (pairTupEquivAt (cell_last_two Y)) (cellKeptEquiv Y U) hc
      (fun p y w p' w' y' => rhatPass_apply Y P false p p' y y' w w') y p w p' w' y'
  · have h1 : (S.outer.framePassage Y.M.Lv (Fine.lastTwo Y.O.sort)).submatrix
        ((Equiv.refl (Fin q)).prodCongr (pairTupEquivAt (cell_last_two Y)))
        ((pairTupEquivAt (cell_last_two Y)).prodCongr (Equiv.refl (Fin q))) = pairPassage (S.W (period - 1)) := by
      rw [leftLv_eq Y.M]
      exact framePassage_pairTupEquivAt (cell_last_two Y) _
    have hc : pairPassage (chargedDCarrier period S.V S.W a) =
        (S.outer.framePassage Y.M.Lv (Fine.lastTwo Y.O.sort)).submatrix
          ((Equiv.refl (Fin q)).prodCongr (pairTupEquivAt (cell_last_two Y)))
          ((pairTupEquivAt (cell_last_two Y)).prodCongr (Equiv.refl (Fin q))) := by
      rw [hcar, h1]
      rfl
    exact passInMat_mul_reindex_apply _ _ (pairTupEquivAt (cell_last_two Y)) (cellKeptEquiv Y U) hc
      (fun p y w p' w' y' => rhatPass_apply Y P true p p' y y' w w') y p w p' w' y'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
