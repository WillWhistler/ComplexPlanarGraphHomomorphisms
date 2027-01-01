module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product of a code of the cell read at the pair (Section 15)

Lemma 15.17 (the product of a code of the cell as a map of the word of its realization list,
read at the pair as the product of the opened word after the base change and the copy product of the pins),
Section 15 (the passage of a code through its own word fixes its product on the range).

For a code `c` of the cell (`CellSortCode`) and a period above `2`:

* `realize_sortMul`: the realization of the scaled product of `c` on the word of its realization list is the scaled
  realization of the product of its word, between the coherences of the realization words;
* `sortMul_read`: **The pair reading**: its reading at the pair, in the coordinates of the opened
  word, is the product of the code
  at its opened word before the copy product and the base change;
* `sortRealizedMul`: the product of the realized code (`RealizedMul`), given the self-passage law of Section 15
  (`CellSortCode.SelfPassMul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.Alpha SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] [MonoidalPreadditive 𝒞]
  [MonoidalLinear ℂ 𝒞] {dg : MonoidalDagger 𝒞} {act : ActualClass dg} (Dc : ChainData dg act)

/-- **A scaled product carried along a realization and conjugated by the realization of a word equal to a list**:
the realization of the product carried along `f` followed by a coherence, at a word realized by a coherence, is the
scaled realization of the product at the realization of `f`, between the coherences of the words. -/
theorem realize_conj_tensor {X Wc : 𝒞} {T T' : List Bool} (f : X ⟶ Dc.wordObj T) (gW : Wc ⟶ Dc.wordObj T')
    (e1 : Dc.wordObj T = Wc) (e2 : Wc = Dc.wordObj T') (hT : T' = T) (hg : gW = eqToHom e2) (s : ℂ)
    (μ : X ⊗ X ⟶ X) :
    dg.adjoint ((gW ⊗ₘ gW) ≫ (Dc.appendIso T' T').inv) ≫
        ((s • ((dg.adjoint (f ≫ eqToHom e1) ⊗ₘ dg.adjoint (f ≫ eqToHom e1)) ≫ μ ≫ (f ≫ eqToHom e1))) ≫ gW) =
      eqToHom (congrArg (fun T₀ => Dc.wordObj (T₀ ++ T₀)) hT) ≫
        (s • (dg.adjoint ((f ⊗ₘ f) ≫ (Dc.appendIso T T).inv) ≫ μ ≫ f)) ≫
        eqToHom (congrArg Dc.wordObj hT.symm) := by
  subst hg
  subst hT
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, LiftDagger.adjoint_comp',
    bridge_adjoint_tensorHom, MonoidalCategory.id_tensorHom_id, Category.assoc, Linear.comp_smul]

/-- A product of matrices with a scaled first factor, given by equations of its factors. -/
theorem smul_mul_mul_of {l m n o : Type*} [Fintype m] [Fintype n] (a : ℂ) (A M : Matrix l m ℂ) (B B' : Matrix m n ℂ)
    (Cm : Matrix n o ℂ) (hM : M = a • A) (hB : B = B') : a • (A * B' * Cm) = M * B * Cm := by
  subst hM hB
  rw [Matrix.smul_mul, Matrix.smul_mul]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.RY Notation.CRY_2 Notation.CRLY Notation.RngY
  Notation.BWY Notation.YB Notation.EWY Notation.WTY Notation.ExtCY_2 Notation.WAY

/-- The copy product of the pins is the copy product of the points of the one-slot algebra. -/
theorem pinMul_eq_copyProduct : pinMul S = SymPlGH.Record.Direct.copyProduct (oneSlotPt S) := by
  ext p r
  simp only [pinMul, SymPlGH.Record.Direct.copyProduct, Matrix.of_apply, Prod.ext_iff]

variable (c : CellSortCode Y)

/-- **The realization of the scaled product of a code on the word of its realization list** is the scaled
realization of the product of its word, between the coherences of the realization words. -/
theorem realize_sortMul :
    (AlphY).realize (Y.sortMul c).hom.hom =
      eqToHom (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ T₀)) (Y.sortList_rword c)) ≫
        (c.K.a • (AlphY).realize c.mu.hom) ≫ eqToHom (congrArg (ExtCY).wordObj (Y.sortList_rword c).symm) :=
  realize_conj_tensor (ExtCY) ((AlphY).rincl c.U) ((AlphY).rincl ((RY).wire (Y.sortList c)).obj)
    (Y.sortWire_aread c) (Y.sortWire_rword c) (Y.sortList_rword c) (Y.rincl_sortWire c) _ _

/-- A multiple of an actual map by a value of a nonzero element of the field is actual. -/
theorem smul_actual_of_field {A B : EWY} {g : A ⟶ B} {a : ℂ}
    (ha : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = a)
    (hg : g ∈ (EActY).actual) : a • g ∈ (EActY).actual := by
  obtain ⟨t, ht, hta⟩ := ha
  subst hta
  exact cellExtAct_fieldSmul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw t ht hg

/-- The realization of the product of the word of a code is actual. -/
theorem realize_mu_actual : (AlphY).realize c.mu.hom ∈ (EActY).actual :=
  Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) c.K.hmu

/-- The scaled realization of the product of the word of a code is actual. -/
theorem realize_mu_smul_actual : c.K.a • (AlphY).realize c.mu.hom ∈ (EActY).actual :=
  Y.smul_actual_of_field c.K.a_field (Y.realize_mu_actual c)

/-- **The reading of the scaled product of a code on the word of its realization list** is the scaled reading of the
product of its word, reindexed along the coherences of the realization words. -/
theorem cellRead_sortMul :
    (CRY) ((AlphY).realize (Y.sortMul c).hom.hom) =
      (c.K.a • (CRY) ((AlphY).realize c.mu.hom)).submatrix
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z)
          (congrArg (ExtCY).wordObj (Y.sortList_rword c).symm)).symm))
        (Prod.map id (cast (congrArg (fun Z : EWY => WTY Z)
          (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ T₀)) (Y.sortList_rword c))))) := by
  have h := (congrArg (CRY) (Y.realize_sortMul c)).trans (Y.cellRead_eqToHom_conj' _ _ _)
  have hs := cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (Y.realize_mu_actual c) (Y.realize_mu_smul_actual c)
  exact h.trans (congrArg (fun N => Matrix.submatrix N _ _) hs)

/-- Concatenated coordinates of equal lists with heterogeneously equal coordinates are heterogeneously equal. -/
theorem wireAppend_self_heq {l₁ l₂ : List Bool} (hl : l₁ = l₂) (x₁ z₁ : WTY ((ExtCY).wordObj l₁))
    (x₂ z₂ : WTY ((ExtCY).wordObj l₂)) (hx : HEq x₁ x₂) (hz : HEq z₁ z₂) :
    HEq ((WAY l₁ l₁).symm (x₁, z₁)) ((WAY l₂ l₂).symm (x₂, z₂)) := by
  subst hl
  rw [eq_of_heq hx, eq_of_heq hz]

/-- **The product of a code of the cell read at the pair** (Lemma 15.17), before the copy product and the base
change: the scaled product of the code on the word of its realization list reads, in the coordinates of the opened
word and of the pairs of coordinates of the two factors, as the scaled reading `r̂ μ` of the product. -/
theorem sortMul_read (hper : 2 < period) :
    ((RY).read (Y.sortMul c)).submatrix
        (Prod.map id (wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)).symm)
        (Prod.map id (((RY).tensorEquiv ((RY).wire (Y.sortList c)) ((RY).wire (Y.sortList c))).trans
          ((wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)).prodCongr
            (wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)))).symm) =
      c.K.a • c.K.rhatMul := by
  ext ⟨p, w⟩ ⟨p', w₁, w₂⟩
  have h := congrFun (congrFun (Y.cellRead_sortMul c) (cellPairEquiv Y p, (Y.sortCoords c).symm w))
    (cellPairEquiv Y p', ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
      ((AlphY).rword ((RY).wire (Y.sortList c)).obj)).symm ((Y.sortCoords c).symm w₁, (Y.sortCoords c).symm w₂))
  have hr : cast (congrArg (fun Z : EWY => WTY Z)
        (congrArg (ExtCY).wordObj (Y.sortList_rword c).symm)).symm ((Y.sortCoords c).symm w) =
      cellKeptEquiv Y c.U w :=
    eq_of_heq ((cast_heq _ _).trans (Y.sortCoords_heq' c w))
  have hc : cast (congrArg (fun Z : EWY => WTY Z)
        (congrArg (fun T₀ => (ExtCY).wordObj (T₀ ++ T₀)) (Y.sortList_rword c)))
        (((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
          ((AlphY).rword ((RY).wire (Y.sortList c)).obj)).symm ((Y.sortCoords c).symm w₁, (Y.sortCoords c).symm w₂)) =
      ((WAY) (Y.sortList c) (Y.sortList c)).symm (cellKeptEquiv Y c.U w₁, cellKeptEquiv Y c.U w₂) :=
    eq_of_heq ((cast_heq _ _).trans (Y.wireAppend_self_heq (Y.sortList_rword c) _ _ _ _
      (Y.sortCoords_heq' c w₁) (Y.sortCoords_heq' c w₂)))
  refine h.trans ?_
  exact congrArg₂ (c.K.a • (CRY) ((AlphY).realize c.mu.hom)) (Prod.ext rfl hr) (Prod.ext rfl hc)

/-- **The pair reading at the opened word**: the product of the code at its opened word is the
reading of its scaled product on
the word of its realization list after the copy product of the pins and the base change. -/
theorem sortMul_mulW (hper : 2 < period) :
    (Y.sortOpened c hper).mulW =
      ((RY).read (Y.sortMul c)).submatrix
          (Prod.map id (wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)).symm)
          (Prod.map id (((RY).tensorEquiv ((RY).wire (Y.sortList c)) ((RY).wire (Y.sortList c))).trans
            ((wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)).prodCongr
              (wireWordCoords (RY) (Y.sortList c) (Y.sortOpened_word c hper)))).symm) *
        (pinMul S ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Y.sortOpened c hper).word ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Y.sortOpened c hper).word)
            (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Y.sortOpened c hper).word ×
              WordIdx (fun _ : Fin (Charged.dLetters period) => q) (Y.sortOpened c hper).word) ℂ)) *
        baseChange S (Y.sortOpened c hper).word (Y.sortOpened c hper).word :=
  smul_mul_mul_of c.K.a c.K.rhatMul _ _ _ _ (Y.sortMul_read c hper) (congrArg (· ⊗ₖ _) pinMul_eq_copyProduct)

/-- The scaled product of a code on the word of its realization list is actual. -/
theorem sortMul_actual : (Y.sortMul c).hom.hom ∈ (EActY).actual := by
  have hι := Y.sortIota_actual c
  exact Y.smul_actual_of_field c.K.a_field
    ((EActY).comp_mem (Alpha.actual_tensorHom (EActY) ((EActY).adjoint_mem hι) ((EActY).adjoint_mem hι))
      ((EActY).comp_mem c.K.hmu hι))

/-- **The product of a code of the cell realized on the word of its realization list** (for Lemma 15.17), at
a period above `2`, given the self-passage law: the scaled product carried to the word of the list, read at the pair
as the product of the code at its opened word (the pair reading), fixed on the range by the passage
of the code through its own
word. -/
def sortRealizedMul (hper : 2 < period) (hself : c.SelfPassMul) : RealizedMul (Y.sortRealized c hper) where
  mul := Y.sortMul c
  mul_act := Y.sortMul_actual c
  mul_read := Y.sortMul_mulW c hper
  liftComm := hself

end RNatCell

end SymPlGH.Evaluation.Odd.Record
