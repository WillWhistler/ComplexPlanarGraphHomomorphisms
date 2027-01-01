module

public import SymPlGH.Paper.Section15ConjExchRealizable
public import SymPlGH.Paper.Section15CentreCutCopiesAt
public import SymPlGH.Paper.Section15CentreReaderReal
public import SymPlGH.Paper.Section15CentreRefinement
public import SymPlGH.Paper.Section15LoopsEntryConj

/-!
# Lemma 15.66: the conjugated raw product of pairs is realizable at the centre-refined cut

The product of the second structure of piece labels `J′` is composed of the conjugate `ū` of the exchanges of the fine
strands, of the products of the strands and of the passages of Step 1. At a fine cut `c`, the raw product of pairs
with every exchange replaced by its conjugate (in the passages of the strands through the host, the host cable, and in
the middle exchange of the host product) is a map of words of the fine strands:

* `FineCut.passC`, `FineCut.hostCableC`, `FineCut.hostCable3C`, `FineCut.hostMulConjC`, `FineCut.pairMulRawC`: the
  conjugated passages, cables and products of the fine cut;
* `FineCut.cPassC`, `FineCut.cHostCableC`, `FineCut.cHostCable3C`, `FineCut.cHostMulC`, `FineCut.cPairMulRawC`: their
  carrier maps, and `FineCut.opens_pairMulRawC`: the opening;
* `FineCut.mat_cPairMulRawC`: the matrix of the conjugated raw product is the conjugate of the matrix of the raw
  product (the products and units of the strands and the reassociations are real);
* `FineCut.CentreCorner.nat_pairMulRawC`: it is realizable along the chain at every corner (Lemma 15.17(b));
* **`FineCut.pairMulRaw_conj_nat`**: every map of the fine cut opening to a carrier map with the conjugate matrix of
  the raw product of pairs is realizable at the refinement of the fine cut by the numbered centre.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL}

namespace FineCut

variable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-! ### The conjugated maps of words -/

/-- **The conjugated passage of the fine strand `p` through a word**, cabled from the opened conjugate exchanges. -/
def passC (p : Bool) (w : Word Bool) :
    (⟨.letter p⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)) ⊗ ⟨w⟩ ⟶ ⟨w⟩ ⊗ ⟨.letter p⟩ :=
  wordPass ⟨.letter p⟩ (d.fineLetterPassC c.R c.hV c.hp c.pass p) w

/-- **The conjugated cable of the host**: the two strands of the host pass the host through the conjugate exchanges. -/
def hostCableC : c.strands.hostObj ⊗ c.strands.hostObj ⟶ c.strands.hostObj ⊗ c.strands.hostObj :=
  (α_ (⟨.letter true⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)) ⟨.letter false⟩
      c.strands.hostObj).hom ≫ ((⟨.letter true⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)) ◁
      passC c false SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
    (α_ (⟨.letter true⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)) c.strands.hostObj
      ⟨.letter false⟩).inv ≫
    (passC c true SymPlGH.Evaluation.Odd.Fine.FineCut.hw ▷
      (⟨.letter false⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))) ≫
    (α_ c.strands.hostObj (⟨.letter true⟩ : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass))
      ⟨.letter false⟩).hom

/-- **The conjugated threefold cable of the host.** -/
def hostCable3C : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ c.strands.hostObj ⟶
    c.strands.hostObj ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) :=
  (α_ c.strands.hostObj c.strands.hostObj c.strands.hostObj).hom ≫ (c.strands.hostObj ◁ hostCableC c) ≫
    (α_ c.strands.hostObj c.strands.hostObj c.strands.hostObj).inv ≫ (hostCableC c ▷ c.strands.hostObj) ≫
    (α_ c.strands.hostObj c.strands.hostObj c.strands.hostObj).hom

/-- **The conjugate exchange `τ̄` of the two strands of the fine cut.** -/
def tauC : c.strands.KL.A.obj ⊗ c.strands.KR.A.obj ⟶ c.strands.KR.A.obj ⊗ c.strands.KL.A.obj :=
  d.openedExchC c.R c.hV c.hp c.pass false true

/-- **The conjugated product of the host**: the middle exchange through the conjugate exchange of the two strands,
then the products of the strands. -/
def hostMulConjC : c.strands.hostObj ⊗ c.strands.hostObj ⟶ c.strands.hostObj :=
  SymPlGH.Evaluation.Odd.Fine.twist c.strands.KR.A.obj c.strands.KL.A.obj (tauC c) ≫
    (c.strands.KR.A.mul ⊗ₘ c.strands.KL.A.mul)

/-- **The conjugated raw product of pairs**: the raw product of the comparison code with every exchange of the fine
strands replaced by its conjugate. -/
def pairMulRawC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
    c.strands.hostObj ⊗ c.strands.hostObj :=
  (α_ (c.strands.hostObj ⊗ c.strands.hostObj) c.strands.hostObj c.strands.hostObj).inv ≫
    (hostCable3C c ▷ c.strands.hostObj) ≫
    (α_ c.strands.hostObj (c.strands.hostObj ⊗ c.strands.hostObj) c.strands.hostObj).hom ≫
    (c.strands.hostObj ◁ (α_ c.strands.hostObj c.strands.hostObj c.strands.hostObj).hom) ≫
    (α_ c.strands.hostObj c.strands.hostObj (c.strands.hostObj ⊗ c.strands.hostObj)).inv ≫
    (hostMulConjC c ⊗ₘ hostMulConjC c)

/-! ### The carrier maps and the openings -/

/-- The conjugated passage of a fine strand through the carrier of a word. -/
def cPassC (p : Bool) (w : Word Bool) : c.cw (.letter p) ⊗ c.cw w ⟶ c.cw w ⊗ c.cw (.letter p) :=
  cWordPass d.strandCarrier c.pass (.letter p) (fun l => c.cExchC p l) w

/-- The conjugated host cable on the carriers. -/
def cHostCableC : c.cHost ⊗ c.cHost ⟶ c.cHost ⊗ c.cHost :=
  (α_ (c.cw (.letter true)) (c.cw (.letter false)) c.cHost).hom ≫
    (c.cw (.letter true) ◁ cPassC c false SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
    (α_ (c.cw (.letter true)) c.cHost (c.cw (.letter false))).inv ≫
    (cPassC c true SymPlGH.Evaluation.Odd.Fine.FineCut.hw ▷ c.cw (.letter false)) ≫
    (α_ c.cHost (c.cw (.letter true)) (c.cw (.letter false))).hom

/-- The conjugated threefold host cable on the carriers. -/
def cHostCable3C : (c.cHost ⊗ c.cHost) ⊗ c.cHost ⟶ c.cHost ⊗ (c.cHost ⊗ c.cHost) :=
  (α_ c.cHost c.cHost c.cHost).hom ≫ (c.cHost ◁ cHostCableC c) ≫ (α_ c.cHost c.cHost c.cHost).inv ≫
    (cHostCableC c ▷ c.cHost) ≫ (α_ c.cHost c.cHost c.cHost).hom

/-- The conjugated host product on the carriers. -/
def cHostMulC : c.cHost ⊗ c.cHost ⟶ c.cHost :=
  SymPlGH.Evaluation.Odd.Fine.twist (c.cw (.letter true)) (c.cw (.letter false)) (c.cExchC false true) ≫ (c.cMul true ⊗ₘ c.cMul false)

/-- The conjugated raw product of pairs on the carriers. -/
def cPairMulRawC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost :=
  (α_ (c.cHost ⊗ c.cHost) c.cHost c.cHost).inv ≫ (cHostCable3C c ▷ c.cHost) ≫
    (α_ c.cHost (c.cHost ⊗ c.cHost) c.cHost).hom ≫ (c.cHost ◁ (α_ c.cHost c.cHost c.cHost).hom) ≫
    (α_ c.cHost c.cHost (c.cHost ⊗ c.cHost)).inv ≫ (cHostMulC c ⊗ₘ cHostMulC c)

theorem opens_passC (p : Bool) (w : Word Bool) : c.Op (passC c p w) (cPassC c p w) :=
  Opens.wordPass (.letter p) (d.fineLetterPassC c.R c.hV c.hp c.pass p) (fun l => c.cExchC p l)
    (fun l => c.opens_exchC p l) w

theorem opens_hostCableC : c.Op (hostCableC c) (cHostCableC c) := by
  unfold hostCableC cHostCableC
  exact (Opens.associator _ _ _).comp (((opens_passC c false _).whiskerLeft _).comp
    ((Opens.associator_inv _ _ _).comp (((opens_passC c true _).whiskerRight _).comp (Opens.associator _ _ _))))

theorem opens_hostCable3C : c.Op (hostCable3C c) (cHostCable3C c) := by
  unfold hostCable3C cHostCable3C
  exact (Opens.associator _ _ _).comp (((opens_hostCableC c).whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
    (((opens_hostCableC c).whiskerRight _).comp (Opens.associator _ _ _))))

theorem opens_tauC : c.Op (tauC c) (c.cExchC false true) := c.opens_exchC false true

theorem opens_hostMulC : c.Op (hostMulConjC c) (cHostMulC c) := by
  unfold hostMulConjC cHostMulC
  have h1 := Opens.twist (A := ⟨.letter true⟩) (B := ⟨.letter false⟩) (opens_tauC c)
  have h2 := (c.opens_mul true).tensor (c.opens_mul false)
  exact h1.comp h2

/-- **The conjugated raw product of pairs opens to its carrier map.** -/
theorem opens_pairMulRawC : c.Op (pairMulRawC c) (cPairMulRawC c) := by
  unfold pairMulRawC cPairMulRawC
  exact (Opens.associator_inv _ _ _).comp (((opens_hostCable3C c).whiskerRight _).comp ((Opens.associator _ _ _).comp
    (((Opens.associator _ _ _).whiskerLeft _).comp ((Opens.associator_inv _ _ _).comp
      ((opens_hostMulC c).tensor (opens_hostMulC c))))))

/-! ### The matrix -/

theorem entryConj_permMatrixC {α β : Type} {_ : DecidableEq β} (e : α ≃ β) :
    SymPlGH.Paper.Section15Steps.entryConj (Coord.permMatrix e) = Coord.permMatrix e := by
  ext b a
  simp only [SymPlGH.Paper.Section15Steps.entryConj_apply, Coord.permMatrix]
  split_ifs <;> simp

section Mat

variable {P₀ Q₀ S₀ P₁ Q₁ : PassedCarrier c.R c.hV c.hp}

theorem matC_comp (f : P₀ ⟶ Q₀) (g : Q₀ ⟶ S₀) : PassedCarrier.mat (f ≫ g) = PassedCarrier.mat g * PassedCarrier.mat f :=
  rfl

theorem matC_whiskerLeft (f : Q₀ ⟶ S₀) :
    PassedCarrier.mat (P₀ ◁ f) = (1 : Matrix P₀.Y P₀.Y ℂ) ⊗ₖ PassedCarrier.mat f := rfl

theorem matC_whiskerRight (f : P₀ ⟶ Q₀) :
    PassedCarrier.mat (f ▷ S₀) = PassedCarrier.mat f ⊗ₖ (1 : Matrix S₀.Y S₀.Y ℂ) := rfl

theorem matC_tensorHom (f : P₀ ⟶ Q₀) (g : P₁ ⟶ Q₁) :
    PassedCarrier.mat (f ⊗ₘ g) = PassedCarrier.mat f ⊗ₖ PassedCarrier.mat g := rfl

theorem matC_id : PassedCarrier.mat (𝟙 P₀) = 1 := rfl

theorem matC_assoc_hom : PassedCarrier.mat (α_ P₀ Q₀ S₀).hom = Coord.permMatrix (Equiv.prodAssoc P₀.Y Q₀.Y S₀.Y) :=
  rfl

theorem matC_assoc_inv :
    PassedCarrier.mat (α_ P₀ Q₀ S₀).inv = Coord.permMatrix (Equiv.prodAssoc P₀.Y Q₀.Y S₀.Y).symm := rfl

theorem ecC_mul {m n o : Type} {_ : Fintype n} (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    SymPlGH.Paper.Section15Steps.entryConj (A * B) =
      SymPlGH.Paper.Section15Steps.entryConj A * SymPlGH.Paper.Section15Steps.entryConj B := by
  ext i j
  simp only [SymPlGH.Paper.Section15Steps.entryConj_apply, Matrix.mul_apply, star_sum, star_mul']

theorem ecC_kron {m n m' n' : Type} (A : Matrix m n ℂ) (B : Matrix m' n' ℂ) :
    SymPlGH.Paper.Section15Steps.entryConj (A ⊗ₖ B) =
      SymPlGH.Paper.Section15Steps.entryConj A ⊗ₖ SymPlGH.Paper.Section15Steps.entryConj B := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [SymPlGH.Paper.Section15Steps.entryConj_apply, Matrix.kroneckerMap_apply, star_mul']

theorem ecC_kronMap {m n m' n' : Type} (A : Matrix m n ℂ) (B : Matrix m' n' ℂ) :
    SymPlGH.Paper.Section15Steps.entryConj (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A B) =
      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (SymPlGH.Paper.Section15Steps.entryConj A)
        (SymPlGH.Paper.Section15Steps.entryConj B) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [SymPlGH.Paper.Section15Steps.entryConj_apply, Matrix.kroneckerMap_apply, star_mul']

theorem ecC_one {m : Type} {_ : DecidableEq m} :
    SymPlGH.Paper.Section15Steps.entryConj (1 : Matrix m m ℂ) = 1 := by
  ext i j
  simp only [SymPlGH.Paper.Section15Steps.entryConj_apply, Matrix.one_apply]
  split_ifs <;> simp

open SymPlGH.Paper.Section15Steps

section Generic

variable {A₀ B₀ H₀ : PassedCarrier c.R c.hV c.hp}

theorem mat_cablePass'_conj (a a' : A₀ ⊗ B₀ ⟶ B₀ ⊗ A₀) (b b' : A₀ ⊗ H₀ ⟶ H₀ ⊗ A₀)
    (ha : PassedCarrier.mat a' = entryConj (PassedCarrier.mat a))
    (hb : PassedCarrier.mat b' = entryConj (PassedCarrier.mat b)) :
    PassedCarrier.mat (cablePass' a' b') = entryConj (PassedCarrier.mat (cablePass' a b)) := by
  simp only [cablePass', matC_comp, matC_whiskerLeft, matC_whiskerRight, matC_assoc_hom, matC_assoc_inv, ha, hb,
    ecC_mul, ecC_kron, ecC_kronMap, entryConj_permMatrixC, ecC_one]
  repeat (first | erw [ecC_kronMap] | erw [ecC_mul] | erw [entryConj_permMatrixC] | erw [ecC_one])

theorem mat_cable_conj (f f' : B₀ ⊗ H₀ ⟶ H₀ ⊗ B₀) (g g' : A₀ ⊗ H₀ ⟶ H₀ ⊗ A₀)
    (hf : PassedCarrier.mat f' = entryConj (PassedCarrier.mat f))
    (hg : PassedCarrier.mat g' = entryConj (PassedCarrier.mat g)) :
    PassedCarrier.mat ((α_ A₀ B₀ H₀).hom ≫ (A₀ ◁ f') ≫ (α_ A₀ H₀ B₀).inv ≫ (g' ▷ B₀) ≫ (α_ H₀ A₀ B₀).hom) =
      entryConj (PassedCarrier.mat ((α_ A₀ B₀ H₀).hom ≫ (A₀ ◁ f) ≫ (α_ A₀ H₀ B₀).inv ≫ (g ▷ B₀) ≫
        (α_ H₀ A₀ B₀).hom)) := by
  simp only [matC_comp, matC_whiskerLeft, matC_whiskerRight, matC_assoc_hom, matC_assoc_inv, hf, hg,
    ecC_mul, ecC_kron, ecC_kronMap, entryConj_permMatrixC, ecC_one]
  repeat (first | erw [ecC_kronMap] | erw [ecC_mul] | erw [entryConj_permMatrixC] | erw [ecC_one])

theorem mat_twistMul_conj {X₀ Y₀ : PassedCarrier c.R c.hV c.hp} (φ φ' : X₀ ⊗ Y₀ ⟶ Y₀ ⊗ X₀)
    (m₁ : A₀ ⊗ Y₀ ⟶ A₀) (m₂ : X₀ ⊗ B₀ ⟶ B₀)
    (hφ : PassedCarrier.mat φ' = entryConj (PassedCarrier.mat φ))
    (h₁ : entryConj (PassedCarrier.mat m₁) = PassedCarrier.mat m₁)
    (h₂ : entryConj (PassedCarrier.mat m₂) = PassedCarrier.mat m₂) :
    PassedCarrier.mat (SymPlGH.Evaluation.Odd.Fine.twist A₀ B₀ φ' ≫ (m₁ ⊗ₘ m₂)) =
      entryConj (PassedCarrier.mat (SymPlGH.Evaluation.Odd.Fine.twist A₀ B₀ φ ≫ (m₁ ⊗ₘ m₂))) := by
  simp only [SymPlGH.Evaluation.Odd.Fine.twist, matC_comp, matC_tensorHom, matC_id, matC_assoc_hom,
    matC_assoc_inv, hφ, ecC_mul, ecC_kron, ecC_kronMap, entryConj_permMatrixC, ecC_one, h₁, h₂]
  repeat (first | erw [ecC_kronMap] | erw [ecC_mul] | erw [entryConj_permMatrixC] | erw [ecC_one] | erw [h₁] |
    erw [h₂])

theorem mat_pairMul_conj (k k' : (H₀ ⊗ H₀) ⊗ H₀ ⟶ H₀ ⊗ (H₀ ⊗ H₀)) (m m' : H₀ ⊗ H₀ ⟶ H₀)
    (hk : PassedCarrier.mat k' = entryConj (PassedCarrier.mat k))
    (hm : PassedCarrier.mat m' = entryConj (PassedCarrier.mat m)) :
    PassedCarrier.mat ((α_ (H₀ ⊗ H₀) H₀ H₀).inv ≫ (k' ▷ H₀) ≫ (α_ H₀ (H₀ ⊗ H₀) H₀).hom ≫
        (H₀ ◁ (α_ H₀ H₀ H₀).hom) ≫ (α_ H₀ H₀ (H₀ ⊗ H₀)).inv ≫ (m' ⊗ₘ m')) =
      entryConj (PassedCarrier.mat ((α_ (H₀ ⊗ H₀) H₀ H₀).inv ≫ (k ▷ H₀) ≫ (α_ H₀ (H₀ ⊗ H₀) H₀).hom ≫
        (H₀ ◁ (α_ H₀ H₀ H₀).hom) ≫ (α_ H₀ H₀ (H₀ ⊗ H₀)).inv ≫ (m ⊗ₘ m))) := by
  simp only [matC_comp, matC_tensorHom, matC_whiskerLeft, matC_whiskerRight, matC_assoc_hom, matC_assoc_inv,
    hk, hm, ecC_mul, ecC_kron, ecC_kronMap, entryConj_permMatrixC, ecC_one]
  repeat (first | erw [ecC_kronMap] | erw [ecC_mul] | erw [entryConj_permMatrixC] | erw [ecC_one])

end Generic

theorem mat_cPassC_hw (p : Bool) :
    PassedCarrier.mat (cPassC c p SymPlGH.Evaluation.Odd.Fine.FineCut.hw) =
      entryConj (PassedCarrier.mat (c.cPass p SymPlGH.Evaluation.Odd.Fine.FineCut.hw)) :=
  mat_cablePass'_conj c (c.cExch p true) (c.cExchC p true) (c.cExch p false) (c.cExchC p false) rfl rfl

theorem mat_cHostCableC :
    PassedCarrier.mat (cHostCableC c) = entryConj (PassedCarrier.mat c.cHostCable) :=
  mat_cable_conj c (c.cPass false SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
    (cPassC c false SymPlGH.Evaluation.Odd.Fine.FineCut.hw) (c.cPass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw)
    (cPassC c true SymPlGH.Evaluation.Odd.Fine.FineCut.hw) (mat_cPassC_hw c false) (mat_cPassC_hw c true)

theorem mat_cHostCable3C :
    PassedCarrier.mat (cHostCable3C c) = entryConj (PassedCarrier.mat c.cHostCable3) :=
  mat_cable_conj c c.cHostCable (cHostCableC c) c.cHostCable (cHostCableC c) (mat_cHostCableC c) (mat_cHostCableC c)

theorem mat_cHostMulC :
    PassedCarrier.mat (cHostMulC c) = entryConj (PassedCarrier.mat c.cHostMul) :=
  mat_twistMul_conj c (c.cExch false true) (c.cExchC false true) (c.cMul true) (c.cMul false) rfl
    coordinateCopy_adj_map_conj coordinateCopy_adj_map_conj

/-- **The matrix of the conjugated raw product of pairs is the conjugate of the matrix of the raw product.** -/
theorem mat_cPairMulRawC :
    PassedCarrier.mat (cPairMulRawC c) = entryConj (PassedCarrier.mat c.cPairMulRaw) :=
  mat_pairMul_conj c c.cHostCable3 (cHostCable3C c) c.cHostMul (cHostMulC c) (mat_cHostCable3C c) (mat_cHostMulC c)

end Mat

end FineCut

namespace FineCut.CentreCorner

variable {c : SymPlGH.Evaluation.Odd.Fine.FineCut d} (K : FineCut.CentreCorner c)

/-- The conjugated passage of a fine strand through every word is realizable along the chain. -/
theorem nat_passC (p : Bool) (w : Word Bool) : K.bridge.Nat (FineCut.passC c p w) :=
  K.bridge.nat_wordPass _ _ (fun l => K.nat_exchC p l) w

theorem nat_hostCableC : K.bridge.Nat (FineCut.hostCableC c) :=
  K.bridge.nat_comp (K.bridge.nat_assoc _ _ _) (K.bridge.nat_comp (K.bridge.nat_whiskerLeft _ (K.nat_passC false _))
    (K.bridge.nat_comp (K.bridge.nat_assoc_inv _ _ _) (K.bridge.nat_comp
      (K.bridge.nat_whiskerRight _ (K.nat_passC true _)) (K.bridge.nat_assoc _ _ _))))

theorem nat_hostCable3C : K.bridge.Nat (FineCut.hostCable3C c) :=
  K.bridge.nat_comp (K.bridge.nat_assoc _ _ _) (K.bridge.nat_comp (K.bridge.nat_whiskerLeft _ K.nat_hostCableC)
    (K.bridge.nat_comp (K.bridge.nat_assoc_inv _ _ _) (K.bridge.nat_comp
      (K.bridge.nat_whiskerRight _ K.nat_hostCableC) (K.bridge.nat_assoc _ _ _))))

theorem nat_tauC : K.bridge.Nat (FineCut.tauC c) :=
  ⟨fun p' => by
    have h := d.fine_braid_letterC c.R c.hV c.hp c.pass p' false true
    rw [← c.crossings_Xs p'] at h
    exact h,
    extNat_of_opens K (FineCut.opens_tauC c) (K.exchC_passNatural false true)⟩

theorem nat_hostMulC : K.bridge.Nat (FineCut.hostMulConjC c) :=
  K.bridge.nat_comp (nat_twist K.bridge _ _ K.nat_tauC)
    (K.bridge.nat_tensorHom (K.realizable (FineCut.readersRealizable K)).mulR
      (K.realizable (FineCut.readersRealizable K)).mulL)

/-- **The conjugated raw product of pairs is realizable along the chain** into the centre-refined reference. -/
theorem nat_pairMulRawC : K.bridge.Nat (FineCut.pairMulRawC c) :=
  K.bridge.nat_comp (K.bridge.nat_assoc_inv _ _ _) (K.bridge.nat_comp (K.bridge.nat_whiskerRight _ K.nat_hostCable3C)
    (K.bridge.nat_comp (K.bridge.nat_assoc _ _ _) (K.bridge.nat_comp
      (K.bridge.nat_whiskerLeft _ (K.bridge.nat_assoc _ _ _))
      (K.bridge.nat_comp (K.bridge.nat_assoc_inv _ _ _) (K.bridge.nat_tensorHom K.nat_hostMulC K.nat_hostMulC)))))

end FineCut.CentreCorner

namespace FineCut

variable (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

set_option quotPrecheck false

set_option hygiene false in
local notation "RI" => (FineCut.centreCornerAt c).refinement
  ((FineCut.centreCornerAt c).realizable (FineCut.readersRealizable _))

/-- **The conjugated raw product of pairs is realizable at the refined cut** (Lemma 15.66): at every fine cut `c`,
refined by the numbered centre, every map `mC` of the fine cut opening to a carrier map with the conjugate matrix of
the raw product of pairs is realizable. -/
theorem pairMulRaw_conj_nat
    (mC : (c.strands.hostObj ⊗ c.strands.hostObj) ⊗ (c.strands.hostObj ⊗ c.strands.hostObj) ⟶
      c.strands.hostObj ⊗ c.strands.hostObj)
    (gC : (c.cHost ⊗ c.cHost) ⊗ (c.cHost ⊗ c.cHost) ⟶ c.cHost ⊗ c.cHost)
    (hgC : PassedCarrier.mat gC = SymPlGH.Paper.Section15Steps.entryConj (PassedCarrier.mat c.cPairMulRaw))
    (hopen : c.Op mC gC) : (RI).B.Nat mC := by
  have hg : gC = cPairMulRawC c := PassedCarrier.hom_ext (hgC.trans (mat_cPairMulRawC c).symm)
  subst hg
  have e := hopen.trans (opens_pairMulRawC c).symm
  have hm : BalObj.hom mC = BalObj.hom (pairMulRawC c) := (Iso.cancel_iso_hom_right _ _ _).mp e
  change mC = pairMulRawC c at hm
  subst hm
  exact (FineCut.centreCornerAt c).nat_pairMulRawC

end FineCut

end SymPlGH.Paper.Section15
