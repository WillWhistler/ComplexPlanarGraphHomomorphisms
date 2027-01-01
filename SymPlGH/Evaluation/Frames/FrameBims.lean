module

public import SymPlGH.Evaluation.Frames.FramePassage
public import SymPlGH.Evaluation.Frames.WordImage
public import SymPlGH.Evaluation.Frames.PassageBraid
public import SymPlGH.Evaluation.Odd.Fine.BimMatTensor
public import SymPlGH.Evaluation.Odd.Fine.OpenedCoherence
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence

/-!
# The words as bimodules over the whole realized frame

Lemma 13.19, Lemma 13.25
(the tensor rule of opened maps).

At the whole reference (the corner `V = 1`) every map of openings is a bimodule matrix on `K ⊗ Y`
(`OpenedCarrierData.isBimMat_mat`) and is its own compression (`cmpHom_mat`). The passage of the realized
frame is natural for every map `f` of words that passes the code, `c (K ⊗ f) = (f ⊗ 1) c (K ⊗ 1)` on the
crossing of the pair (`framePass_natRight_of_code`): the frame word is a word of pairs, the crossing of a word
of pairs is the product of the crossings of its letters (reverse hexagon), so its blocks on the code range
are the products of the blocks of the letters (`crossBlock_hex`) and intertwine `f` letter by letter
(`crossBlock_codeWord`), and the coordinates of the frame lie in the code range. The generated maps of the
base pass the code (`passesCode_of_mem`, `framePass_natRight`). The words, opened at
the whole realized frame (`frameCarrier`), with the opened tensor comparisons and the opened seed of
the empty word, form bimodules attached to the words (`frameBims`). Conjugated by the comparisons:
* the right whiskering of a map `g` is `g ⊗ 1` (`frameBims_rtensor`), the left whiskering is `g`
  carried past the word by the passage of the frame (`frameBims_ltensor`);
* the associator and the unitors are the openings `1 ⊗ a`, `1 ⊗ l`, `1 ⊗ r` of the reassociation
  and of the unit insertions of the coordinates (`frameBims_assoc`, `frameBims_leftUnitor`,
  `frameBims_rightUnitor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Whole

variable {r : ℕ} {m : Matrix (Fin r) (Fin r × Fin r) ℂ} {η : Matrix (Fin r) Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ ⬝ a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) (1 : Matrix (Fin r) (Fin r) ℂ)}
  {hp : (1 : Matrix (Fin r) (Fin r) ℂ) * (1 : Matrix (Fin r) (Fin r) ℂ)ᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

/-- At the whole reference the coordinates of the openings are the identity. -/
theorem W_whole (D : OpenedCarrierData laws std hV hp) : D.W = 1 := by
  unfold W
  exact one_kronecker_one

/-- A corner element viewed in the whole regular algebra has the same underlying matrix. -/
theorem pre_whole (x : cornerAlg hV) :
    ((Supported.pre x : regularAlg m laws) : Matrix (Fin r) (Fin r) ℂ) =
      (x : Matrix (Fin r) (Fin r) ℂ) := by
  have h := Supported.pre_spec (hV := hV) x
  rw [cornerHom_apply, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
  exact h

variable (hV) in
/-- An element of the reference as an element of the whole corner. -/
def wholeElt {T : Matrix (Fin r) (Fin r) ℂ} (hT : T ∈ regularAlg m laws) : cornerAlg hV :=
  ⟨T, (mem_cornerAlg hV).2 ⟨T, hT, by rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩⟩

/-- The matrix of a map of openings, on the coordinates `K ⊗ Y`. -/
abbrev wmat {D₁ D₂ : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₂.letter) :
    Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ :=
  BimCat.mat φ

/-- **At the whole reference every map of openings is a bimodule matrix.** -/
theorem isBimMat_mat {D₁ D₂ : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₂.letter) :
    IsBimMat D₁ D₂ (wmat φ) := by
  refine ⟨fun A hA => ?_, fun T hT => ?_⟩
  · have h := φ.left_comm (wholeElt hV hA)
    rw [letter_left, letter_left, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, pre_whole] at h
    exact h
  · have h := φ.right_comm (op (wholeElt hV hT))
    rw [letter_right, letter_right, unop_op, pre_whole] at h
    simp only [rightW, W_whole, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h

/-- **At the whole reference every map of openings is its own compression.** -/
theorem cmpHom_mat {D₁ D₂ : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₂.letter) :
    cmpHom (wmat φ) (isBimMat_mat φ) = φ := by
  apply BimCat.mat_injective
  rw [mat_cmpHom, W_whole, W_whole, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end OpenedCarrierData

end Whole

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Frames.CodeOpeningCoordinates

open CategoryTheory MonoidalCategory Matrix SymPlGH.Decision.Spaces OrderedCoordinateMatrix
  SymPlGH.CopyPartition SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Chains
open scoped Matrix Kronecker

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section Coherence

variable {Y Y' Y'' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  [Fintype Y''] [DecidableEq Y'']

/-- The adjoint of the carrier associator matrix is the matrix of the product associativity
    equivalence. -/
theorem assocMat_adj_eq :
    (CodeFamily.Carrier.assocMat Y Y' Y'')ᴴ = ofEquiv (Equiv.prodAssoc Y Y' Y'') := by
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp only [conjTranspose_apply, CodeFamily.Carrier.assocMat, of_apply, ofEquiv_apply,
    Equiv.prodAssoc_apply, Prod.mk.injEq]
  by_cases h : a' = a ∧ b' = b ∧ c' = c
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  · have h' : ¬(a = a' ∧ b = b' ∧ c = c') := fun ⟨e1, e2, e3⟩ => h ⟨e1.symm, e2.symm, e3.symm⟩
    simp [h, h']

/-- The carrier left unitor matrix is the matrix of the equivalence `Unit × Y ≃ Y`. -/
theorem leftUnitorMat_eq :
    CodeFamily.Carrier.leftUnitorMat Y = ofEquiv (Equiv.uniqueProd Y Unit) := by
  ext y ⟨⟨⟩, y'⟩
  by_cases h : y = y'
  · subst h
    simp [CodeFamily.Carrier.leftUnitorMat, ofEquiv_apply]
  · simp [CodeFamily.Carrier.leftUnitorMat, ofEquiv_apply, h, Ne.symm h]

/-- The carrier right unitor matrix is the matrix of `Y × Unit ≃ Y`. -/
theorem rightUnitorMat_eq :
    CodeFamily.Carrier.rightUnitorMat Y = ofEquiv (Equiv.prodUnique Y Unit) := by
  ext y ⟨y', ⟨⟩⟩
  by_cases h : y = y'
  · subst h
    simp [CodeFamily.Carrier.rightUnitorMat, ofEquiv_apply]
  · simp [CodeFamily.Carrier.rightUnitorMat, ofEquiv_apply, h, Ne.symm h]

end Coherence

/-! ### Blocks of crossings on the code range -/

section CrossBlocks

variable {P P₁ P₂ T T' T'' : Type} [Fintype P] [DecidableEq P] [Fintype P₁] [DecidableEq P₁]
  [Fintype P₂] [DecidableEq P₂] [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T']
  [Fintype T''] [DecidableEq T'']

/-- The block of a matrix `T × P → P × T'` at a pair of indices of `P`. -/
def crossBlock (M : Matrix (T × P) (P × T') ℂ) (p p₀ : P) : Matrix T T' ℂ := fun z y => M (z, p) (p₀, y)

/-- The cross blocks of `M * (1 ⊗ₖ f)` are the cross blocks of `M` followed by `f`. -/
theorem crossBlock_mul_one_kron (M : Matrix (T × P) (P × T') ℂ) (f : Matrix T' T'' ℂ) (p p₀ : P) :
    crossBlock (M ⬝ ((1 : Matrix P P ℂ) ⊗ₖ f)) p p₀ = crossBlock M p p₀ ⬝ f := by
  ext z y
  simp [crossBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- The cross blocks of `(f ⊗ₖ 1) * M` are `f` times the cross blocks of `M`. -/
theorem crossBlock_kron_one_mul (f : Matrix T T'' ℂ) (M : Matrix (T'' × P) (P × T') ℂ) (p p₀ : P) :
    crossBlock ((f ⊗ₖ (1 : Matrix P P ℂ)) ⬝ M) p p₀ = f ⬝ crossBlock M p p₀ := by
  ext z y
  simp [crossBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- Matrices with the same cross blocks are equal. -/
theorem eq_of_crossBlock {M M' : Matrix (T × P) (P × T') ℂ}
    (h : ∀ p p₀, crossBlock M p p₀ = crossBlock M' p p₀) : M = M' := by
  ext ⟨z, p⟩ ⟨p₀, y⟩
  exact congrFun (congrFun (h p p₀) z) y

/-- The entries of the cross blocks of a passage `c` composed with `C ⊗ₖ 1` are `∑ p', c (u, p)
    (p', v) * C p' p₀`. -/
theorem crossBlock_code_apply (c : Matrix (T × P) (P × T) ℂ) (C : Matrix P P ℂ) (p p₀ : P) (u v : T) :
    crossBlock (c ⬝ (C ⊗ₖ (1 : Matrix T T ℂ))) p p₀ u v = ∑ p', c (u, p) (p', v) * C p' p₀ := by
  simp [crossBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

/-- **The blocks of the crossing of a product of two words on a product range are the products of the blocks**
of the crossings of the two words (reverse hexagon). -/
theorem crossBlock_hex (c₁ : Matrix (T × P₁) (P₁ × T) ℂ) (c₂ : Matrix (T × P₂) (P₂ × T) ℂ)
    (c : Matrix (T × (P₁ × P₂)) ((P₁ × P₂) × T) ℂ)
    (hex : ∀ z x x₀ y y₀ z₀, c (z, (x, y)) ((x₀, y₀), z₀) = ∑ w, c₁ (z, x) (x₀, w) * c₂ (w, y) (y₀, z₀))
    (C₁ : Matrix P₁ P₁ ℂ) (C₂ : Matrix P₂ P₂ ℂ) (x x₀ : P₁) (y y₀ : P₂) :
    crossBlock (c ⬝ ((C₁ ⊗ₖ C₂) ⊗ₖ (1 : Matrix T T ℂ))) (x, y) (x₀, y₀) =
      crossBlock (c₁ ⬝ (C₁ ⊗ₖ (1 : Matrix T T ℂ))) x x₀ ⬝ crossBlock (c₂ ⬝ (C₂ ⊗ₖ (1 : Matrix T T ℂ))) y y₀ := by
  ext z z₀
  rw [crossBlock_code_apply, Matrix.mul_apply]
  simp only [crossBlock_code_apply, Fintype.sum_prod_type, hex, Matrix.kroneckerMap_apply, Finset.sum_mul,
    Finset.mul_sum]
  calc _ = ∑ x₁ : P₁, ∑ w : T, ∑ x₂ : P₂, c₁ (z, x) (x₁, w) * c₂ (w, y) (x₂, z₀) * (C₁ x₁ x₀ * C₂ x₂ y₀) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w : T, ∑ x₁ : P₁, ∑ x₂ : P₂, c₁ (z, x) (x₁, w) * c₂ (w, y) (x₂, z₀) * (C₁ x₁ x₀ * C₂ x₂ y₀) :=
        Finset.sum_comm
    _ = ∑ w : T, ∑ x₂ : P₂, ∑ x₁ : P₁, c₁ (z, x) (x₁, w) * c₂ (w, y) (x₂, z₀) * (C₁ x₁ x₀ * C₂ x₂ y₀) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        ring

end CrossBlocks

namespace CopyCoordinates

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : CodeOpeningInput Φ.passage}
  (B : CopyCoordinates Kin) {k : ℕ} {x₀ : Fin k} (D : PhysicalRule Kin k x₀) (m : ℕ)
  (hD : D.IsLinear)

local notation "J[" w "]" => Word.Index F₁.dim w
local notation "W[" m "]" => (Word.tensor (Word.letter true) (frameLetters m) : Word Bool)
local notation "Xf" => physWord W[m]
local notation "N" => B.frameDim D m

/-- The passage of the realized frame through the empty word is the identity. -/
theorem framePass_empty :
    B.framePass D m .empty = ofEquiv (Equiv.prodComm (Fin N) Unit) := by
  have hc : Φ.passage.c Xf .empty = ofEquiv (Equiv.prodComm J[Xf] Unit) := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩
    rw [Φ.passage.c_empty_right Xf a b, ofEquiv_apply]
    by_cases h : a = b
    · subst h
      simp
    · simp [h]
  have e1 : ofEquiv (Equiv.prodComm J[Xf] Unit) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((1 : Matrix Unit Unit ℂ) ⊗ₖ B.frameIota D m) ⬝ ofEquiv (Equiv.prodComm (Fin N) Unit) := by
    rw [ofEquiv_mul, mul_ofEquiv]
    ext ⟨⟨⟩, a⟩ ⟨v, ⟨⟩⟩
    simp [kroneckerMap_apply]
  unfold framePass
  rw [hc, Matrix.mul_assoc, e1, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    B.frameIota_iso, one_kronecker_one, Matrix.one_mul]

/-- **The empty word passes the frame literally.** -/
theorem frameEmpty_lit :
    (B.frameCarrier D m .empty hD).PassesLiterally (1 : Matrix Unit Unit ℂ) := by
  intro kv
  change B.framePass D m .empty ⬝ (kv ⊗ₖ (1 : Matrix Unit Unit ℂ)) = (1 : Matrix Unit Unit ℂ) ⊗ₖ kv
  rw [framePass_empty, ofEquiv_mul]
  ext ⟨⟨⟩, v⟩ ⟨⟨⟩, ⟨⟩⟩
  simp [kroneckerMap_apply]

/-- **A map passing the code passes the crossings of the pair words on the code range**, block by block: the
blocks of the crossings of a pair word with the source and with the target on the code range intertwine the
map. -/
theorem crossBlock_codeWord {Y Z : Word Unit} (f : Word.Mat F₁.dim Y Z)
    (hf : Φ.passage.c pair Z ⬝ (Kin.code ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix J[pair] J[pair] ℂ)) ⬝ Φ.passage.c pair Y ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ))) :
    ∀ (W : Word Bool) (p p₀ : J[physWord W]),
      crossBlock (Φ.passage.c (physWord W) Z ⬝ (codeWord (Kin := Kin) W ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ))) p p₀ ⬝ f =
        f ⬝ crossBlock (Φ.passage.c (physWord W) Y ⬝ (codeWord (Kin := Kin) W ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ))) p p₀
  | .empty, p, p₀ => by
    have h : ∀ T : Word Unit, crossBlock (Φ.passage.c .empty T ⬝
        ((1 : Matrix J[.empty] J[.empty] ℂ) ⊗ₖ (1 : Matrix J[T] J[T] ℂ))) p p₀ = 1 := fun T => by
      ext z z₀
      rw [one_kronecker_one, Matrix.mul_one]
      exact (Passage.c_empty_left Φ.passage T z z₀).trans Matrix.one_apply.symm
    rw [show codeWord (Kin := Kin) .empty = 1 from rfl, h Z, h Y, Matrix.one_mul, Matrix.mul_one]
  | .letter _, p, p₀ => by
    show crossBlock (Φ.passage.c pair Z ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ))) p p₀ ⬝ f =
      f ⬝ crossBlock (Φ.passage.c pair Y ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ))) p p₀
    rw [← crossBlock_mul_one_kron, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hf,
      Matrix.mul_assoc, crossBlock_kron_one_mul]
  | .tensor X W, (x, y), (x₀, y₀) => by
    have hZ := crossBlock_hex _ _ _ (hexEntry_two _ _ _ (Φ.passage.hexagon_reverse (physWord X) (physWord W) Z))
      (codeWord (Kin := Kin) X) (codeWord (Kin := Kin) W) x x₀ y y₀
    have hY := crossBlock_hex _ _ _ (hexEntry_two _ _ _ (Φ.passage.hexagon_reverse (physWord X) (physWord W) Y))
      (codeWord (Kin := Kin) X) (codeWord (Kin := Kin) W) x x₀ y y₀
    show crossBlock (Φ.passage.c (.tensor (physWord X) (physWord W)) Z ⬝
        ((codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) W) ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ))) (x, y) (x₀, y₀) ⬝ f =
      f ⬝ crossBlock (Φ.passage.c (.tensor (physWord X) (physWord W)) Y ⬝
        ((codeWord (Kin := Kin) X ⊗ₖ codeWord (Kin := Kin) W) ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ))) (x, y) (x₀, y₀)
    rw [hZ, hY, Matrix.mul_assoc, crossBlock_codeWord f hf W y y₀, ← Matrix.mul_assoc,
      crossBlock_codeWord f hf X x x₀, Matrix.mul_assoc]

/-- **The passage of the frame is natural for every map passing the code** (Lemma 13.25): a map `f` of words
whose crossing with the pair passes the code, `c (K ⊗ f) = (f ⊗ 1) c (K ⊗ 1)`, passes the crossing of the
frame word on the code range (`crossBlock_codeWord`), hence the passage of the realized frame, whose
coordinates lie in the code range. -/
theorem framePass_natRight_of_code {Y Z : Word Unit} (f : Word.Mat F₁.dim Y Z)
    (hf : Φ.passage.c pair Z ⬝ (Kin.code ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix J[pair] J[pair] ℂ)) ⬝ Φ.passage.c pair Y ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ))) :
    OpenedCarrierData.PassNatural (B.frameCarrier D m Y hD) (B.frameCarrier D m Z hD) f := by
  have nat : Φ.passage.c Xf Z ⬝ (codeWord (Kin := Kin) W[m] ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix J[Xf] J[Xf] ℂ)) ⬝ Φ.passage.c Xf Y ⬝
        (codeWord (Kin := Kin) W[m] ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) := by
    refine eq_of_crossBlock fun p p₀ => ?_
    have e : codeWord (Kin := Kin) W[m] ⊗ₖ f =
        (codeWord (Kin := Kin) W[m] ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ)) ⬝ ((1 : Matrix J[Xf] J[Xf] ℂ) ⊗ₖ f) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, crossBlock_mul_one_kron, Matrix.mul_assoc, crossBlock_kron_one_mul]
    exact crossBlock_codeWord f hf W[m] p p₀
  have hcode : codeWord (Kin := Kin) W[m] ⬝ B.frameIota D m = B.frameIota D m := by
    rw [frameIota, ← Matrix.mul_assoc, ← B.iotaWord_range, Matrix.mul_assoc (B.iotaWord W[m]),
      B.iotaWord_isometry, Matrix.mul_one]
  have e1 : (B.frameIota D m ⊗ₖ (1 : Matrix J[Z] J[Z] ℂ)) ⬝ ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ f) =
      (codeWord (Kin := Kin) W[m] ⊗ₖ f) ⬝ (B.frameIota D m ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hcode, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix J[Z] J[Z] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) ⬝ (f ⊗ₖ (1 : Matrix J[Xf] J[Xf] ℂ)) =
      (f ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⬝ ((1 : Matrix J[Y] J[Y] ℂ) ⊗ₖ (B.frameIota D m)ᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one]
  have e3 : (codeWord (Kin := Kin) W[m] ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) ⬝
      (B.frameIota D m ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) = B.frameIota D m ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ) := by
    rw [← mul_kronecker_mul, hcode, Matrix.one_mul]
  change B.framePass D m Z ⬝ ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ f) =
    (f ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) ⬝ B.framePass D m Y
  unfold framePass
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Φ.passage.c Xf Z), nat]
  simp only [Matrix.mul_assoc]
  rw [e3, ← Matrix.mul_assoc ((1 : Matrix J[Z] J[Z] ℂ) ⊗ₖ (B.frameIota D m)ᴴ), e2]
  simp only [Matrix.mul_assoc]

/-- **The generated maps of the base pass the code**: `c (K ⊗ f) = (f ⊗ 1) c (K ⊗ 1)` on the crossing of the
pair, by the naturality of the passage. -/
theorem passesCode_of_mem {Y Z : Word Unit} {f : Word.Mat F₁.dim Y Z} (hf : f ∈ F₁.homSpan Y Z) :
    Φ.passage.c pair Z ⬝ (Kin.code ⊗ₖ f) =
      (f ⊗ₖ (1 : Matrix J[pair] J[pair] ℂ)) ⬝ Φ.passage.c pair Y ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) := by
  have e : Kin.code ⊗ₖ f = ((1 : Matrix J[pair] J[pair] ℂ) ⊗ₖ f) ⬝ (Kin.code ⊗ₖ (1 : Matrix J[Y] J[Y] ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, Φ.passage.natural_right pair hf]

/-- **The passage of the frame is natural for the generated maps of the base**: they pass the code. -/
theorem framePass_natRight {Y Z : Word Unit} {f : Word.Mat F₁.dim Y Z} (hf : f ∈ F₁.homSpan Y Z) :
    OpenedCarrierData.PassNatural (B.frameCarrier D m Y hD) (B.frameCarrier D m Z hD) f :=
  B.framePass_natRight_of_code D m hD f (passesCode_of_mem hf)

/-- **The words as bimodules over the whole realized frame**: the openings of the words, the opened
tensor comparisons and the opened seed of the empty word. -/
def frameBims : Frames.WordBims (cornerRefFrobenius (B.frame_corner D m)) where
  obj T := (B.frameCarrier D m T hD).letter
  μ U V := OpenedCarrierData.tensorIso (B.frameCarrier D m U hD) (B.frameCarrier D m V hD)
    (B.framePass D m (.tensor U V)) (B.framePass_tensor D m U V)
    (B.framePass_passMul D m (.tensor U V)) (B.framePass_passes D m (.tensor U V))
  μ_unitary _ _ := rfl
  ε := (B.frameCarrier D m .empty hD).unitIso Fintype.card_unit (B.frameEmpty_lit D m hD)
    (by change ((1 : Matrix Unit Unit ℂ)ᴴ ⬝ (1 : Matrix Unit Unit ℂ)) () () = 1; simp)
  ε_unitary := rfl

local notation "FC[" T "]" => B.frameCarrier D m T hD
local notation "FB" => B.frameBims D m hD

/-- The matrix of a map of the frame bimodules, on the coordinates `K ⊗ J[U]`. -/
abbrev frameMat {U V : Word Unit} (f : (B.frameBims D m hD).obj U ⟶ (B.frameBims D m hD).obj V) :
    Matrix (Fin N × J[V]) (Fin N × J[U]) ℂ :=
  BimCat.mat f

/-- The comparison of the openings of two words, on the coordinates `K ⊗ J[U]`. -/
abbrev frameTensorMap (U V : Word Unit) : Matrix (Fin N × (J[U] × J[V])) ((Fin N × J[U]) × (Fin N × J[V])) ℂ :=
  OpenedCarrierData.tensorMap FC[U] FC[V]

/-- The opened seed of the empty word, on the coordinates `K ⊗ J[∅]`. -/
abbrev frameSeedCol : Matrix (Fin N × Unit) Unit ℂ :=
  FC[.empty].seedCol (1 : Matrix Unit Unit ℂ)

/-! ### The conjugated whiskerings -/

/-- **The conjugated right whiskering of a map `g` is `g ⊗ 1`** (Lemma 13.25). -/
theorem frameBims_rtensor {U V : Word Unit} (Z : Word Unit) (f : (FB).obj U ⟶ (FB).obj V) :
    B.frameMat D m hD ((FB).tensorMap f (𝟙 ((FB).obj Z))) = rtensorMat (B.frameMat D m hD f) J[Z] := by
  have hg := OpenedCarrierData.isBimMat_mat (D₁ := FC[U]) (D₂ := FC[V]) f
  have hχ := OpenedCarrierData.isBimMat_rtensor FC[U] FC[V] FC[Z] (B.framePass D m (.tensor U Z))
    (B.framePass_tensor D m U Z) (B.framePass_passMul D m (.tensor U Z))
    (B.framePass_passes D m (.tensor U Z)) (B.framePass D m (.tensor V Z)) (B.framePass_tensor D m V Z)
    (B.framePass_passMul D m (.tensor V Z)) (B.framePass_passes D m (.tensor V Z)) hg
  have key := OpenedCarrierData.tensorIso_rtensor FC[U] FC[V] FC[Z] (B.framePass D m (.tensor U Z))
    (B.framePass_tensor D m U Z) (B.framePass_passMul D m (.tensor U Z))
    (B.framePass_passes D m (.tensor U Z)) (B.framePass D m (.tensor V Z)) (B.framePass_tensor D m V Z)
    (B.framePass_passMul D m (.tensor V Z)) (B.framePass_passes D m (.tensor V Z)) hg.1 hg.2 f
    (by rw [OpenedCarrierData.W_whole, OpenedCarrierData.W_whole, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one])
    (OpenedCarrierData.cmpHom _ hχ)
    ((OpenedCarrierData.mat_cmpHom _ hχ).trans (by rw [OpenedCarrierData.W_adj]; rfl))
  have e : (FB).tensorMap f (𝟙 ((FB).obj Z)) = OpenedCarrierData.cmpHom _ hχ := by
    unfold Frames.WordBims.tensorMap
    rw [MonoidalCategory.tensorHom_id]
    exact (Iso.inv_comp_eq _).mpr key.symm
  have e2 : BimCat.mat (OpenedCarrierData.cmpHom _ hχ) = rtensorMat (OpenedCarrierData.wmat f) FC[Z].Y := by
    refine (OpenedCarrierData.mat_cmpHom _ hχ).trans ?_
    simp only [OpenedCarrierData.W_whole, conjTranspose_one, Matrix.mul_one]
    exact Matrix.one_mul _
  exact (congrArg BimCat.mat e).trans e2

/-- **The conjugated left whiskering of a map `g` is `g` carried past the word by the passage of the
frame** (Lemma 13.25). -/
theorem frameBims_ltensor (Z : Word Unit) {U V : Word Unit} (f : (FB).obj U ⟶ (FB).obj V) :
    B.frameMat D m hD ((FB).tensorMap (𝟙 ((FB).obj Z)) f) =
      ltensorMat (B.framePass D m Z) (B.frameMat D m hD f) := by
  have hg := OpenedCarrierData.isBimMat_mat (D₁ := FC[U]) (D₂ := FC[V]) f
  have hχ := OpenedCarrierData.isBimMat_ltensor FC[Z] FC[U] FC[V] (B.framePass D m (.tensor Z U))
    (B.framePass_tensor D m Z U) (B.framePass_passMul D m (.tensor Z U))
    (B.framePass_passes D m (.tensor Z U)) (B.framePass D m (.tensor Z V)) (B.framePass_tensor D m Z V)
    (B.framePass_passMul D m (.tensor Z V)) (B.framePass_passes D m (.tensor Z V)) hg
  have key := OpenedCarrierData.tensorIso_ltensor FC[Z] FC[U] FC[V] (B.framePass D m (.tensor Z U))
    (B.framePass_tensor D m Z U) (B.framePass_passMul D m (.tensor Z U))
    (B.framePass_passes D m (.tensor Z U)) (B.framePass D m (.tensor Z V)) (B.framePass_tensor D m Z V)
    (B.framePass_passMul D m (.tensor Z V)) (B.framePass_passes D m (.tensor Z V)) hg.1 f
    (by rw [OpenedCarrierData.W_whole, OpenedCarrierData.W_whole, conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one])
    (OpenedCarrierData.cmpHom _ hχ)
    ((OpenedCarrierData.mat_cmpHom _ hχ).trans (by rw [OpenedCarrierData.W_adj]; rfl))
  have e : (FB).tensorMap (𝟙 ((FB).obj Z)) f = OpenedCarrierData.cmpHom _ hχ := by
    unfold Frames.WordBims.tensorMap
    rw [MonoidalCategory.id_tensorHom]
    exact (Iso.inv_comp_eq _).mpr key.symm
  have e2 : BimCat.mat (OpenedCarrierData.cmpHom _ hχ) =
      ltensorMat FC[Z].c (OpenedCarrierData.wmat f) := by
    refine (OpenedCarrierData.mat_cmpHom _ hχ).trans ?_
    simp only [OpenedCarrierData.W_whole, conjTranspose_one, Matrix.mul_one]
    exact Matrix.one_mul _
  exact (congrArg BimCat.mat e).trans e2

/-! ### The conjugated coherence maps -/

/-- The opening `1 ⊗ f` of a matrix natural for the passage, as a map of the frame bimodules. -/
def frameOpened {U V : Word Unit} (f : Matrix FC[V].Y FC[U].Y ℂ)
    (hf : OpenedCarrierData.PassNatural FC[U] FC[V] f) : (FB).obj U ⟶ (FB).obj V :=
  OpenedCarrierData.openedHom f hf

/-- The matrix of the frame morphism opened from a natural map `f` is `1 ⊗ₖ f`. -/
theorem frameMat_frameOpened {U V : Word Unit} (f : Word.Mat F₁.dim U V)
    (hf : OpenedCarrierData.PassNatural FC[U] FC[V] f) :
    B.frameMat D m hD (B.frameOpened D m hD f hf) = (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ f :=
  rfl

/-- The reassociation of the coordinates of three words, on the coordinates of the carriers. -/
def frameAssoc (U V Z : Word Unit) :
    Matrix FC[.tensor U (.tensor V Z)].Y FC[.tensor (.tensor U V) Z].Y ℂ :=
  (CodeFamily.Carrier.assocMat J[U] J[V] J[Z])ᴴ

/-- The removal of the empty word on the left, on the coordinates of the carriers. -/
def frameLeft (U : Word Unit) : Matrix FC[U].Y FC[.tensor .empty U].Y ℂ :=
  CodeFamily.Carrier.leftUnitorMat J[U]

/-- The removal of the empty word on the right, on the coordinates of the carriers. -/
def frameRight (U : Word Unit) : Matrix FC[U].Y FC[.tensor U .empty].Y ℂ :=
  CodeFamily.Carrier.rightUnitorMat J[U]

/-- The frame associator is natural for the opened carriers. -/
theorem frame_assocNatural (U V Z : Word Unit) :
    OpenedCarrierData.PassNatural FC[.tensor (.tensor U V) Z] FC[.tensor U (.tensor V Z)]
      (B.frameAssoc D m hD U V Z) := by
  have hf : (CodeFamily.Carrier.assocMat J[U] J[V] J[Z])ᴴ ∈
      F₁.homSpan (.tensor (.tensor U V) Z) (.tensor U (.tensor V Z)) := by
    rw [assocMat_adj_eq]
    exact F₁.read_mem (.assoc U V Z)
  exact B.framePass_natRight D m hD hf

/-- The frame left unitor is natural for the opened carriers. -/
theorem frame_leftNatural (U : Word Unit) :
    OpenedCarrierData.PassNatural FC[.tensor .empty U] FC[U] (B.frameLeft D m hD U) := by
  have hf : CodeFamily.Carrier.leftUnitorMat J[U] ∈ F₁.homSpan (.tensor .empty U) U := by
    rw [leftUnitorMat_eq]
    exact F₁.read_mem (.unitL U)
  exact B.framePass_natRight D m hD hf

/-- The frame right unitor is natural for the opened carriers. -/
theorem frame_rightNatural (U : Word Unit) :
    OpenedCarrierData.PassNatural FC[.tensor U .empty] FC[U] (B.frameRight D m hD U) := by
  have hf : CodeFamily.Carrier.rightUnitorMat J[U] ∈ F₁.homSpan (.tensor U .empty) U := by
    rw [rightUnitorMat_eq]
    exact F₁.read_mem (.unitR U)
  exact B.framePass_natRight D m hD hf

/-- **The conjugated associator is the opening of the reassociation** (Lemma 13.19). -/
theorem frameBims_assoc (U V Z : Word Unit) :
    ((FB).assocIso U V Z).hom =
      B.frameOpened D m hD _ (B.frame_assocNatural D m hD U V Z) := by
  have h : (((FB).μ U V).hom ▷ (FB).obj Z) ≫ ((FB).μ (.tensor U V) Z).hom ≫
      B.frameOpened D m hD _ (B.frame_assocNatural D m hD U V Z) =
      (α_ ((FB).obj U) ((FB).obj V) ((FB).obj Z)).hom ≫ ((FB).obj U ◁ ((FB).μ V Z).hom) ≫
        ((FB).μ U (.tensor V Z)).hom :=
    OpenedCarrierData.tensorIso_assoc FC[U] FC[V] FC[Z]
      (B.framePass D m (.tensor U V)) (B.framePass_tensor D m U V)
      (B.framePass_passMul D m (.tensor U V)) (B.framePass_passes D m (.tensor U V))
      (B.framePass D m (.tensor V Z)) (B.framePass_tensor D m V Z)
      (B.framePass_passMul D m (.tensor V Z)) (B.framePass_passes D m (.tensor V Z))
      (B.framePass D m (.tensor (.tensor U V) Z)) (B.framePass_tensor D m (.tensor U V) Z)
      (B.framePass_passMul D m (.tensor (.tensor U V) Z)) (B.framePass_passes D m (.tensor (.tensor U V) Z))
      (B.framePass D m (.tensor U (.tensor V Z))) (B.framePass_tensor D m U (.tensor V Z))
      (B.framePass_passMul D m (.tensor U (.tensor V Z))) (B.framePass_passes D m (.tensor U (.tensor V Z)))
      (B.frame_assocNatural D m hD U V Z)
  simp only [Frames.WordBims.assocIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  rw [← h]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- The left seed of the frame bimodule: the tensor map from `empty ⊗ U`, applied after the frame
    seed column and followed by `1 ⊗ₖ` the left unitor of `U`, is the left unitor matrix of `Fin N
    × J[U]`. -/
theorem frame_seed_left (U : Word Unit) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat J[U]) ⬝
        B.frameTensorMap D m hD .empty U ⬝
        (B.frameSeedCol D m hD ⊗ₖ (1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ)) =
      CodeFamily.Carrier.leftUnitorMat (Fin N × J[U]) := by
  have h : B.frameTensorMap D m hD .empty U ⬝
      (B.frameSeedCol D m hD ⊗ₖ (1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ)) =
      Matrix.of fun (q : Fin N × (Unit × J[U])) (c : Unit × (Fin N × J[U])) =>
        (1 : Matrix Unit Unit ℂ) q.2.1 () * (if (q.1, q.2.2) = c.2 then 1 else 0) :=
    OpenedCarrierData.tensorMap_seedCol_left _ _ (B.frameEmpty_lit D m hD)
  calc ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat J[U]) ⬝
        B.frameTensorMap D m hD .empty U ⬝
        (B.frameSeedCol D m hD ⊗ₖ (1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ))
      = ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat J[U]) ⬝
          (B.frameTensorMap D m hD .empty U ⬝
            (B.frameSeedCol D m hD ⊗ₖ (1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ))) :=
        Matrix.mul_assoc _ _ _
    _ = CodeFamily.Carrier.leftUnitorMat (Fin N × J[U]) := by
      rw [h]
      ext ⟨j, y⟩ ⟨⟨⟩, ⟨j', y'⟩⟩
      simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        CodeFamily.Carrier.leftUnitorMat, eq_comm]
      by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

/-- The right seed of the frame bimodule: the tensor map from `U ⊗ empty`, applied after the frame
    seed column and followed by `1 ⊗ₖ` the right unitor of `U`, is the right unitor matrix of `Fin
    N × J[U]`. -/
theorem frame_seed_right (U : Word Unit) :
    ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat J[U]) ⬝
        B.frameTensorMap D m hD U .empty ⬝
        ((1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ) ⊗ₖ B.frameSeedCol D m hD) =
      CodeFamily.Carrier.rightUnitorMat (Fin N × J[U]) := by
  have h : B.frameTensorMap D m hD U .empty ⬝
      ((1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ) ⊗ₖ B.frameSeedCol D m hD) =
      Matrix.of fun (q : Fin N × (J[U] × Unit)) (c : (Fin N × J[U]) × Unit) =>
        (1 : Matrix Unit Unit ℂ) q.2.2 () * (if (q.1, q.2.1) = c.1 then 1 else 0) :=
    OpenedCarrierData.tensorMap_seedCol_right _ _ _
  calc ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat J[U]) ⬝
        B.frameTensorMap D m hD U .empty ⬝
        ((1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ) ⊗ₖ B.frameSeedCol D m hD)
      = ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat J[U]) ⬝
          (B.frameTensorMap D m hD U .empty ⬝
            ((1 : Matrix (Fin N × J[U]) (Fin N × J[U]) ℂ) ⊗ₖ B.frameSeedCol D m hD)) :=
        Matrix.mul_assoc _ _ _
    _ = CodeFamily.Carrier.rightUnitorMat (Fin N × J[U]) := by
      rw [h]
      ext ⟨j, y⟩ ⟨⟨j', y'⟩, ⟨⟩⟩
      simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        CodeFamily.Carrier.rightUnitorMat, eq_comm]
      by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

/-- The opened left unit square, `(ε ▷ F(U)) ≫ Φ ≫ F(l) = λ`. -/
theorem frame_leftUnit (U : Word Unit) :
    ((FB).ε.hom ▷ (FB).obj U) ≫ ((FB).μ .empty U).hom ≫
      B.frameOpened D m hD _ (B.frame_leftNatural D m hD U) = (λ_ ((FB).obj U)).hom := by
  refine leftUnitor_homOfBalanced' _
    (OpenedCarrierData.tensorMapB FC[.empty] FC[U] _ (B.framePass_tensor D m .empty U)
      (B.framePass_passMul D m (.tensor .empty U)) (B.framePass_passes D m (.tensor .empty U)))
    (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _) (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hr _ _ _ _ _ _) _ ?_
  refine mul_unitColumns_left _ (comp_left_linear _ (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _) _)
    (FC[.empty].seedVec (1 : Matrix Unit Unit ℂ)) ?_
  exact B.frame_seed_left D m hD U

/-- The opened right unit square, `(F(U) ◁ ε) ≫ Φ ≫ F(r) = ρ`. -/
theorem frame_rightUnit (U : Word Unit) :
    ((FB).obj U ◁ (FB).ε.hom) ≫ ((FB).μ U .empty).hom ≫
      B.frameOpened D m hD _ (B.frame_rightNatural D m hD U) = (ρ_ ((FB).obj U)).hom := by
  refine BimCat.rightUnitor_homOfBalanced _
    (OpenedCarrierData.tensorMapB FC[U] FC[.empty] _ (B.framePass_tensor D m U .empty)
      (B.framePass_passMul D m (.tensor U .empty)) (B.framePass_passes D m (.tensor U .empty)))
    (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _) (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hr _ _ _ _ _ _) _ ?_
  exact mul_unitColumns_right _ (comp_balanced _ (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _) _)
    (FC[.empty].seedVec (1 : Matrix Unit Unit ℂ)) (B.frame_seed_right D m hD U)

/-- **The conjugated left unitor is the opening of the unit insertion** (Lemma 13.19). -/
theorem frameBims_leftUnitor (U : Word Unit) :
    ((FB).leftUnitorIso U).hom = B.frameOpened D m hD _ (B.frame_leftNatural D m hD U) := by
  have h := B.frame_leftUnit D m hD U
  simp only [Frames.WordBims.leftUnitorIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, Category.assoc, MonoidalCategory.tensorHom_id]
  rw [← h]
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id_assoc]

/-- **The conjugated right unitor is the opening of the unit insertion** (Lemma 13.19). -/
theorem frameBims_rightUnitor (U : Word Unit) :
    ((FB).rightUnitorIso U).hom = B.frameOpened D m hD _ (B.frame_rightNatural D m hD U) := by
  have h := B.frame_rightUnit D m hD U
  simp only [Frames.WordBims.rightUnitorIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, Category.assoc, MonoidalCategory.id_tensorHom]
  rw [← h]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id_assoc]

end CopyCoordinates

end SymPlGH.Evaluation.Frames.CodeOpeningCoordinates
