module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTwoSlot
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCast
public import SymPlGH.Evaluation.Odd.Record.Wire.WireTree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# The reading of the new codes of the cell over two independent slot pairs

In the proof of Lemma 15.17 the relative crossing of Lemma 15.16 between `X^1` and `Y^2` is transported through the
product of the bundles, as the restriction to the realisation of the second object of the passage of the first through
the physical word; the realisation of a lift `X` at the first pair of slots of `K` is `X^1 := F_B(U X)` with
the opened `A`-actions, and `X^2 := F_A(U X)` at the second; Lemma 15.16 (every structural map lifts to the
transported objects, naturally for the passages through `W` and `W^v` and for the other neutral lifts; every probe is
realised inside an independent word on `W` and `W^v` by an actual isometric inclusion).

The lifted words of the cell are read at its pair of slots (`OnePairRead`): a monoidal category of words with its actual
maps, the coordinates of their base words, the passage of the points of the pair past every word, and the reading of
the maps, a functor on the actual maps with the tensor rules. A word `wire l` of the letters `W`, `Wᵛ` has the
coordinates of the opened word of its letters of charge `±1` (`OnePairRead.wireEquiv`). The passage of a lifted word
through a word of letters is cabled from its passages through the letters (`OnePairRead.cab`).

The reading over two independent slot pairs (`KPairRead`) places a map of words at the first pair, the second pair of
points passing behind its word, and a map of the second word of a tensor product at the second pair, beside a word at
the first pair (the base change moving the second points across the first word).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- **The letter of charge `±1` of a letter of the cell**: `l(L, 1)` for `W`, `l(L, −1)` for `Wᵛ`. -/
abbrev wireDLetter (period : ℕ) [NeZero period] (b : Bool) : Fin (Charged.dLetters period) :=
  shoreDLetter period (wireLetter b)

namespace WireTree

variable (period : ℕ) [NeZero period]

/-- **The letters of charge `±1` of a tree of letters**: `l(L, 1)` for `W`, `l(L, −1)` for `Wᵛ`. -/
def kept : WireTree → List (Fin (Charged.dLetters period))
  | unit => []
  | letter b => [wireDLetter period b]
  | tensor x y => kept x ++ kept y

variable (q : ℕ)

/-- **The coordinates of a tree of letters**, nested as the tree: a point of the carrier of `ℂ^q` at every letter. -/
@[reducible] def Idx : WireTree → Type
  | unit => Unit
  | letter _ => Fin q
  | tensor x y => Idx x × Idx y

/-- The coordinates of a tree are finite. -/
@[instance_reducible]
def idxFintype : ∀ x : WireTree, Fintype (Idx q x)
  | unit => inferInstanceAs (Fintype Unit)
  | letter _ => inferInstanceAs (Fintype (Fin q))
  | tensor x y => @instFintypeProd _ _ (idxFintype x) (idxFintype y)

/-- The coordinates of a tree have decidable equality. -/
@[instance_reducible]
def idxDecEq : ∀ x : WireTree, DecidableEq (Idx q x)
  | unit => inferInstanceAs (DecidableEq Unit)
  | letter _ => inferInstanceAs (DecidableEq (Fin q))
  | tensor x y => @instDecidableEqProd _ _ (idxDecEq x) (idxDecEq y)

instance (x : WireTree) : Fintype (Idx q x) := idxFintype q x

instance (x : WireTree) : DecidableEq (Idx q x) := idxDecEq q x

end WireTree

/-! ## The algebra of cabled passages read at a pair of slots -/

section CableAlgebra

open Fine

variable {A I J W : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] [DecidableEq W]

/-- The passage of the points forward across two trees is the passage across the first followed by the passage
across the second beside it. -/
theorem passInMat_successive (c : Matrix (I × A) (A × I) ℂ) (d : Matrix (J × A) (A × J) ℂ) :
    passInMat (successiveCarrierPassage c d) W *
        (1 : Matrix (A × ((I × J) × W)) (A × ((I × J) × W)) ℂ).submatrix id
          (fun r : A × (I × (J × W)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) =
      ((1 : Matrix I I ℂ) ⊗ₖ passInMat d W).submatrix (fun p : (I × J) × (A × W) => (p.1.1, (p.1.2, p.2))) id *
        passInMat c (J × W) := by
  ext ⟨⟨i, j⟩, a, w⟩ ⟨a', i', j', w'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, Matrix.of_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Matrix.kroneckerMap_apply, successiveCarrierPassage_apply, Prod.mk.injEq]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The passage of the points forward across a tree after a map tensored with a further word on the right. -/
theorem passInMat_rtensor (c : Matrix (I × A) (A × I) ℂ) (g : Matrix (A × (I × W)) (A × (W × I)) ℂ) :
    passInMat c (W × J) *
        (1 : Matrix (A × (I × (W × J))) (A × (I × (W × J))) ℂ).submatrix id
          (fun r : A × ((I × W) × J) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) * rtensorMat g J =
      ((passInMat c W * g) ⊗ₖ (1 : Matrix J J ℂ)).submatrix
        (fun p : I × (A × (W × J)) => ((p.1, (p.2.1, p.2.2.1)), p.2.2.2))
        (fun r : A × ((W × I) × J) => ((r.1, (r.2.1.1, r.2.1.2)), r.2.2)) := by
  ext ⟨i, a, w, j⟩ ⟨a', ⟨w', i'⟩, j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, passInMat, rtensorMat, Matrix.of_apply, Matrix.submatrix_apply,
    id, Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_mul,
    Finset.mul_sum]

/-- Reindexing the columns of a product reindexes the columns of its right factor. -/
theorem mul_submatrix_id_right {l m n o : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) (e : o → n) :
    M * N.submatrix id e = (M * N).submatrix id e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- Reindexing the rows of a product reindexes the rows of its left factor. -/
theorem submatrix_id_left_mul {l m n o : Type} [Fintype m] (M : Matrix l m ℂ) (N : Matrix m n ℂ) (e : o → l) :
    M.submatrix e id * N = (M * N).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- The successive passage through two trees, as the passage through the first beside the second followed by the
passage through the second beside the first. -/
theorem successive_eq_kron (Cx : Matrix (I × (A × W)) ((A × W) × I) ℂ) (Cy : Matrix (J × (A × W)) ((A × W) × J) ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ Cy.submatrix id (fun r : A × (W × J) => ((r.1, r.2.1), r.2.2))).submatrix
        (fun p : (I × J) × (A × W) => (p.1.1, (p.1.2, p.2))) id *
      (Cx.submatrix id (fun r : A × (W × I) => ((r.1, r.2.1), r.2.2)) ⊗ₖ (1 : Matrix J J ℂ)).submatrix
        (fun p : I × (A × (W × J)) => ((p.1, (p.2.1, p.2.2.1)), p.2.2.2))
        (fun r : A × ((W × I) × J) => ((r.1, (r.2.1.1, r.2.1.2)), r.2.2)) *
      (1 : Matrix (A × ((W × I) × J)) (A × ((W × I) × J)) ℂ).submatrix id
        (fun p : (A × W) × (I × J) => (p.1.1, ((p.1.2, p.2.1), p.2.2))) =
      successiveCarrierPassage Cx Cy := by
  ext ⟨⟨i, j⟩, a, w⟩ ⟨⟨a', w'⟩, i', j'⟩
  rw [successiveCarrierPassage_apply]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, ite_and, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The reading of a cabled passage through a tensor product of trees** (the induction step): if the points moved
forward across each tree turn the readings of the passages through the trees into the passages of the opened word,
then they do so for the tensor product, read through the coherence maps and the two tensor rules. -/
theorem cable_tensor_step (c : Matrix (I × A) (A × I) ℂ) (d : Matrix (J × A) (A × J) ℂ) (hc : c * cᴴ = 1)
    (rdx : Matrix (A × (I × W)) ((A × W) × I) ℂ) (rdy : Matrix (A × (J × W)) ((A × W) × J) ℂ)
    (Cx : Matrix (I × (A × W)) ((A × W) × I) ℂ) (Cy : Matrix (J × (A × W)) ((A × W) × J) ℂ)
    (hx : passInMat c W * rdx = Cx) (hy : passInMat d W * rdy = Cy) :
    passInMat (successiveCarrierPassage c d) W *
        ((1 : Matrix (A × ((I × J) × W)) (A × ((I × J) × W)) ℂ).submatrix id
            (fun r : A × (I × (J × W)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) *
          ltensorMat c (rdy.submatrix id (fun r : A × (W × J) => ((r.1, r.2.1), r.2.2))) *
          (1 : Matrix (A × (I × (W × J))) (A × (I × (W × J))) ℂ).submatrix id
            (fun r : A × ((I × W) × J) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) *
          rtensorMat (rdx.submatrix id (fun r : A × (W × I) => ((r.1, r.2.1), r.2.2))) J *
          (1 : Matrix (A × ((W × I) × J)) (A × ((W × I) × J)) ℂ).submatrix id
            (fun p : (A × W) × (I × J) => (p.1.1, ((p.1.2, p.2.1), p.2.2)))) =
      successiveCarrierPassage Cx Cy := by
  have e1 := passInMat_successive (W := W) c d
  have e2 := passInMat_rtensor (J := J) c (rdx.submatrix id (fun r : A × (W × I) => ((r.1, r.2.1), r.2.2)))
  rw [mul_submatrix_id_right (passInMat c W) rdx, hx] at e2
  have e3 : ((1 : Matrix I I ℂ) ⊗ₖ passInMat d W) *
      ((1 : Matrix I I ℂ) ⊗ₖ rdy.submatrix id (fun r : A × (W × J) => ((r.1, r.2.1), r.2.2))) =
      (1 : Matrix I I ℂ) ⊗ₖ Cy.submatrix id (fun r : A × (W × J) => ((r.1, r.2.1), r.2.2)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, mul_submatrix_id_right (passInMat d W) rdy, hy]
  unfold ltensorMat
  simp only [← Matrix.mul_assoc]
  rw [e1, Matrix.mul_assoc _ (passInMat c (J × W)), passInMat_mul_adj c hc, Matrix.mul_one,
    submatrix_id_left_mul, e3]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (passInMat c (W × J)), ← Matrix.mul_assoc (passInMat c (W × J) * _), e2]
  simp only [← Matrix.mul_assoc]
  exact successive_eq_kron Cx Cy

/-- `M` times a column-reindexed identity is `M` with reindexed columns. -/
theorem mul_one_submatrix_id {l m n : Type} [Fintype m] [DecidableEq m] (M : Matrix l m ℂ) (e : n → m) :
    M * (1 : Matrix m m ℂ).submatrix id e = M.submatrix id e := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- The points moved forward across the unit after the reading of the literal passage through the unit. -/
theorem passInMat_literal_unit :
    passInMat (coordinateCodeExchange (D := A) (X := Unit)) W *
        (1 : Matrix (A × (Unit × W)) (A × (Unit × W)) ℂ).submatrix id (fun p : (A × W) × Unit => (p.1.1, ((), p.1.2))) =
      coordinateCodeExchange (D := A × W) (X := Unit) := by
  rw [mul_one_submatrix_id]
  ext ⟨u, a, w⟩ ⟨⟨a', w'⟩, u'⟩
  simp only [Matrix.submatrix_apply, id, passInMat, Matrix.of_apply, coordinateCodeExchange, Matrix.one_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hw : w = w' <;> by_cases ha : a = a' <;> simp [hw, ha]

/-- The successive passage is natural for reindexings of the first carrier. -/
theorem successiveCarrierPassage_submatrix_left {I' : Type} [Fintype I'] [DecidableEq I']
    (c : Matrix (I × A) (A × I) ℂ) (d : Matrix (J × A) (A × J) ℂ) (e : I' ≃ I) :
    successiveCarrierPassage (c.submatrix (Prod.map e id) (Prod.map id e)) d =
      (successiveCarrierPassage c d).submatrix (Prod.map (Prod.map e id) id) (Prod.map id (Prod.map e id)) := by
  ext ⟨⟨i, j⟩, a⟩ ⟨a', i', j'⟩
  simp only [successiveCarrierPassage_apply, Matrix.submatrix_apply, Prod.map_apply, id]

/-- The successive passage is natural for reindexings of the two carriers. -/
theorem successiveCarrierPassage_submatrix {I' J' : Type} [Fintype I'] [DecidableEq I'] [Fintype J']
    [DecidableEq J'] (c : Matrix (I × A) (A × I) ℂ) (d : Matrix (J × A) (A × J) ℂ) (e : I' ≃ I) (f : J' ≃ J) :
    successiveCarrierPassage (c.submatrix (Prod.map e id) (Prod.map id e)) (d.submatrix (Prod.map f id)
        (Prod.map id f)) =
      (successiveCarrierPassage c d).submatrix (Prod.map (Prod.map e f) id) (Prod.map id (Prod.map e f)) := by
  ext ⟨⟨i, j⟩, a⟩ ⟨a', i', j'⟩
  simp only [successiveCarrierPassage_apply, Matrix.submatrix_apply, Prod.map_apply, id]

end CableAlgebra

variable (S : ChargedSupportInputs D period pair)

/-- **The passage of the one-slot algebra through a tree of letters**: literal through the unit, through the carrier
of the letter of charge `±1` at a letter, successive through a tensor product. -/
def wireTreePass : ∀ x : WireTree, Matrix (x.Idx q × oneSlotPt S) (oneSlotPt S × x.Idx q) ℂ
  | .unit => coordinateCodeExchange (D := oneSlotPt S) (X := Unit)
  | .letter b => pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b))
  | .tensor x y => successiveCarrierPassage (wireTreePass x) (wireTreePass y)

/-- The passage of the one-slot algebra through a tree of letters is unitary. -/
theorem wireTreePass_unitary : ∀ x : WireTree,
    (wireTreePass S x)ᴴ * wireTreePass S x = 1 ∧ wireTreePass S x * (wireTreePass S x)ᴴ = 1
  | .unit => literal_unitary
  | .letter b => successiveCablePassage_unitary _ _
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).unitary false).1
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).unitary false).2
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).unitary true).1
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).unitary true).2
  | .tensor x y => successiveCarrierPassage_unitary _ _ (wireTreePass_unitary x).1 (wireTreePass_unitary x).2
      (wireTreePass_unitary y).1 (wireTreePass_unitary y).2

variable {S} in
/-- **The passage of an object through a tree of letters**, from its passages through the letters: literal through
the unit, successive through a tensor product. -/
def treeCable {K : Type} [Fintype K] [DecidableEq K] (pA : Bool → Matrix (Fin q × K) (K × Fin q) ℂ) :
    ∀ x : WireTree, Matrix (x.Idx q × K) (K × x.Idx q) ℂ
  | .unit => coordinateCodeExchange (D := K) (X := Unit)
  | .letter b => pA b
  | .tensor x y => successiveCarrierPassage (treeCable pA x) (treeCable pA y)

variable (period) in
/-- **The coordinates of the tree of a list of letters are those of the opened word of its letters of charge
`±1`.** -/
def ofListEquiv : ∀ l : List Bool,
    (WireTree.ofList l).Idx q ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) (wireKept period l)
  | [] => Equiv.refl Unit
  | _ :: l => (Equiv.refl (Fin q)).prodCongr (ofListEquiv l)

variable {S} in
/-- **The passage through the tree of a list is the passage through the word of its letters.** -/
theorem treeCable_ofList {K : Type} [Fintype K] [DecidableEq K]
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)
    (pA : Bool → Matrix (Fin q × K) (K × Fin q) ℂ) (h : ∀ b, pA b = f (wireDLetter period b)) :
    ∀ l : List Bool, treeCable pA (WireTree.ofList l) =
      (listCable f (wireKept period l)).submatrix (Prod.map ⇑(ofListEquiv (q := q) period l) id)
        (Prod.map id ⇑(ofListEquiv (q := q) period l))
  | [] => rfl
  | b :: l => by
    show successiveCarrierPassage (pA b) (treeCable pA (WireTree.ofList l)) =
      (successiveCarrierPassage (f (wireDLetter period b)) (listCable f (wireKept period l))).submatrix _ _
    rw [treeCable_ofList f pA h l, h b]
    exact successiveCarrierPassage_submatrix (f (wireDLetter period b)) (listCable f (wireKept period l))
      (Equiv.refl _) (ofListEquiv (q := q) period l)

/-- **The passage of the one-slot algebra through the tree of a list is its passage through the word of the
letters.** -/
theorem wireTreePass_ofList : ∀ l : List Bool, wireTreePass S (WireTree.ofList l) =
    (pairPassage (oldWordCarrier S (wireKept period l))).submatrix (Prod.map ⇑(ofListEquiv (q := q) period l) id)
      (Prod.map id ⇑(ofListEquiv (q := q) period l))
  | [] => by
    have T0 : pairPassage (oldWordCarrier S (wireKept period [])) =
        coordinateCodeExchange (D := oneSlotPt S) (X := Unit) := pairPassage_unitCarrier (S := S)
    rw [T0]
    rfl
  | b :: l => by
    have T : pairPassage (oldWordCarrier S (wireKept period (b :: l))) =
        successiveCarrierPassage (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
          (pairPassage (oldWordCarrier S (wireKept period l))) :=
      pairPassage_carrierTensor (chargedDCarrier period S.V S.W (wireDLetter period b))
        (oldWordCarrier S (wireKept period l))
    have IH := wireTreePass_ofList l
    simp only [WireTree.ofList, wireTreePass]
    rw [IH, T]
    exact successiveCarrierPassage_reindexRight _ _ (ofListEquiv (q := q) period l)

/-- **The reading of the lifted words of a cell at its pair of slots** (the proof of Lemma 15.17, the base change: the
realisation of the lifts at the pair of slots of the cell; Lemma 15.16): a monoidal category of lifted words with its
actual maps and its letters `W`, `Wᵛ`; the coordinates of the base word of every word, multiplicative on tensor
products, the coordinates of a letter those of its carrier; the passage of the points of the pair past every word,
successive on tensor products, literal past the unit and the passage of the one-slot algebra through the carrier of
the letter of charge `±1` at a letter; and the reading of the maps at the pair, a functor on the actual maps with the
tensor rules (a map tensored on the right reads as the map tensored with the identity, on the left as the map carried
past the word by the passage of the points) and the coherence maps reading as the reindexings of the coordinates. -/
structure OnePairRead where
  /-- The lifted words. -/
  𝒜 : Type
  [cat : Category 𝒜]
  [mon : MonoidalCategory 𝒜]
  /-- The actual maps. -/
  act : ∀ {U V : 𝒜}, (U ⟶ V) → Prop
  act_comp : ∀ {U V W : 𝒜} {f : U ⟶ V} {g : V ⟶ W}, act f → act g → act (f ≫ g)
  act_whiskerLeft : ∀ (Z : 𝒜) {U V : 𝒜} {f : U ⟶ V}, act f → act (Z ◁ f)
  act_whiskerRight : ∀ {U V : 𝒜} {f : U ⟶ V}, act f → ∀ Z : 𝒜, act (f ▷ Z)
  act_assoc : ∀ U V W : 𝒜, act (α_ U V W).hom
  act_assoc_inv : ∀ U V W : 𝒜, act (α_ U V W).inv
  act_rightUnitor : ∀ U : 𝒜, act (ρ_ U).hom
  act_leftUnitor_inv : ∀ U : 𝒜, act (λ_ U).inv
  /-- The letters `W` (`false`) and `Wᵛ` (`true`). -/
  letter : Bool → 𝒜
  /-- The coordinates of the base word of a word. -/
  idx : 𝒜 → Type
  [fin : ∀ U, Fintype (idx U)]
  [dec : ∀ U, DecidableEq (idx U)]
  tensorEquiv : ∀ U V : 𝒜, idx (U ⊗ V) ≃ idx U × idx V
  unitEquiv : idx (𝟙_ 𝒜) ≃ Unit
  letterEquiv : ∀ b, idx (letter b) ≃ Fin q
  /-- The passage of the points of the pair past a word. -/
  pass : ∀ U : 𝒜, Matrix (idx U × oneSlotPt S) (oneSlotPt S × idx U) ℂ
  pass_tensor : ∀ U V : 𝒜, pass (U ⊗ V) =
    (successiveCarrierPassage (pass U) (pass V)).submatrix (Prod.map (tensorEquiv U V) id)
      (Prod.map id (tensorEquiv U V))
  pass_unit : pass (𝟙_ 𝒜) =
    (coordinateCodeExchange (D := oneSlotPt S) (X := Unit)).submatrix (Prod.map unitEquiv id) (Prod.map id unitEquiv)
  pass_letter : ∀ b, pass (letter b) =
    (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b))).submatrix (Prod.map (letterEquiv b) id)
      (Prod.map id (letterEquiv b))
  /-- The reading of a map at the pair. -/
  read : ∀ {U V : 𝒜}, (U ⟶ V) → Matrix (oneSlotPt S × idx V) (oneSlotPt S × idx U) ℂ
  read_comp : ∀ {U V W : 𝒜} {f : U ⟶ V} {g : V ⟶ W}, act f → act g → read (f ≫ g) = read g * read f
  read_whiskerRight : ∀ {U V : 𝒜} {f : U ⟶ V}, act f → ∀ Z : 𝒜, read (f ▷ Z) =
    (Fine.rtensorMat (read f) (idx Z)).submatrix (Prod.map id (tensorEquiv V Z)) (Prod.map id (tensorEquiv U Z))
  read_whiskerLeft : ∀ (Z : 𝒜) {U V : 𝒜} {f : U ⟶ V}, act f → read (Z ◁ f) =
    (Fine.ltensorMat (pass Z) (read f)).submatrix (Prod.map id (tensorEquiv Z V)) (Prod.map id (tensorEquiv Z U))
  read_assoc : ∀ U V W : 𝒜, read (α_ U V W).hom =
    (1 : Matrix (oneSlotPt S × (idx U × (idx V × idx W))) (oneSlotPt S × (idx U × (idx V × idx W))) ℂ).submatrix
      (Prod.map id fun x => ((tensorEquiv U (V ⊗ W) x).1, tensorEquiv V W (tensorEquiv U (V ⊗ W) x).2))
      (Prod.map id fun x => ((tensorEquiv U V (tensorEquiv (U ⊗ V) W x).1).1,
        ((tensorEquiv U V (tensorEquiv (U ⊗ V) W x).1).2, (tensorEquiv (U ⊗ V) W x).2)))
  read_assoc_inv : ∀ U V W : 𝒜, read (α_ U V W).inv =
    (1 : Matrix (oneSlotPt S × (idx U × (idx V × idx W))) (oneSlotPt S × (idx U × (idx V × idx W))) ℂ).submatrix
      (Prod.map id fun x => ((tensorEquiv U V (tensorEquiv (U ⊗ V) W x).1).1,
        ((tensorEquiv U V (tensorEquiv (U ⊗ V) W x).1).2, (tensorEquiv (U ⊗ V) W x).2)))
      (Prod.map id fun x => ((tensorEquiv U (V ⊗ W) x).1, tensorEquiv V W (tensorEquiv U (V ⊗ W) x).2))
  read_rightUnitor : ∀ U : 𝒜, read (ρ_ U).hom =
    (1 : Matrix (oneSlotPt S × idx U) (oneSlotPt S × idx U) ℂ).submatrix id
      (Prod.map id fun x => (tensorEquiv U (𝟙_ 𝒜) x).1)
  read_leftUnitor_inv : ∀ U : 𝒜, read (λ_ U).inv =
    (1 : Matrix (oneSlotPt S × idx U) (oneSlotPt S × idx U) ℂ).submatrix
      (Prod.map id fun x => (tensorEquiv (𝟙_ 𝒜) U x).2) id

attribute [instance] OnePairRead.cat OnePairRead.mon OnePairRead.fin OnePairRead.dec

namespace OnePairRead

variable {S} (R : OnePairRead S)

/-- The word of a tree of letters. -/
abbrev evalTree : WireTree → R.𝒜 := WireTree.eval R.letter

/-- **The word of a list of letters**: `W_{b₁} ⊗ (W_{b₂} ⊗ (… ⊗ 𝟙))`. -/
abbrev wire (l : List Bool) : R.𝒜 := R.evalTree (WireTree.ofList l)

/-- **The coordinates of the word of a tree of letters**, nested as the tree. -/
def treeEquiv : ∀ x : WireTree, R.idx (R.evalTree x) ≃ x.Idx q
  | .unit => R.unitEquiv
  | .letter b => R.letterEquiv b
  | .tensor x y => (R.tensorEquiv _ _).trans ((treeEquiv x).prodCongr (treeEquiv y))

/-- **The passage of a lifted word through a tree of letters**, cabled from its passages through the letters: through
`T₁ ⊗ T₂` first through `T₁` and then through `T₂`. -/
def cab {X : R.𝒜} (π : ∀ b, X ⊗ R.letter b ⟶ R.letter b ⊗ X) :
    ∀ x : WireTree, X ⊗ R.evalTree x ⟶ R.evalTree x ⊗ X
  | .unit => (ρ_ X).hom ≫ (λ_ X).inv
  | .letter b => π b
  | .tensor x y => (α_ X (R.evalTree x) (R.evalTree y)).inv ≫ (cab π x ▷ R.evalTree y) ≫
      (α_ (R.evalTree x) X (R.evalTree y)).hom ≫ (R.evalTree x ◁ cab π y) ≫
        (α_ (R.evalTree x) (R.evalTree y) X).inv

/-- **The passage of the points of the pair past the word of a tree is the passage through its letters.** -/
theorem pass_tree : ∀ x : WireTree, R.pass (R.evalTree x) =
    (wireTreePass S x).submatrix (Prod.map (R.treeEquiv x) id) (Prod.map id (R.treeEquiv x))
  | .unit => R.pass_unit
  | .letter b => R.pass_letter b
  | .tensor x y => by
    show R.pass (R.evalTree x ⊗ R.evalTree y) = _
    rw [R.pass_tensor, pass_tree x, pass_tree y, successiveCarrierPassage_submatrix, Matrix.submatrix_submatrix]
    rfl

/-- The cabled passage is actual when the passages through the letters are. -/
theorem cab_act {X : R.𝒜} {π : ∀ b, X ⊗ R.letter b ⟶ R.letter b ⊗ X} (hπ : ∀ b, R.act (π b)) :
    ∀ x : WireTree, R.act (R.cab π x)
  | .unit => R.act_comp (R.act_rightUnitor X) (R.act_leftUnitor_inv X)
  | .letter b => hπ b
  | .tensor x y => R.act_comp (R.act_assoc_inv _ _ _) (R.act_comp (R.act_whiskerRight (cab_act hπ x) _)
      (R.act_comp (R.act_assoc _ _ _) (R.act_comp (R.act_whiskerLeft _ (cab_act hπ y)) (R.act_assoc_inv _ _ _))))

section CabRead

variable {X : R.𝒜} {Wd : Type} [Fintype Wd] [DecidableEq Wd] (ζ : R.idx X ≃ Wd)
  (π : ∀ b, X ⊗ R.letter b ⟶ R.letter b ⊗ X)

/-- **The reading of the passage of a lifted word through a tree of letters**, in the coordinates of the word and of
the tree. -/
def cabRead (x : WireTree) : Matrix (oneSlotPt S × (x.Idx q × Wd)) ((oneSlotPt S × Wd) × x.Idx q) ℂ :=
  (R.read (R.cab π x)).submatrix
    (fun p => (p.1, (R.tensorEquiv _ _).symm ((R.treeEquiv x).symm p.2.1, ζ.symm p.2.2)))
    (fun p => (p.1.1, (R.tensorEquiv _ _).symm (ζ.symm p.1.2, (R.treeEquiv x).symm p.2)))

/-- The coordinates of `(X ⊗ x) ⊗ y`. -/
def cabCoord₁ (x y : WireTree) : R.idx ((X ⊗ R.evalTree x) ⊗ R.evalTree y) ≃ (Wd × x.Idx q) × y.Idx q :=
  (R.tensorEquiv _ _).trans (((R.tensorEquiv _ _).trans (ζ.prodCongr (R.treeEquiv x))).prodCongr (R.treeEquiv y))

/-- The coordinates of `(x ⊗ X) ⊗ y`. -/
def cabCoord₂ (x y : WireTree) : R.idx ((R.evalTree x ⊗ X) ⊗ R.evalTree y) ≃ (x.Idx q × Wd) × y.Idx q :=
  (R.tensorEquiv _ _).trans (((R.tensorEquiv _ _).trans ((R.treeEquiv x).prodCongr ζ)).prodCongr (R.treeEquiv y))

/-- The coordinates of `x ⊗ (X ⊗ y)`. -/
def cabCoord₃ (x y : WireTree) : R.idx (R.evalTree x ⊗ (X ⊗ R.evalTree y)) ≃ x.Idx q × (Wd × y.Idx q) :=
  (R.tensorEquiv _ _).trans ((R.treeEquiv x).prodCongr ((R.tensorEquiv _ _).trans (ζ.prodCongr (R.treeEquiv y))))

/-- The coordinates of `x ⊗ (y ⊗ X)`. -/
def cabCoord₄ (x y : WireTree) : R.idx (R.evalTree x ⊗ (R.evalTree y ⊗ X)) ≃ x.Idx q × (y.Idx q × Wd) :=
  (R.tensorEquiv _ _).trans ((R.treeEquiv x).prodCongr ((R.tensorEquiv _ _).trans ((R.treeEquiv y).prodCongr ζ)))

/-- The inverse tree equivalence of a tensor of trees splits into the inverse tree equivalences. -/
theorem treeEquiv_tensor_symm (x y : WireTree) (i : x.Idx q) (j : y.Idx q) :
    (R.treeEquiv (.tensor x y)).symm (i, j) =
      (R.tensorEquiv _ _).symm ((R.treeEquiv x).symm i, (R.treeEquiv y).symm j) := rfl

/-- The inverse of the first cable coordinate map sends `((w, i), j)` to the index built from `ζ⁻¹
    w` and the tree indices of `i` and `j`, grouped as `((w, i), j)`. -/
theorem cabCoord₁_symm (x y : WireTree) (w : Wd) (i : x.Idx q) (j : y.Idx q) :
    (R.cabCoord₁ ζ x y).symm ((w, i), j) =
      (R.tensorEquiv _ _).symm ((R.tensorEquiv _ _).symm (ζ.symm w, (R.treeEquiv x).symm i), (R.treeEquiv y).symm j) :=
  rfl

/-- The inverse of the second cable coordinate map sends `((i, w), j)` to the index built from the
    tree index of `i`, `ζ⁻¹ w` and the tree index of `j`, grouped as `((i, w), j)`. -/
theorem cabCoord₂_symm (x y : WireTree) (w : Wd) (i : x.Idx q) (j : y.Idx q) :
    (R.cabCoord₂ ζ x y).symm ((i, w), j) =
      (R.tensorEquiv _ _).symm ((R.tensorEquiv _ _).symm ((R.treeEquiv x).symm i, ζ.symm w), (R.treeEquiv y).symm j) :=
  rfl

/-- The inverse of the third cable coordinate map sends `(i, (w, j))` to the index built from the
    tree index of `i`, `ζ⁻¹ w` and the tree index of `j`, grouped as `(i, (w, j))`. -/
theorem cabCoord₃_symm (x y : WireTree) (w : Wd) (i : x.Idx q) (j : y.Idx q) :
    (R.cabCoord₃ ζ x y).symm (i, (w, j)) =
      (R.tensorEquiv _ _).symm ((R.treeEquiv x).symm i, (R.tensorEquiv _ _).symm (ζ.symm w, (R.treeEquiv y).symm j)) :=
  rfl

/-- The inverse of the fourth cable coordinate map sends `(i, (j, w))` to the index built from the
    tree indices of `i` and `j` and `ζ⁻¹ w`, grouped as `(i, (j, w))`. -/
theorem cabCoord₄_symm (x y : WireTree) (w : Wd) (i : x.Idx q) (j : y.Idx q) :
    (R.cabCoord₄ ζ x y).symm (i, (j, w)) =
      (R.tensorEquiv _ _).symm ((R.treeEquiv x).symm i, (R.tensorEquiv _ _).symm ((R.treeEquiv y).symm j, ζ.symm w)) :=
  rfl

/-- The cable reading of the first associator is the reindexing by the reassociation. -/
theorem cabRead_assoc₁ (x y : WireTree) :
    (R.read (α_ X (R.evalTree x) (R.evalTree y)).inv).submatrix
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₁ ζ x y).symm)
        (fun p : (oneSlotPt S × Wd) × (x.Idx q × y.Idx q) =>
          (p.1.1, (R.tensorEquiv _ _).symm (ζ.symm p.1.2, (R.treeEquiv (.tensor x y)).symm p.2))) =
      (1 : Matrix (oneSlotPt S × ((Wd × x.Idx q) × y.Idx q)) (oneSlotPt S × ((Wd × x.Idx q) × y.Idx q)) ℂ).submatrix
        id (fun p : (oneSlotPt S × Wd) × (x.Idx q × y.Idx q) => (p.1.1, ((p.1.2, p.2.1), p.2.2))) := by
  rw [R.read_assoc_inv]
  ext ⟨a, ⟨w, i⟩, j⟩ ⟨⟨a', w'⟩, i', j'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl,
    R.treeEquiv_tensor_symm, R.cabCoord₁_symm, Equiv.apply_symm_apply]
  simp [Matrix.one_apply, Prod.ext_iff, and_assoc]

variable {π}

/-- The cable reading of a right whiskering by acting passages is the reindexed tensor with the
identity. -/
theorem cabRead_whiskerRight (hπ : ∀ b, R.act (π b)) (x y : WireTree) :
    (R.read (R.cab π x ▷ R.evalTree y)).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₂ ζ x y).symm)
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₁ ζ x y).symm) =
      Fine.rtensorMat ((R.cabRead ζ π x).submatrix id
        (fun r : oneSlotPt S × (Wd × x.Idx q) => ((r.1, r.2.1), r.2.2))) (y.Idx q) := by
  rw [R.read_whiskerRight (R.cab_act hπ x)]
  ext ⟨a, ⟨i, w⟩, j⟩ ⟨a', ⟨w', i'⟩, j'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl,
    R.cabCoord₂_symm, R.cabCoord₁_symm, Equiv.apply_symm_apply, Fine.rtensorMat, Matrix.of_apply, cabRead]
  simp [Matrix.one_apply]

/-- The cable reading of the second associator is the reindexing by the reassociation. -/
theorem cabRead_assoc₂ (x y : WireTree) :
    (R.read (α_ (R.evalTree x) X (R.evalTree y)).hom).submatrix
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₃ ζ x y).symm)
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₂ ζ x y).symm) =
      (1 : Matrix (oneSlotPt S × (x.Idx q × (Wd × y.Idx q))) (oneSlotPt S × (x.Idx q × (Wd × y.Idx q))) ℂ).submatrix
        id (fun r : oneSlotPt S × ((x.Idx q × Wd) × y.Idx q) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) := by
  rw [R.read_assoc]
  ext ⟨a, i, w, j⟩ ⟨a', ⟨i', w'⟩, j'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl,
    R.cabCoord₃_symm, R.cabCoord₂_symm, Equiv.apply_symm_apply]
  simp [Matrix.one_apply, Prod.ext_iff, and_assoc]

/-- The cable reading of a left whiskering by acting passages is the reindexed tensor with the
identity. -/
theorem cabRead_whiskerLeft (hπ : ∀ b, R.act (π b)) (x y : WireTree) :
    (R.read (R.evalTree x ◁ R.cab π y)).submatrix ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₄ ζ x y).symm)
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₃ ζ x y).symm) =
      Fine.ltensorMat (wireTreePass S x) ((R.cabRead ζ π y).submatrix id
        (fun r : oneSlotPt S × (Wd × y.Idx q) => ((r.1, r.2.1), r.2.2))) := by
  rw [R.read_whiskerLeft _ (R.cab_act hπ y), R.pass_tree x]
  ext ⟨a, i, j, w⟩ ⟨a', i', w', j'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl,
    R.cabCoord₄_symm, R.cabCoord₃_symm, Equiv.apply_symm_apply, Fine.ltensorMat_apply, cabRead]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, Matrix.submatrix_apply, Prod.map_apply, id,
    Equiv.apply_symm_apply]
  exact Fintype.sum_equiv (R.treeEquiv x) _ _ fun _ => rfl

/-- The cable reading of the third associator is the reindexing by the reassociation. -/
theorem cabRead_assoc₃ (x y : WireTree) :
    (R.read (α_ (R.evalTree x) (R.evalTree y) X).inv).submatrix
        (fun p : oneSlotPt S × ((x.Idx q × y.Idx q) × Wd) =>
          (p.1, (R.tensorEquiv _ _).symm ((R.treeEquiv (.tensor x y)).symm p.2.1, ζ.symm p.2.2)))
        ((Equiv.refl (oneSlotPt S)).prodCongr (R.cabCoord₄ ζ x y).symm) =
      (1 : Matrix (oneSlotPt S × ((x.Idx q × y.Idx q) × Wd)) (oneSlotPt S × ((x.Idx q × y.Idx q) × Wd)) ℂ).submatrix
        id (fun r : oneSlotPt S × (x.Idx q × (y.Idx q × Wd)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) := by
  rw [R.read_assoc_inv]
  ext ⟨a, ⟨i, j⟩, w⟩ ⟨a', i', j', w'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodCongr_apply, Equiv.coe_refl,
    R.treeEquiv_tensor_symm, R.cabCoord₄_symm, Equiv.apply_symm_apply]
  simp [Matrix.one_apply, Prod.ext_iff, and_assoc]

/-- **The reading of the passage through a tensor product of trees**, through the coherence maps and the two tensor
rules. -/
theorem cabRead_tensor (hπ : ∀ b, R.act (π b)) (x y : WireTree) :
    R.cabRead ζ π (.tensor x y) =
      (1 : Matrix (oneSlotPt S × ((x.Idx q × y.Idx q) × Wd)) (oneSlotPt S × ((x.Idx q × y.Idx q) × Wd)) ℂ).submatrix
          id (fun r : oneSlotPt S × (x.Idx q × (y.Idx q × Wd)) => (r.1, ((r.2.1, r.2.2.1), r.2.2.2))) *
        Fine.ltensorMat (wireTreePass S x) ((R.cabRead ζ π y).submatrix id
          (fun r : oneSlotPt S × (Wd × y.Idx q) => ((r.1, r.2.1), r.2.2))) *
        (1 : Matrix (oneSlotPt S × (x.Idx q × (Wd × y.Idx q))) (oneSlotPt S × (x.Idx q × (Wd × y.Idx q))) ℂ).submatrix
          id (fun r : oneSlotPt S × ((x.Idx q × Wd) × y.Idx q) => (r.1, (r.2.1.1, (r.2.1.2, r.2.2)))) *
        Fine.rtensorMat ((R.cabRead ζ π x).submatrix id
          (fun r : oneSlotPt S × (Wd × x.Idx q) => ((r.1, r.2.1), r.2.2))) (y.Idx q) *
        (1 : Matrix (oneSlotPt S × ((Wd × x.Idx q) × y.Idx q)) (oneSlotPt S × ((Wd × x.Idx q) × y.Idx q)) ℂ).submatrix
          id (fun p : (oneSlotPt S × Wd) × (x.Idx q × y.Idx q) => (p.1.1, ((p.1.2, p.2.1), p.2.2))) := by
  rw [← R.cabRead_assoc₃ ζ x y, ← R.cabRead_whiskerLeft ζ hπ x y, ← R.cabRead_assoc₂ ζ x y,
    ← R.cabRead_whiskerRight ζ hπ x y, ← R.cabRead_assoc₁ ζ x y]
  simp only [Matrix.submatrix_mul_equiv]
  have a₁ := R.act_assoc_inv X (R.evalTree x) (R.evalTree y)
  have a₂ := R.act_whiskerRight (R.cab_act hπ x) (R.evalTree y)
  have a₃ := R.act_assoc (R.evalTree x) X (R.evalTree y)
  have a₄ := R.act_whiskerLeft (R.evalTree x) (R.cab_act hπ y)
  have a₅ := R.act_assoc_inv (R.evalTree x) (R.evalTree y) X
  rw [← R.read_comp a₄ a₅, ← R.read_comp a₃ (R.act_comp a₄ a₅), ← R.read_comp a₂ (R.act_comp a₃ (R.act_comp a₄ a₅)),
    ← R.read_comp a₁ (R.act_comp a₂ (R.act_comp a₃ (R.act_comp a₄ a₅)))]
  rfl

/-- **The reading of the cabled passage of a lifted word through a tree of letters** (Lemma 15.17 of the base
change: the passage of a lift through an original word is the ordinary passage of its bundle; Lemma 13.19, cabling):
when the passages through the letters read, after the points are moved forward across the letter, as the given
passages `pA` of the opened word, the points moved forward across the tree turn the reading of the cabled passage into
the passage of the opened word through the tree cabled from `pA`. -/
theorem cab_read (hπ : ∀ b, R.act (π b))
    (pA : Bool → Matrix (Fin q × (oneSlotPt S × Wd)) ((oneSlotPt S × Wd) × Fin q) ℂ)
    (hpA : ∀ b, pA b = Fine.passInMat (wireTreePass S (.letter b)) Wd * R.cabRead ζ π (.letter b)) :
    ∀ x : WireTree, Fine.passInMat (wireTreePass S x) Wd * R.cabRead ζ π x = treeCable pA x
  | .unit => by
    have e : R.read (R.cab π .unit) = R.read (U := X) (V := R.evalTree .unit ⊗ X) (λ_ X).inv *
        R.read (U := X ⊗ R.evalTree .unit) (V := X) (ρ_ X).hom :=
      R.read_comp (R.act_rightUnitor X) (R.act_leftUnitor_inv X)
    have hl : R.read (U := X) (V := R.evalTree .unit ⊗ X) (λ_ X).inv =
        (1 : Matrix (oneSlotPt S × R.idx X) (oneSlotPt S × R.idx X) ℂ).submatrix
          (Prod.map id fun x => (R.tensorEquiv (R.evalTree .unit) X x).2) id := R.read_leftUnitor_inv X
    have hr : R.read (U := X ⊗ R.evalTree .unit) (V := X) (ρ_ X).hom =
        (1 : Matrix (oneSlotPt S × R.idx X) (oneSlotPt S × R.idx X) ℂ).submatrix id
          (Prod.map id fun x => (R.tensorEquiv X (R.evalTree .unit) x).1) := R.read_rightUnitor X
    have hl' : ∀ i j, R.read (U := X) (V := R.evalTree .unit ⊗ X) (λ_ X).inv i j =
        if (i.1, (R.tensorEquiv (R.evalTree .unit) X i.2).2) = j then 1 else 0 := fun i j => by
      rw [hl, Matrix.submatrix_apply, Matrix.one_apply]
      rfl
    have hr' : ∀ i j, R.read (U := X ⊗ R.evalTree .unit) (V := X) (ρ_ X).hom i j =
        if i = (j.1, (R.tensorEquiv X (R.evalTree .unit) j.2).1) then 1 else 0 := fun i j => by
      rw [hr, Matrix.submatrix_apply, Matrix.one_apply]
      rfl
    have hU : R.cabRead ζ π .unit = (1 : Matrix (oneSlotPt S × (Unit × Wd)) (oneSlotPt S × (Unit × Wd)) ℂ).submatrix
        id (fun p : (oneSlotPt S × Wd) × Unit => (p.1.1, ((), p.1.2))) := by
      ext ⟨a, u, w⟩ ⟨⟨a', w'⟩, u'⟩
      unfold cabRead
      rw [Matrix.submatrix_apply, e, Matrix.mul_apply]
      simp only [hl', hr', Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (a, ζ.symm w)]
      · simp [Matrix.one_apply, Prod.ext_iff]
      · intro b _ hb
        simp only [Ne.symm hb, ite_false, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hU]
    exact passInMat_literal_unit
  | .letter b => (hpA b).symm
  | .tensor x y => by
    rw [R.cabRead_tensor ζ hπ x y]
    exact cable_tensor_step (wireTreePass S x) (wireTreePass S y) (wireTreePass_unitary S x).2 _ _ _ _
      (cab_read hπ pA hpA x) (cab_read hπ pA hpA y)

end CabRead

end OnePairRead

end SymPlGH.Evaluation.Odd.Record
