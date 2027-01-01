module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellTwoSlot
public import SymPlGH.Evaluation.Odd.Record.PinCable

/-!
# The reading of the new codes of the cell over two independent slot pairs

In the proof of Lemma 15.17, the relative crossing of Lemma 15.16 between `X^1` and `Y^2` is carried through the
product of the bundles, as the passage of the first object through the physical word restricted to the
realisation of the second, and both commute with the change of base and with the equality restriction of
slots; a lift `X` is realised at the first pair of slots of `K` as `X^1 := F_B(U X)` with the opened
`A`-actions, and at the second as `X^2 := F_A(U X)`; the inverse passages turn the old unitary into the
unitary `X_ ⊗ Y_ → U_K(X^1 ⊗_K Y^2)`; Lemma 15.16 (lifts at independent slot pairs commute).

A reading over two independent slot pairs (`KPairRead`) reads the maps of a category whose objects include the words
of a reading at one pair (`OnePairRead`), with the two pairs of pins first. A map of words is placed at the first pair
(`KPairRead.place`): the pins of the second pair pass behind the word and back. A map of the second factor of a tensor
product is read at the second pair beside the first factor (`KPairRead.beside`, the pins of the second pair moved
back across the first factor), or in front of a second factor (`KPairRead.beside'`).

A new code realized on the word of a list of letters `W`, `Wᵛ` (`RealizedCode`) has its range, its projection and its
passages through the letters as actual maps of the word, read at the pair as the data of the opened word. The cable
of the opened word of one code through a passive word (`PassiveWord`: a tree of letters with the carrier of the outer
codes on it) is the crossing placed at the first pair, read through the base change and the inverse passages
(`passive_cable`); a map between passive words commuting with the crossing at independent slot pairs therefore
intertwines the cables (`passive_intertwines`). On the word of the second code this gives the cross laws at its range
and its projection (`range_intertwines`, `proj_intertwines`); on the word followed by a letter and the letter followed
by the word, with the pins exchanged with the letter, the cross law at the letters of the left shore
(`passL_intertwines`). The product of a realized code as a map of its word is `RealizedMul`.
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
  {S : ChargedSupportInputs D period pair}

/-- **A reading over two independent slot pairs** of the words of a reading at one pair (the proof of Lemma 15.17;
Lemma 15.16): a category with the words among its objects, its actual maps, the coordinates of its objects (those of a
word: the two pairs of pins and the coordinates of the word), and the reading of its maps, multiplicative on actual
maps. A map of words is placed at the first pair, the pins of the second pair passing behind the word and back; a map
of the second factor of a tensor product is read at the second pair, beside the first factor (its pins moved back
across the first factor) or in front of a second factor. -/
structure KPairRead (R : OnePairRead S) where
  /-- The category read. -/
  K : Type
  [cat : Category K]
  /-- The words. -/
  obj : R.𝒜 → K
  /-- The actual maps. -/
  act : ∀ {X Y : K}, (X ⟶ Y) → Prop
  /-- The coordinates of an object. -/
  idx : K → Type
  [fin : ∀ X, Fintype (idx X)]
  [dec : ∀ X, DecidableEq (idx X)]
  /-- The coordinates of a word: the pins of the two pairs and the coordinates of the word. -/
  coord : ∀ U : R.𝒜, idx (obj U) ≃ (oneSlotPt S × oneSlotPt S) × R.idx U
  /-- The reading of a map. -/
  read : ∀ {X Y : K}, (X ⟶ Y) → Matrix (idx Y) (idx X) ℂ
  read_comp : ∀ {X Y Z : K} (f : X ⟶ Y) (g : Y ⟶ Z), act f → act g → read (f ≫ g) = read g * read f
  /-- A map of words placed at the first pair. -/
  place : ∀ {U V : R.𝒜}, (U ⟶ V) → (obj U ⟶ obj V)
  act_place : ∀ {U V : R.𝒜} {g : U ⟶ V}, R.act g → act (place g)
  read_place : ∀ {U V : R.𝒜} (g : U ⟶ V), R.act g →
    (read (place g)).submatrix (coord V).symm (coord U).symm =
      (pinBehind (R.pass V))ᴴ * (R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pinBehind (R.pass U)
  /-- A map of the second factor read at the second pair beside the first factor. -/
  beside : ∀ (U : R.𝒜) {T T' : R.𝒜}, (T ⟶ T') → (obj (U ⊗ T) ⟶ obj (U ⊗ T'))
  act_beside : ∀ (U : R.𝒜) {T T' : R.𝒜} {h : T ⟶ T'}, R.act h → act (beside U h)
  read_beside : ∀ (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T'), R.act h →
    (read (beside U h)).submatrix (fun p => (coord (U ⊗ T')).symm (p.1, (R.tensorEquiv U T').symm p.2))
        (fun p => (coord (U ⊗ T)).symm (p.1, (R.tensorEquiv U T).symm p.2)) =
      pinChange (Wt := R.idx T') (R.pass U) *
          ((1 : Matrix (oneSlotPt S × R.idx U) (oneSlotPt S × R.idx U) ℂ) ⊗ₖ R.read h) *
        (pinChange (Wt := R.idx T) (R.pass U))ᴴ
  /-- A map of the first factor read at the second pair in front of the second factor. -/
  beside' : ∀ (U : R.𝒜) {T T' : R.𝒜}, (T ⟶ T') → (obj (T ⊗ U) ⟶ obj (T' ⊗ U))
  act_beside' : ∀ (U : R.𝒜) {T T' : R.𝒜} {h : T ⟶ T'}, R.act h → act (beside' U h)
  read_beside' : ∀ (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T'), R.act h →
    (read (beside' U h)).submatrix (fun p => (coord (T' ⊗ U)).symm (p.1, (R.tensorEquiv T' U).symm p.2))
        (fun p => (coord (T ⊗ U)).symm (p.1, (R.tensorEquiv T U).symm p.2)) =
      (((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read h) ⊗ₖ (1 : Matrix (R.idx U) (R.idx U) ℂ)).submatrix
        (fun p : (oneSlotPt S × oneSlotPt S) × (R.idx T' × R.idx U) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
        (fun p : (oneSlotPt S × oneSlotPt S) × (R.idx T × R.idx U) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))

attribute [instance] KPairRead.cat KPairRead.fin KPairRead.dec

namespace KPairRead

variable {R : OnePairRead S} (Kp : KPairRead R)

/-- **The reading over two slot pairs as a reading of a category.** -/
def model : ReadModel where
  W := Kp.K
  act := Kp.act
  idx := Kp.idx
  read := Kp.read
  read_comp := Kp.read_comp

end KPairRead

/-! ### The words of the codes -/

section Words

variable (S)

/-- **The coordinates of the tree of a list are those of a word equal to the word of the list.** -/
def treeWordEquiv (l : List Bool) {w : List (Fin (Charged.dLetters period))} (h : w = wireKept period l) :
    (WireTree.ofList l).Idx q ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) w :=
  (ofListEquiv (q := q) period l).trans (Equiv.cast (congrArg (WordIdx (fun _ : Fin (Charged.dLetters period) => q))
    h.symm))

/-- The passage of the one-slot algebra through the tree of a list is its passage through a word equal to the word of
the list. -/
theorem wireTreePass_word (l : List Bool) {w : List (Fin (Charged.dLetters period))} (h : w = wireKept period l) :
    wireTreePass S (WireTree.ofList l) =
      (pairPassage (oldWordCarrier S w)).submatrix (Prod.map ⇑(treeWordEquiv (q := q) l h) id)
        (Prod.map id ⇑(treeWordEquiv (q := q) l h)) := by
  subst h
  rw [wireTreePass_ofList]
  rfl

variable {S}

/-- The passage of an object through the tree of a list is its passage through a word equal to the word of the
list. -/
theorem treeCable_word {K : Type} [Fintype K] [DecidableEq K]
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ)
    (pA : Bool → Matrix (Fin q × K) (K × Fin q) ℂ) (hpA : ∀ b, pA b = f (wireDLetter period b)) (l : List Bool)
    {w : List (Fin (Charged.dLetters period))} (h : w = wireKept period l) :
    treeCable pA (WireTree.ofList l) =
      (listCable f w).submatrix (Prod.map ⇑(treeWordEquiv (q := q) l h) id)
        (Prod.map id ⇑(treeWordEquiv (q := q) l h)) := by
  subst h
  rw [treeCable_ofList f pA hpA l]
  rfl

/-- **The coordinates of the word of a list in a reading at one pair are those of a word equal to the word of the
list.** -/
def wireWordCoords (R : OnePairRead S) (l : List Bool) {w : List (Fin (Charged.dLetters period))}
    (h : w = wireKept period l) : R.idx (R.wire l) ≃ WordIdx (fun _ : Fin (Charged.dLetters period) => q) w :=
  (R.treeEquiv (WireTree.ofList l)).trans (treeWordEquiv (q := q) l h)

/-- **The passage of the points of the pair past the word of a list is the passage of the one-slot algebra through a
word equal to the word of the list.** -/
theorem pass_wireWordCoords (R : OnePairRead S) (l : List Bool) {w : List (Fin (Charged.dLetters period))}
    (h : w = wireKept period l) :
    (R.pass (R.wire l)).submatrix (Prod.map (wireWordCoords R l h).symm id) (Prod.map id (wireWordCoords R l h).symm) =
      pairPassage (oldWordCarrier S w) := by
  rw [R.pass_tree, wireTreePass_word S l h]
  ext ⟨x, a⟩ ⟨a', x'⟩
  simp [wireWordCoords]

end Words

/-! ### The readings over two slot pairs in the coordinates of the words -/

section Coords

/-- The product of two equivalences acts componentwise. -/
theorem coe_equiv_prodCongr {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    ⇑(e₁.prodCongr e₂) = Prod.map ⇑e₁ ⇑e₂ :=
  rfl

/-- Reindexing a product of three matrices along equivalences in the middle reindexes its factors. -/
theorem submatrix_mul_mul_equiv {l m n o l' m' n' o' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (M₁ : Matrix l m ℂ) (M₂ : Matrix m n ℂ) (M₃ : Matrix n o ℂ) (e₁ : l' → l) (e₂ : m' ≃ m) (e₃ : n' ≃ n)
    (e₄ : o' → o) :
    (M₁ * M₂ * M₃).submatrix e₁ e₄ = M₁.submatrix e₁ e₂ * M₂.submatrix e₂ e₃ * M₃.submatrix e₃ e₄ := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The second pins moved behind a word, in other coordinates of the word. -/
theorem pinBehind_submatrix {W W' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (c : Matrix (W × A) (A × W) ℂ) (e : W' ≃ W) :
    (pinBehind c).submatrix (Prod.map (Prod.map id e) id) (Prod.map id e) =
      pinBehind (c.submatrix (Prod.map e id) (Prod.map id e)) := by
  ext ⟨⟨a, w⟩, a'⟩ ⟨⟨b, b'⟩, w'⟩
  simp [pinBehind, Matrix.kroneckerMap_apply]

/-- The base change of two opened words, in other coordinates of the words. -/
theorem pinChange_submatrix {Ws Ws' Wt Wt' : Type} [Fintype Ws] [DecidableEq Ws] [Fintype Ws'] [DecidableEq Ws']
    [Fintype Wt] [DecidableEq Wt] [Fintype Wt'] [DecidableEq Wt'] (cS : Matrix (Ws × A) (A × Ws) ℂ)
    (es : Ws' ≃ Ws) (et : Wt' ≃ Wt) :
    (pinChange (Wt := Wt) cS).submatrix (Prod.map id (Prod.map es et)) (Prod.map (Prod.map id es) (Prod.map id et)) =
      pinChange (Wt := Wt') (cS.submatrix (Prod.map es id) (Prod.map id es)) := by
  ext ⟨⟨a, a'⟩, w, v⟩ ⟨⟨b, w'⟩, b', v'⟩
  simp [pinChange, Matrix.kroneckerMap_apply, Matrix.one_apply, et.apply_eq_iff_eq]

/-- A map beside the identity, in other coordinates. -/
theorem kron_one_submatrix_map {X X' Y Y' Z : Type} [DecidableEq Z] (M : Matrix X Y ℂ) (e : X' → X) (f : Y' → Y) :
    (M ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Prod.map e id) (Prod.map f id) = M.submatrix e f ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨x, z⟩ ⟨y, z'⟩
  simp [Matrix.kroneckerMap_apply]

/-- The points moved forward across a word, in other coordinates of the word. -/
theorem passInMat_submatrix {Z Z' Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype Y]
    [DecidableEq Y] (c : Matrix (Z × A) (A × Z) ℂ) (e : Z' ≃ Z) :
    Fine.passInMat (c.submatrix (Prod.map e id) (Prod.map id e)) Y =
      (Fine.passInMat c Y).submatrix (Prod.map e id) (Prod.map id (Prod.map e id)) := by
  ext ⟨z, a, y⟩ ⟨a', z', y'⟩
  simp [Fine.passInMat]

/-- Reindexing the rows of two matrices along a bijection of a factor leaves their product `Mᴴ N` unchanged. -/
theorem gram_submatrix_prodMap {X X' Y C C' E E' : Type} [Fintype X] [Fintype X'] [Fintype Y] (M : Matrix (X × Y) C ℂ)
    (N : Matrix (X × Y) E ℂ) (ξ : X' ≃ X) (f : C' → C) (g : E' → E) :
    (M.submatrix (Prod.map ξ id) f)ᴴ * N.submatrix (Prod.map ξ id) g = (Mᴴ * N).submatrix f g := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (ξ.prodCongr (Equiv.refl Y)) _ _ (fun _ => rfl)

/-- Conjugating by matrices reindexed on their rows along equivalences reindexes the middle factor. -/
theorem submatrix_equiv_conj {k k' m m' n n' : Type} [Fintype k] [Fintype k'] [Fintype m] [Fintype m']
    (M : Matrix m n ℂ) (X : Matrix k k' ℂ) (M' : Matrix m' n' ℂ) (e : k ≃ m) (e' : k' ≃ m') :
    (M.submatrix e id)ᴴ * X * M'.submatrix e' id = Mᴴ * X.submatrix e.symm e'.symm * M' := by
  have hX : X = (X.submatrix e.symm e'.symm).submatrix e e' := by
    rw [Matrix.submatrix_submatrix]
    simp
  rw [Matrix.conjTranspose_submatrix, hX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  simp only [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Function.id_comp]

/-- Moving the first pins back across the second opened word is unitary. -/
theorem pinsBack_unitary {Ws Wt : Type} [Fintype Ws] [DecidableEq Ws] [Fintype Wt] [DecidableEq Wt]
    (pT : Matrix ((A × Wt) × A) (A × (A × Wt)) ℂ) (hpT : pTᴴ * pT = 1) :
    pinsBack (Ws := Ws) pT * (pinsBack (Ws := Ws) pT)ᴴ = 1 := by
  let E : (A × Wt) × (A × Ws) ≃ ((A × Wt) × A) × Ws :=
    { toFun := fun p => ((p.1, p.2.1), p.2.2)
      invFun := fun p => (p.1.1, (p.1.2, p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have e1 : pinsBack (Ws := Ws) pT = (pTᴴ ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix
      (fun p : (A × A) × (Wt × Ws) => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) E := rfl
  rw [e1, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hpT, Matrix.one_mul,
    Matrix.one_kronecker_one]
  ext ⟨⟨a, b⟩, t, w⟩ ⟨⟨a', b'⟩, t', w'⟩
  simp [Matrix.one_apply, Prod.ext_iff, and_assoc]

/-- A map beside the pins, read with its source reassociated, against a matrix reindexed on its rows by the same
reassociation. -/
theorem kron_reassoc_mul {Ws Wt R' N : Type} [Fintype Ws] [DecidableEq Ws] [Fintype Wt] [DecidableEq Wt]
    (X : Matrix R' ((A × Ws) × Wt) ℂ) (Q : Matrix (((A × Ws) × Wt) × A) N ℂ) :
    (X.submatrix id (fun p : A × (Ws × Wt) => ((p.1, p.2.1), p.2.2)) ⊗ₖ (1 : Matrix A A ℂ)) *
        Q.submatrix (fun p : (A × (Ws × Wt)) × A => (((p.1.1, p.1.2.1), p.1.2.2), p.2)) id =
      (X ⊗ₖ (1 : Matrix A A ℂ)) * Q := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  exact Fintype.sum_equiv (((Equiv.prodAssoc A Ws Wt).symm).prodCongr (Equiv.refl A)) _ _ (fun _ => rfl)

end Coords

namespace KPairRead

variable {R : OnePairRead S} (Kp : KPairRead R)

/-- **The coordinates of a tensor product of two words**, through coordinates of the two words. -/
def tensorCoord (U V : R.𝒜) {Wu Wv : Type} (eU : R.idx U ≃ Wu) (eV : R.idx V ≃ Wv) :
    Kp.idx (Kp.obj (U ⊗ V)) ≃ (oneSlotPt S × oneSlotPt S) × (Wu × Wv) :=
  (Kp.coord (U ⊗ V)).trans ((Equiv.refl _).prodCongr ((R.tensorEquiv U V).trans (eU.prodCongr eV)))

end KPairRead

namespace OnePairRead

variable (R : OnePairRead S)

/-- The passage of the points of the pair past a word, in coordinates of the word. -/
def passIn {U : R.𝒜} {W : Type} (e : R.idx U ≃ W) : Matrix (W × oneSlotPt S) (oneSlotPt S × W) ℂ :=
  (R.pass U).submatrix (Prod.map e.symm id) (Prod.map id e.symm)

/-- The passage of the points of the pair past a tensor product of words, in coordinates of the two words. -/
theorem passIn_tensor (U V : R.𝒜) {Wu Wv : Type} [Fintype Wu] [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv]
    (eU : R.idx U ≃ Wu) (eV : R.idx V ≃ Wv) :
    R.passIn ((R.tensorEquiv U V).trans (eU.prodCongr eV)) =
      successiveCarrierPassage (R.passIn eU) (R.passIn eV) := by
  unfold passIn
  rw [R.pass_tensor, successiveCarrierPassage_submatrix, Matrix.submatrix_submatrix]
  ext ⟨⟨u, v⟩, a⟩ ⟨a', u', v'⟩
  simp

end OnePairRead

namespace KPairRead

variable {R : OnePairRead S} (Kp : KPairRead R)

/-- **A map of a tensor product of two words placed at the first pair**, in coordinates of the two words: the pins of
the second pair pass behind the words and back. -/
theorem read_place_coords {U V : R.𝒜} (g : U ⊗ V ⟶ V ⊗ U) (hg : R.act g) {Wu Wv : Type} [Fintype Wu]
    [DecidableEq Wu] [Fintype Wv] [DecidableEq Wv] (eU : R.idx U ≃ Wu) (eV : R.idx V ≃ Wv) :
    (Kp.read (Kp.place g)).submatrix (Kp.tensorCoord V U eV eU).symm (Kp.tensorCoord U V eU eV).symm =
      (pinBehind (successiveCarrierPassage (R.passIn eV) (R.passIn eU)))ᴴ *
        ((R.read g).submatrix (Prod.map id ((R.tensorEquiv V U).trans (eV.prodCongr eU)).symm)
            (Prod.map id ((R.tensorEquiv U V).trans (eU.prodCongr eV)).symm) ⊗ₖ
          (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
        pinBehind (successiveCarrierPassage (R.passIn eU) (R.passIn eV)) := by
  have h := Kp.read_place g hg
  have e1 : (Kp.read (Kp.place g)).submatrix (Kp.tensorCoord V U eV eU).symm (Kp.tensorCoord U V eU eV).symm =
      ((Kp.read (Kp.place g)).submatrix (Kp.coord (V ⊗ U)).symm (Kp.coord (U ⊗ V)).symm).submatrix
        (Prod.map id ((R.tensorEquiv V U).trans (eV.prodCongr eU)).symm)
        (Prod.map id ((R.tensorEquiv U V).trans (eU.prodCongr eV)).symm) := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [e1, h, submatrix_mul_mul_equiv _ _ _ _
      (((Equiv.refl _).prodCongr ((R.tensorEquiv V U).trans (eV.prodCongr eU)).symm).prodCongr (Equiv.refl _))
      (((Equiv.refl _).prodCongr ((R.tensorEquiv U V).trans (eU.prodCongr eV)).symm).prodCongr (Equiv.refl _)),
    ← Matrix.conjTranspose_submatrix]
  simp only [coe_equiv_prodCongr, Equiv.coe_refl]
  rw [pinBehind_submatrix, pinBehind_submatrix, kron_one_submatrix_map]
  congr 2
  · exact congrArg (fun c => (pinBehind c)ᴴ) (R.passIn_tensor V U eV eU)
  · exact R.passIn_tensor U V eU eV

/-- **A map of the second factor read at the second pair beside the first factor**, in coordinates of the words:
the base change conjugate of the map beside the first opened word. -/
theorem read_beside_coords (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T') (hh : R.act h) {Wu Wt Wt' : Type} [Fintype Wu]
    [DecidableEq Wu] [Fintype Wt] [DecidableEq Wt] [Fintype Wt'] [DecidableEq Wt'] (eU : R.idx U ≃ Wu)
    (eT : R.idx T ≃ Wt) (eT' : R.idx T' ≃ Wt') :
    (Kp.read (Kp.beside U h)).submatrix (Kp.tensorCoord U T' eU eT').symm (Kp.tensorCoord U T eU eT).symm =
      pinChange (Wt := Wt') (R.passIn eU) *
          ((1 : Matrix (oneSlotPt S × Wu) (oneSlotPt S × Wu) ℂ) ⊗ₖ
            (R.read h).submatrix (Prod.map id eT'.symm) (Prod.map id eT.symm)) *
        (pinChange (Wt := Wt) (R.passIn eU))ᴴ := by
  have e1 : (Kp.read (Kp.beside U h)).submatrix (Kp.tensorCoord U T' eU eT').symm (Kp.tensorCoord U T eU eT).symm =
      ((Kp.read (Kp.beside U h)).submatrix
        (fun p => (Kp.coord (U ⊗ T')).symm (p.1, (R.tensorEquiv U T').symm p.2))
        (fun p => (Kp.coord (U ⊗ T)).symm (p.1, (R.tensorEquiv U T).symm p.2))).submatrix
          (Prod.map id (Prod.map eU.symm eT'.symm)) (Prod.map id (Prod.map eU.symm eT.symm)) := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [e1, Kp.read_beside U h hh, submatrix_mul_mul_equiv _ _ _ _
      (((Equiv.refl _).prodCongr eU.symm).prodCongr ((Equiv.refl _).prodCongr eT'.symm))
      (((Equiv.refl _).prodCongr eU.symm).prodCongr ((Equiv.refl _).prodCongr eT.symm)),
    ← Matrix.conjTranspose_submatrix]
  simp only [coe_equiv_prodCongr, Equiv.coe_refl]
  rw [pinChange_submatrix, pinChange_submatrix]
  congr 2
  ext ⟨⟨a, u⟩, a', t⟩ ⟨⟨b, u'⟩, b', t'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eU.symm.injective.eq_iff]

/-- **A map of the first factor read at the second pair in front of the second factor**, in coordinates of the
words. -/
theorem read_beside'_coords (U : R.𝒜) {T T' : R.𝒜} (h : T ⟶ T') (hh : R.act h) {Wu Wt Wt' : Type} [Fintype Wu]
    [DecidableEq Wu] [Fintype Wt] [DecidableEq Wt] [Fintype Wt'] [DecidableEq Wt'] (eU : R.idx U ≃ Wu)
    (eT : R.idx T ≃ Wt) (eT' : R.idx T' ≃ Wt') :
    (Kp.read (Kp.beside' U h)).submatrix (Kp.tensorCoord T' U eT' eU).symm (Kp.tensorCoord T U eT eU).symm =
      (((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
          (R.read h).submatrix (Prod.map id eT'.symm) (Prod.map id eT.symm)) ⊗ₖ (1 : Matrix Wu Wu ℂ)).submatrix
        (fun p : (oneSlotPt S × oneSlotPt S) × (Wt' × Wu) => ((p.1.1, (p.1.2, p.2.1)), p.2.2))
        (fun p : (oneSlotPt S × oneSlotPt S) × (Wt × Wu) => ((p.1.1, (p.1.2, p.2.1)), p.2.2)) := by
  have e1 : (Kp.read (Kp.beside' U h)).submatrix (Kp.tensorCoord T' U eT' eU).symm (Kp.tensorCoord T U eT eU).symm =
      ((Kp.read (Kp.beside' U h)).submatrix
        (fun p => (Kp.coord (T' ⊗ U)).symm (p.1, (R.tensorEquiv T' U).symm p.2))
        (fun p => (Kp.coord (T ⊗ U)).symm (p.1, (R.tensorEquiv T U).symm p.2))).submatrix
          (Prod.map id (Prod.map eT'.symm eU.symm)) (Prod.map id (Prod.map eT.symm eU.symm)) := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [e1, Kp.read_beside' U h hh]
  ext ⟨⟨a, a'⟩, t, u⟩ ⟨⟨b, b'⟩, t', u'⟩
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eU.symm.injective.eq_iff]

end KPairRead

/-- **A new code realized on the word of a list of letters** (for Lemma 15.17): the letters `W`,
`Wᵛ` of the word of the code; its range and its projection as actual maps of the word, and its passages through the
letters `W`, `Wᵛ` as actual maps; read at the pair, in the coordinates of the opened word, as the range and the
projection of the code and, at every letter of charge `±1` of the left shore, as its half-passage at the letter of
the grade after the pins pass the letter. -/
structure RealizedCode (R : OnePairRead S) (O : OpenedCode S) where
  /-- The letters of the word. -/
  l : List Bool
  word : O.word = wireKept period l
  /-- The range of the code as a map of the word. -/
  range : R.wire l ⟶ R.wire l
  /-- The projection of the code as a map of the word. -/
  proj : R.wire l ⟶ R.wire l
  /-- The passages of the code through the letters. -/
  pass : ∀ b, R.wire l ⊗ R.letter b ⟶ R.letter b ⊗ R.wire l
  range_act : R.act range
  proj_act : R.act proj
  pass_act : ∀ b, R.act (pass b)
  range_read : O.emb * O.embᴴ =
    (R.read range).submatrix (Prod.map id (wireWordCoords R l word).symm) (Prod.map id (wireWordCoords R l word).symm)
  proj_read : O.emb * O.code.P * O.embᴴ =
    (R.read proj).submatrix (Prod.map id (wireWordCoords R l word).symm) (Prod.map id (wireWordCoords R l word).symm)
  /-- The half-passage at a letter of charge `±1` of the left shore: the passage of the code through the letter `W`
  or `Wᵛ` of its charge read at the pair, after the pins pass the letter. -/
  pass_read : ∀ a (ha : Charged.IsKeptD period a) b,
    Charged.chargeOf period a = Charged.chargeOf period (wireDLetter period b) →
      O.passA a ha =
        Fine.passInMat (wireTreePass S (.letter b)) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) *
          R.cabRead (wireWordCoords R l word) pass (.letter b)

/-- The passage of the points of the pair past the word of a list, in the coordinates of a word equal to the word of
the list. -/
theorem passIn_wireWordCoords (R : OnePairRead S) (l : List Bool) {w : List (Fin (Charged.dLetters period))}
    (h : w = wireKept period l) : R.passIn (wireWordCoords R l h) = pairPassage (oldWordCarrier S w) :=
  pass_wireWordCoords R l h

variable (S) in
/-- **The copy product of the one-slot algebra**: the product of a point with itself is the point, of two distinct
points zero. -/
def pinMul : Matrix (oneSlotPt S) (oneSlotPt S × oneSlotPt S) ℂ :=
  Matrix.of fun p r => if r = (p, p) then 1 else 0

/-- **The product of a realized code as a map of its word** (for Lemma 15.17): an actual map from the word
of the code tensored with itself to the word, read at the pair as the product of the opened word after the base
change and the copy product of the pins, and fixed on the range by the passage of the code through its own word. -/
structure RealizedMul {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) where
  /-- The product as a map of the word. -/
  mul : R.wire X.l ⊗ R.wire X.l ⟶ R.wire X.l
  mul_act : R.act mul
  mul_read : O.mulW =
    (R.read mul).submatrix (Prod.map id (wireWordCoords R X.l X.word).symm)
        (Prod.map id ((R.tensorEquiv (R.wire X.l) (R.wire X.l)).trans
          ((wireWordCoords R X.l X.word).prodCongr (wireWordCoords R X.l X.word))).symm) *
      (pinMul S ⊗ₖ (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word ×
            WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word) ℂ)) *
      baseChange S O.word O.word
  /-- The passage of the code through its own word fixes the product on the range. -/
  liftComm : (X.range ⊗ₘ X.range) ≫ R.cab X.pass (WireTree.ofList X.l) ≫ mul = (X.range ⊗ₘ X.range) ≫ mul

/-! ### Passive words -/

variable (S) in
/-- **A passive word of a crossing** (Lemma 15.17): a tree of the letters `W`, `Wᵛ` with coordinates for its letters
and a carrier of the outer codes on them, whose passage of the one-slot algebra is the passage through the tree. -/
structure PassiveWord where
  /-- The tree of letters. -/
  tree : WireTree
  /-- The coordinates. -/
  W : Type
  [fin : Fintype W]
  [dec : DecidableEq W]
  /-- The coordinates of the tree. -/
  ξ : tree.Idx q ≃ W
  /-- The carrier of the outer codes. -/
  carrier : S.outer.Carrier W
  wireTreePass_eq : wireTreePass S tree = (pairPassage carrier).submatrix (Prod.map ξ id) (Prod.map id ξ)

attribute [instance] PassiveWord.fin PassiveWord.dec

namespace PassiveWord

variable (T : PassiveWord S) {R : OnePairRead S}

/-- The coordinates of the word of a passive word in a reading at one pair. -/
def coord (R : OnePairRead S) : R.idx (R.evalTree T.tree) ≃ T.W := (R.treeEquiv T.tree).trans T.ξ

/-- The passage of the points of the pair past a passive word is the passage of the one-slot algebra through its
carrier. -/
theorem pass_eq (R : OnePairRead S) : R.passIn (T.coord R) = pairPassage T.carrier := by
  unfold OnePairRead.passIn coord
  rw [R.pass_tree, T.wireTreePass_eq]
  ext ⟨x, a⟩ ⟨a', x'⟩
  simp

end PassiveWord

/-- **A cable of passages of the opened word of a code through a passive word, read at the pair**, from the readings
of the passages through the letters: the points of the pair moved back across the passive word after the cable. -/
theorem RealizedCode.cab_read_passive_of {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (π : ∀ b, R.wire Xs.l ⊗ R.letter b ⟶ R.letter b ⊗ R.wire Xs.l) (hπ : ∀ b, R.act (π b))
    (pA : Bool → Matrix (Fin q × openedIdx S Os.word) (openedIdx S Os.word × Fin q) ℂ)
    (hpA : ∀ b, pA b = Fine.passInMat (wireTreePass S (.letter b))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) *
        R.cabRead (wireWordCoords R Xs.l Xs.word) π (.letter b))
    (T : PassiveWord S) (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hT : treeCable pA T.tree = L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ)) :
    (R.read (R.cab π T.tree)).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        L).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2)) := by
  have hc := R.cab_read (wireWordCoords R Xs.l Xs.word) hπ pA hpA T.tree
  rw [T.wireTreePass_eq, hT, passInMat_submatrix] at hc
  set Pm := Fine.passInMat (pairPassage T.carrier)
    (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) with hPm
  have hP : Pmᴴ * Pm = 1 := Fine.passInMat_adj_mul _ (pairPassage_unitary _).1
  have hCR : R.cabRead (wireWordCoords R Xs.l Xs.word) π T.tree =
      (Pmᴴ * L).submatrix (Prod.map id (Prod.map T.ξ id)) (Prod.map id T.ξ) := by
    have e := congrArg (fun M => (Pm.submatrix (Prod.map T.ξ id) (Prod.map id (Prod.map T.ξ id)))ᴴ * M) hc
    simp only at e
    rw [← Matrix.mul_assoc, gram_submatrix_prodMap, gram_submatrix_prodMap, hP] at e
    have one : (1 : Matrix (oneSlotPt S × (T.W × WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))
          (oneSlotPt S × (T.W × WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word)) ℂ).submatrix
          (Prod.map id (Prod.map T.ξ id)) (Prod.map id (Prod.map T.ξ id)) = 1 := by
      ext ⟨a, x, y⟩ ⟨a', x', y'⟩
      simp [Matrix.one_apply, T.ξ.injective.eq_iff, Prod.ext_iff]
    rw [one, Matrix.one_mul] at e
    exact e
  have e2 : (R.read (R.cab π T.tree)).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      (R.cabRead (wireWordCoords R Xs.l Xs.word) π T.tree).submatrix
        (Prod.map id (Prod.map T.ξ.symm id)) (fun p => ((p.1, p.2.1), T.ξ.symm p.2.2)) := by
    ext ⟨a, x, y⟩ ⟨a', x', y'⟩
    rfl
  rw [e2, hCR, Matrix.submatrix_submatrix]
  ext ⟨a, x, y⟩ ⟨a', x', y'⟩
  simp

/-- **The cable of the opened word of a code through a passive word, read at the pair** (Lemma 15.17 of the base
change): the points of the pair moved back across the passive word after the opened word is cabled through its
letters. -/
theorem RealizedCode.cab_read_passive {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (T : PassiveWord S) (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ)) :
    (R.read (R.cab Xs.pass T.tree)).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        L).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2)) :=
  Xs.cab_read_passive_of Xs.pass Xs.pass_act (fun b => Os.letterPassA (wireDLetter period b))
    (fun b => by rw [Os.letterPassA_kept _ (isKeptD_shoreDLetter_wire b), Xs.pass_read _ _ b rfl]) T L hT

/-- **A passage through a letter followed by a map of the passing object beside the letter**, read in the
coordinates of the letter and of a word: the read map moved past the letter by the passage of the pins, after the
read passage. -/
theorem OnePairRead.cabRead_letter_whisker (R : OnePairRead S) {X : R.𝒜} {Wd : Type} [Fintype Wd] [DecidableEq Wd]
    (ζ : R.idx X ≃ Wd) (π : ∀ b, X ⊗ R.letter b ⟶ R.letter b ⊗ X) (hπ : ∀ b, R.act (π b)) {g : X ⟶ X}
    (hg : R.act g) (b : Bool) :
    R.cabRead ζ (fun b => π b ≫ (R.letter b ◁ g)) (.letter b) =
      Fine.ltensorMat (wireTreePass S (.letter b)) ((R.read g).submatrix (Prod.map id ζ.symm) (Prod.map id ζ.symm)) *
        R.cabRead ζ π (.letter b) := by
  have hr : R.read (π b ≫ (R.letter b ◁ g)) = R.read (R.letter b ◁ g) * R.read (π b) :=
    R.read_comp (hπ b) (R.act_whiskerLeft _ hg)
  set e := (Equiv.refl (oneSlotPt S)).prodCongr (((R.letterEquiv b).symm.prodCongr ζ.symm).trans
    (R.tensorEquiv (R.letter b) X).symm) with he
  have e1 : R.cabRead ζ (fun b => π b ≫ (R.letter b ◁ g)) (.letter b) =
      (R.read (R.letter b ◁ g) * R.read (π b)).submatrix e
        (fun p => (p.1.1, (R.tensorEquiv X (R.letter b)).symm (ζ.symm p.1.2, (R.letterEquiv b).symm p.2))) := by
    rw [← hr]
    rfl
  have e2 : R.cabRead ζ π (.letter b) = (R.read (π b)).submatrix e
      (fun p => (p.1.1, (R.tensorEquiv X (R.letter b)).symm (ζ.symm p.1.2, (R.letterEquiv b).symm p.2))) := rfl
  rw [e1, e2, ← Matrix.submatrix_mul_equiv _ _ _ e _]
  congr 1
  rw [R.read_whiskerLeft _ hg, R.pass_letter b]
  ext ⟨ρ, z, y⟩ ⟨ρ', z', y''⟩
  simp only [he, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.refl_apply, Prod.map_apply,
    id, Fine.ltensorMat_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, Matrix.submatrix_apply, Prod.map_apply, id,
    Equiv.apply_symm_apply]
  exact Fintype.sum_equiv (R.letterEquiv b) _ _ (fun _ => rfl)

/-- **A cable through a tree of letters keeps a range kept by the passages through the letters.** -/
theorem treeCable_passNatural {K : Type} [Fintype K] [DecidableEq K] {E : Matrix K K ℂ} (hE : Eᴴ = E)
    (pA : Bool → Matrix (Fin q × K) (K × Fin q) ℂ) (h : ∀ b, MatrixPassNatural (pA b) (pA b) E) :
    ∀ x : WireTree, MatrixPassNatural (treeCable pA x) (treeCable pA x) E
  | .unit => by
    show coordinateCodeExchange * (E ⊗ₖ (1 : Matrix _ _ ℂ)) = ((1 : Matrix _ _ ℂ) ⊗ₖ E) * coordinateCodeExchange
    ext ⟨x, k⟩ ⟨k', x'⟩
    simp [coordinateCodeExchange, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Matrix.submatrix_apply]
  | .letter b => h b
  | .tensor x y => successiveCarrierPassage_baseNatural _ _ E hE (treeCable_passNatural hE pA h x)
      (treeCable_passNatural hE pA h y)

/-- **The cable of the passages through the letters cut by a kept range at their outputs**, cut by the range at its
input, is the cable cut at its input. -/
theorem treeCable_cut {K : Type} [Fintype K] [DecidableEq K] {E : Matrix K K ℂ} (hE : Eᴴ = E) (hEE : E * E = E)
    (pA : Bool → Matrix (Fin q × K) (K × Fin q) ℂ) (h : ∀ b, MatrixPassNatural (pA b) (pA b) E) :
    ∀ x : WireTree, treeCable (fun b => ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ E) * pA b) x *
        (E ⊗ₖ (1 : Matrix (x.Idx q) (x.Idx q) ℂ)) = treeCable pA x * (E ⊗ₖ (1 : Matrix (x.Idx q) (x.Idx q) ℂ))
  | .unit => rfl
  | .letter b => by
    show ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ E) * pA b * (E ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      pA b * (E ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))
    rw [Matrix.mul_assoc, h b, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hEE]
  | .tensor x y => by
    have nx := treeCable_passNatural hE pA h x
    have ex := treeCable_cut hE hEE pA h x
    have ey := treeCable_cut hE hEE pA h y
    unfold MatrixPassNatural at nx
    show successiveCarrierPassage _ _ * _ = successiveCarrierPassage _ _ * _
    rw [successiveCarrierPassage_mul_kron, ex, nx, successiveCarrierPassage_kron_mul, ey,
      ← successiveCarrierPassage_kron_mul, ← nx, ← successiveCarrierPassage_mul_kron]

/-- **The passage of a realized code through a letter cut by its range at the output.** -/
def RealizedCode.cutPass {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (b : Bool) :
    R.wire X.l ⊗ R.letter b ⟶ R.letter b ⊗ R.wire X.l :=
  X.pass b ≫ (R.letter b ◁ X.range)

/-- The cut passage of a realized code acts on the one-pair reading. -/
theorem RealizedCode.cutPass_act {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (b : Bool) :
    R.act (X.cutPass b) :=
  R.act_comp (X.pass_act b) (R.act_whiskerLeft _ X.range_act)

/-- **The crossing of a realized code through a tree of letters cut by its range**: the range of the code at the
input, then the cable of its passages through the letters, each cut by the range at its output. -/
def RealizedCode.cutCab {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (x : WireTree) :
    R.wire X.l ⊗ R.evalTree x ⟶ R.evalTree x ⊗ R.wire X.l :=
  (X.range ▷ R.evalTree x) ≫ R.cab X.cutPass x

/-- The cut cable of a realized code at a wire tree acts on the one-pair reading. -/
theorem RealizedCode.cutCab_act {R : OnePairRead S} {O : OpenedCode S} (X : RealizedCode R O) (x : WireTree) :
    R.act (X.cutCab x) :=
  R.act_comp (R.act_whiskerRight X.range_act _) (R.cab_act X.cutPass_act x)

/-- **The cut crossing read at the pair in the coordinates of a passive word**: the read cable with the range of the
code at its input; the cuts between the letters drop, the passages through the letters keeping the range. -/
theorem RealizedCode.cutCab_read_passive {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)
    (T : PassiveWord S) (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hT : treeCable (fun b => Os.letterPassA (wireDLetter period b)) T.tree =
      L.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ)) :
    (R.read (Xs.cutCab T.tree)).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        (L * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)))).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2)) := by
  have hEE : Os.emb * Os.embᴴ * (Os.emb * Os.embᴴ) = Os.emb * Os.embᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Os.embᴴ, Os.embIso, Matrix.one_mul]
  set pA : Bool → Matrix (Fin q × openedIdx S Os.word) (openedIdx S Os.word × Fin q) ℂ :=
    fun b => Os.letterPassA (wireDLetter period b) with hpA
  set pA' : Bool → Matrix (Fin q × openedIdx S Os.word) (openedIdx S Os.word × Fin q) ℂ :=
    fun b => ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Os.emb * Os.embᴴ)) * pA b with hpA'
  have hlet : ∀ b, pA' b = Fine.passInMat (wireTreePass S (.letter b))
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) *
        R.cabRead (wireWordCoords R Xs.l Xs.word) Xs.cutPass (.letter b) := by
    intro b
    have h0 : pA b = Fine.passInMat (wireTreePass S (.letter b))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) *
          R.cabRead (wireWordCoords R Xs.l Xs.word) Xs.pass (.letter b) := by
      rw [hpA]
      simp only
      rw [Os.letterPassA_kept _ (isKeptD_shoreDLetter_wire b), Xs.pass_read _ _ b rfl]
    show ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Os.emb * Os.embᴴ)) * pA b = _
    rw [h0]
    rw [show Xs.cutPass = fun b => Xs.pass b ≫ (R.letter b ◁ Xs.range) from rfl]
    rw [R.cabRead_letter_whisker _ _ Xs.pass_act Xs.range_act b, ← Xs.range_read]
    unfold Fine.ltensorMat
    simp only [← Matrix.mul_assoc, Fine.passInMat_mul_adj (wireTreePass S (.letter b))
      (pairPassage_unitary (chargedDCarrier period S.V S.W (wireDLetter period b))).2, Matrix.one_mul]
  set L' := (treeCable pA' T.tree).submatrix (Prod.map T.ξ.symm id) (Prod.map id T.ξ.symm) with hL'
  have hT' : treeCable pA' T.tree = L'.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ) := by
    rw [hL', Matrix.submatrix_submatrix]
    ext ⟨x, o⟩ ⟨o', x'⟩
    simp
  have hcut : L' * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)) =
      L * ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)) := by
    have k := treeCable_cut Os.E_hermitian hEE pA (fun b => Os.letterPassA_keep (wireDLetter period b)) T.tree
    have hI : ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (T.tree.Idx q) (T.tree.Idx q) ℂ)) =
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)).submatrix ((Equiv.refl _).prodCongr T.ξ)
          ((Equiv.refl _).prodCongr T.ξ) := by
      ext ⟨o, x⟩ ⟨o', x'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, T.ξ.injective.eq_iff]
    have e1 : ∀ M : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ,
        M.submatrix (Prod.map T.ξ id) (Prod.map id T.ξ) =
          M.submatrix (T.ξ.prodCongr (Equiv.refl _)) ((Equiv.refl _).prodCongr T.ξ) := fun M => rfl
    rw [hT', hT, hI, e1, e1, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv] at k
    have k2 := congrArg (fun M => M.submatrix (T.ξ.prodCongr (Equiv.refl _)).symm
      ((Equiv.refl _).prodCongr T.ξ).symm) k
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using k2
  set eT := (R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
    ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))
  set eS := (R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
    ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))
  have hr : R.read (Xs.cutCab T.tree) = R.read (R.cab Xs.cutPass T.tree) * R.read (Xs.range ▷ R.evalTree T.tree) :=
    R.read_comp (R.act_whiskerRight Xs.range_act _) (R.cab_act Xs.cutPass_act _)
  have hw := R.read_whiskerRight Xs.range_act (R.evalTree T.tree)
  have hE : (R.read (Xs.range ▷ R.evalTree T.tree)).submatrix (Prod.map id eS.symm) (Prod.map id eS.symm) =
      ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix T.W T.W ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [hw, Xs.range_read]
    ext ⟨a, w, t⟩ ⟨a', w', t'⟩
    simp [eS, Fine.rtensorMat, Matrix.kroneckerMap_apply, Matrix.one_apply, (T.coord R).symm.injective.eq_iff]
  have h1 := Xs.cab_read_passive_of Xs.cutPass Xs.cutPass_act pA' hlet T L' hT'
  have hc : (⇑((Equiv.refl (oneSlotPt S)).prodCongr eS.symm) : _ → _) = Prod.map id eS.symm := rfl
  have hf : (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
      ((p.1, p.2.1), p.2.2)) = ⇑(Equiv.prodAssoc (oneSlotPt S)
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word) T.W).symm := rfl
  rw [hr, ← Matrix.submatrix_mul_equiv _ _ _ ((Equiv.refl (oneSlotPt S)).prodCongr eS.symm), hc, h1, hE, hf,
    Matrix.submatrix_mul_equiv, Matrix.mul_assoc, hcut]

section Passive

variable {R : OnePairRead S} (Kp : KPairRead R) {Os : OpenedCode S} (Xs : RealizedCode R Os)

/-- **The coordinates of an opened word and a passive word in the reading over two slot pairs** (Lemma 15.17 of
(b): the base change on free words). -/
def passivePsi (T : PassiveWord S) :
    Matrix (Kp.idx (Kp.obj (R.wire Xs.l ⊗ R.evalTree T.tree))) (openedIdx S Os.word × (oneSlotPt S × T.W)) ℂ :=
  (pinChange (Wt := T.W) (pairPassage (oldWordCarrier S Os.word))).submatrix
    (Kp.tensorCoord _ _ (wireWordCoords R Xs.l Xs.word) (T.coord R)) id

/-- **The coordinates of a passive word and an opened word after the crossing** (the proof of Lemma 15.17: the old one
is moved by the inverse passages). -/
def passivePhi (T : PassiveWord S) :
    Matrix (Kp.idx (Kp.obj (R.evalTree T.tree ⊗ R.wire Xs.l))) ((oneSlotPt S × T.W) × openedIdx S Os.word) ℂ :=
  (pinsBack (Ws := WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word)
    (pairPassage ((pinCarrier S).tensor T.carrier))).submatrix
    (Kp.tensorCoord _ _ (T.coord R) (wireWordCoords R Xs.l Xs.word)) id

/-- The passive passage `Psi` of a passive word is a coisometry: `Psi Psiᴴ = 1`. -/
theorem passivePsi_unitary (T : PassiveWord S) : passivePsi Kp Xs T * (passivePsi Kp Xs T)ᴴ = 1 := by
  unfold passivePsi
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    pinChange_unitary _ (pairPassage_unitary _).1, Matrix.submatrix_one_equiv]

/-- The passive passage `Phi` of a passive word is a coisometry: `Phi Phiᴴ = 1`. -/
theorem passivePhi_unitary (T : PassiveWord S) : passivePhi Kp Xs T * (passivePhi Kp Xs T)ᴴ = 1 := by
  unfold passivePhi
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    pinsBack_unitary _ (pairPassage_unitary _).1, Matrix.submatrix_one_equiv]

/-- **A map between passive words read beside the opened word at the second pair is, in the opened coordinates, that
map beside the opened word** (Lemma 15.17: both commute with the base change). -/
theorem passive_beside (T T' : PassiveWord S) {h : R.evalTree T.tree ⟶ R.evalTree T'.tree} (hh : R.act h) :
    (passivePsi Kp Xs T')ᴴ * Kp.read (Kp.beside (R.wire Xs.l) h) * passivePsi Kp Xs T =
      (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) := by
  unfold passivePsi
  rw [submatrix_equiv_conj, Kp.read_beside_coords _ h hh, passIn_wireWordCoords R Xs.l Xs.word]
  have u := pinChange_unitary' (Wt := T.W) _ (pairPassage_unitary (oldWordCarrier S Os.word)).2
  have u' := pinChange_unitary' (Wt := T'.W) _ (pairPassage_unitary (oldWordCarrier S Os.word)).2
  simp only [← Matrix.mul_assoc]
  rw [u', Matrix.one_mul, Matrix.mul_assoc, u, Matrix.mul_one]

/-- **A map between passive words read in front of the opened word at the second pair is, in the opened coordinates
after the crossing, that map beside the opened word**, when its reading is natural for the outer codes (Lemma 15.17: old
naturality). -/
theorem passive_beside' (T T' : PassiveWord S) {h : R.evalTree T.tree ⟶ R.evalTree T'.tree} (hh : R.act h)
    (hn : pairPassage ((pinCarrier S).tensor T'.carrier) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm)) =
      ((R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pairPassage ((pinCarrier S).tensor T.carrier)) :
    (passivePhi Kp Xs T')ᴴ * Kp.read (Kp.beside' (R.wire Xs.l) h) * passivePhi Kp Xs T =
      (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) := by
  unfold passivePhi
  rw [submatrix_equiv_conj, Kp.read_beside'_coords _ h hh]
  exact pinsBack_conj _ _ _ (pairPassage_unitary _).2 hn

/-- **A crossing read in the coordinates of a passive word as an opened cable is that cable read over two slot pairs**
(Lemma 15.17, proofs of (a) and (b)): the form of `passive_cable` for every crossing with such a reading. -/
theorem passive_cable_of_read (T : PassiveWord S)
    {x : R.wire Xs.l ⊗ R.evalTree T.tree ⟶ R.evalTree T.tree ⊗ R.wire Xs.l} (hx : R.act x)
    (L : Matrix (T.W × openedIdx S Os.word) (openedIdx S Os.word × T.W) ℂ)
    (hL : CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor T.carrier) (T.carrier.tensor (oldCarrier S Os.word))
      L)
    (hread : (R.read x).submatrix
        (Prod.map id ((R.tensorEquiv (R.evalTree T.tree) (R.wire Xs.l)).trans
          ((T.coord R).prodCongr (wireWordCoords R Xs.l Xs.word))).symm)
        (Prod.map id ((R.tensorEquiv (R.wire Xs.l) (R.evalTree T.tree)).trans
          ((wireWordCoords R Xs.l Xs.word).prodCongr (T.coord R))).symm) =
      ((Fine.passInMat (pairPassage T.carrier) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word))ᴴ *
        L).submatrix id
        (fun p : oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word × T.W) =>
          ((p.1, p.2.1), p.2.2))) :
    successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ L =
      (passivePhi Kp Xs T)ᴴ * Kp.read (Kp.place x) * passivePsi Kp Xs T := by
  obtain ⟨cS1, cS2⟩ := pairPassage_unitary (oldWordCarrier S Os.word)
  obtain ⟨cT1, cT2⟩ := pairPassage_unitary T.carrier
  obtain ⟨pS1, pS2⟩ := pairPassage_unitary (oldCarrier S Os.word)
  have hpS : pairPassage (oldCarrier S Os.word) =
      successiveCarrierPassage (pairPassage (pinCarrier S)) (pairPassage (oldWordCarrier S Os.word)) :=
    pairPassage_carrierTensor _ _
  have hpT : pairPassage ((pinCarrier S).tensor T.carrier) =
      successiveCarrierPassage (pairPassage (pinCarrier S)) (pairPassage T.carrier) :=
    pairPassage_carrierTensor _ _
  have hLn := pairPassage_natural hL
  rw [pairPassage_carrierTensor T.carrier (oldCarrier S Os.word),
    pairPassage_carrierTensor (oldCarrier S Os.word) T.carrier] at hLn
  have hY := pairPassage_natural (pairPassage_hom T.carrier).adjoint
  rw [pairPassage_carrierTensor (pinCarrier S) T.carrier, pairPassage_carrierTensor T.carrier (pinCarrier S)] at hY
  have hcarry := pinCarry_eq (Ws := WordIdx (fun _ : Fin (Charged.dLetters period) => q) Os.word)
    (pairPassage T.carrier) (pairPassage (oldWordCarrier S Os.word)) (pairPassage (pinCarrier S))
    hY pairPassage_pin_selfAdjoint
  rw [← hpS, ← hpT] at hcarry
  have hO := openedCable_eq_read (pairPassage T.carrier) (pairPassage (oldCarrier S Os.word)) L cT2 cT1 pS2 pS1 hLn
  have hQ := pinBehind_pinChange (Wt := T.W) (pairPassage (oldWordCarrier S Os.word)) (pairPassage T.carrier) cS2
  rw [hO, hcarry]
  unfold passivePhi passivePsi
  rw [submatrix_equiv_conj, Kp.read_place_coords _ hx, passIn_wireWordCoords R Xs.l Xs.word,
    T.pass_eq R, hread, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [hQ]
  congr 2
  exact (kron_reassoc_mul _ _).symm

/-- **A map between passive words commuting with a crossing at independent slot pairs intertwines its opened
cables** (Section 15), for crossings with readings as opened cables. -/
theorem passive_intertwines_of (T T' : PassiveWord S) {h : R.evalTree T.tree ⟶ R.evalTree T'.tree} (hh : R.act h)
    {x : R.wire Xs.l ⊗ R.evalTree T.tree ⟶ R.evalTree T.tree ⊗ R.wire Xs.l}
    {x' : R.wire Xs.l ⊗ R.evalTree T'.tree ⟶ R.evalTree T'.tree ⊗ R.wire Xs.l} (hx : R.act x) (hx' : R.act x')
    {A : Matrix ((oneSlotPt S × T.W) × openedIdx S Os.word) (openedIdx S Os.word × (oneSlotPt S × T.W)) ℂ}
    {A' : Matrix ((oneSlotPt S × T'.W) × openedIdx S Os.word) (openedIdx S Os.word × (oneSlotPt S × T'.W)) ℂ}
    (eA : A = (passivePhi Kp Xs T)ᴴ * Kp.read (Kp.place x) * passivePsi Kp Xs T)
    (eA' : A' = (passivePhi Kp Xs T')ᴴ * Kp.read (Kp.place x') * passivePsi Kp Xs T')
    (hn : pairPassage ((pinCarrier S).tensor T'.carrier) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm)) =
      ((R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pairPassage ((pinCarrier S).tensor T.carrier))
    (sq : Kp.beside (R.wire Xs.l) h ≫ Kp.place x' = Kp.place x ≫ Kp.beside' (R.wire Xs.l) h) :
    Kp.model.Intertwines A A'
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm))
      ((R.read h).submatrix (Prod.map id (T'.coord R).symm) (Prod.map id (T.coord R).symm) ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) :=
  ⟨Kp.obj (R.wire Xs.l ⊗ R.evalTree T.tree), Kp.obj (R.evalTree T.tree ⊗ R.wire Xs.l),
    Kp.obj (R.wire Xs.l ⊗ R.evalTree T'.tree), Kp.obj (R.evalTree T'.tree ⊗ R.wire Xs.l),
    passivePsi Kp Xs T, passivePhi Kp Xs T, passivePsi Kp Xs T', passivePhi Kp Xs T',
    Kp.place x, Kp.place x', Kp.beside (R.wire Xs.l) h, Kp.beside' (R.wire Xs.l) h,
    passivePsi_unitary Kp Xs T', passivePhi_unitary Kp Xs T, Kp.act_place hx, Kp.act_place hx',
    Kp.act_beside _ hh, Kp.act_beside' _ hh, eA, eA', (passive_beside Kp Xs T T' hh).symm,
    (passive_beside' Kp Xs T T' hh hn).symm, sq⟩

end Passive

/-! ### The cross laws at the range and the projection -/

/-- **The word of a code as a passive word**: the tree of its letters `W`, `Wᵛ`, with the coordinates and the carrier
of its word. -/
def codePassive (O : OpenedCode S) (l : List Bool) (h : O.word = wireKept period l) : PassiveWord S where
  tree := WireTree.ofList l
  W := WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word
  ξ := treeWordEquiv (q := q) l h
  carrier := oldWordCarrier S O.word
  wireTreePass_eq := wireTreePass_word S l h

/-- The inverse passages of the outer codes through an opened word, one after the other, are the inverse of the
passage of the pins through it. -/
theorem oldCables_adjoint (w : List (Fin (Charged.dLetters period))) :
    successiveCarrierPassage (oldCable S false w)ᴴ (oldCable S true w)ᴴ = (pairPassage (oldCarrier S w))ᴴ := by
  simp only [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]

section Laws

variable {R : OnePairRead S} (Kp : KPairRead R) {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
  (Xt : RealizedCode R Ot)

/-- The cable of the opened word of a code through the word of another is natural for the outer codes (old
naturality, Lemma 15.17, cabled over the letters). -/
theorem letterCable_hom (Os Ot : OpenedCode S) :
    CodeFamily.Carrier.Hom ((oldCarrier S Os.word).tensor (oldWordCarrier S Ot.word))
      ((oldWordCarrier S Ot.word).tensor (oldCarrier S Os.word)) (listCable Os.letterPassA Ot.word) :=
  listCable_hom (oldCarrier S Os.word) Os.letterPassA Ot.word
    (fun a ha => by rw [Os.letterPassA_kept a (Ot.kept a ha)]; exact Os.oldPass a _)

/-- **The pins passing before a cable cut at its input**: the cut moves to the input of the whole passage, the outer
codes keeping the range. -/
theorem pins_cut_out (O : OpenedCode S) {W : Type} [Fintype W] [DecidableEq W]
    (L : Matrix (W × openedIdx S O.word) (openedIdx S O.word × W) ℂ) :
    successiveCarrierPassage (pairPassage (oldCarrier S O.word))ᴴ (L * ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix W W ℂ))) =
      successiveCarrierPassage (pairPassage (oldCarrier S O.word))ᴴ L *
        ((O.emb * O.embᴴ) ⊗ₖ (1 : Matrix (oneSlotPt S × W) (oneSlotPt S × W) ℂ)) := by
  have hk := successiveCarrierPassage_keep O.E_hermitian (O.oldCable_adjoint_keep false) (O.oldCable_adjoint_keep true)
  rw [oldCables_adjoint] at hk
  rw [← successiveCarrierPassage_kron_mul, ← hk, ← successiveCarrierPassage_mul_kron]

/-- **A map of the word of the second code natural for the outer codes and commuting with the cut crossing at
independent slot pairs intertwines the cut opened cable** (for Lemma 15.17). -/
theorem code_intertwines_cut {h : R.wire Xt.l ⟶ R.wire Xt.l} (hh : R.act h)
    (hold : CodeFamily.Carrier.Hom (oldCarrier S Ot.word) (oldCarrier S Ot.word)
      ((R.read h).submatrix (Prod.map id (wireWordCoords R Xt.l Xt.word).symm)
        (Prod.map id (wireWordCoords R Xt.l Xt.word).symm)))
    (sq : Kp.beside (R.wire Xs.l) h ≫ Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) =
      Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) ≫ Kp.beside' (R.wire Xs.l) h) :
    Kp.model.Intertwines (Os.cutCable Ot.word) (Os.cutCable Ot.word)
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (R.read h).submatrix (Prod.map id (wireWordCoords R Xt.l Xt.word).symm)
          (Prod.map id (wireWordCoords R Xt.l Xt.word).symm))
      ((R.read h).submatrix (Prod.map id (wireWordCoords R Xt.l Xt.word).symm)
          (Prod.map id (wireWordCoords R Xt.l Xt.word).symm) ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  have hL := (Os.oldE.kron (CodeFamily.Carrier.Hom.id (oldWordCarrier S Ot.word))).comp (letterCable_hom Os Ot)
  have hT := treeCable_word Os.letterPassA _ (fun _ => rfl) Xt.l Xt.word
  have eA := passive_cable_of_read Kp Xs (codePassive Ot Xt.l Xt.word) (Xs.cutCab_act _) _ hL
    (Xs.cutCab_read_passive (codePassive Ot Xt.l Xt.word) _ hT)
  have hc : Os.cutCable Ot.word = successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
      (listCable Os.letterPassA Ot.word * ((Os.emb * Os.embᴴ) ⊗ₖ
        (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) ℂ))) := by
    rw [← Os.openedCable_cut_eq, oldCables_adjoint]
  exact passive_intertwines_of Kp Xs (codePassive Ot Xt.l Xt.word) (codePassive Ot Xt.l Xt.word) (h := h) hh
    (Xs.cutCab_act _) (Xs.cutCab_act _) (hc.trans eA) (hc.trans eA) (pairPassage_natural hold) sq

/-- **natE, cut** (Lemma 15.17): the cut opened cable intertwines the range of the second code, from the square of the
cut crossing with the range at independent slot pairs. -/
theorem range_intertwines_cut
    (sq : Kp.beside (R.wire Xs.l) Xt.range ≫ Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) =
      Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) ≫ Kp.beside' (R.wire Xs.l) Xt.range) :
    Kp.model.Intertwines (Os.cutCable Ot.word) (Os.cutCable Ot.word)
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ (Ot.emb * Ot.embᴴ))
      ((Ot.emb * Ot.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  rw [Xt.range_read]
  exact code_intertwines_cut Kp Xs Xt Xt.range_act (by rw [← Xt.range_read]; exact Ot.oldE) sq

/-- **natProgram, cut** (Lemma 15.17): the cut opened cable intertwines the projection of the second code. -/
theorem proj_intertwines_cut
    (sq : Kp.beside (R.wire Xs.l) Xt.proj ≫ Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) =
      Kp.place (Xs.cutCab (WireTree.ofList Xt.l)) ≫ Kp.beside' (R.wire Xs.l) Xt.proj) :
    Kp.model.Intertwines (Os.cutCable Ot.word) (Os.cutCable Ot.word)
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ (Ot.emb * Ot.code.P * Ot.embᴴ))
      ((Ot.emb * Ot.code.P * Ot.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  rw [Xt.proj_read]
  exact code_intertwines_cut Kp Xs Xt Xt.proj_act (by rw [← Xt.proj_read]; exact Ot.oldP) sq

end Laws

/-! ### The cross law at the letters of the left shore -/

/-- **Every letter of charge `±1` of the left shore has the charge of a letter `W` or `Wᵛ`**: `l(L, 1)` or
`l(L, −1)`. -/
theorem exists_wireDLetter (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (hl : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    ∃ b, Charged.chargeOf period a = Charged.chargeOf period (wireDLetter period b) := by
  have key : ∀ (s : Bool) (d : Degree period), Charged.IsKept period (Charged.letter period s d.charge) →
      (Charged.letterEquiv period (Charged.letter period s d.charge)).1 = false →
      ∃ b, Charged.letter period s d.charge = Charged.chargeOf period (wireDLetter period b) := by
    intro s d hk hs
    unfold Charged.IsKept at hk
    simp only [Charged.letter, Equiv.apply_symm_apply] at hk hs
    subst hs
    rcases hk with h | h
    · refine ⟨false, ?_⟩
      show _ = Charged.chargeOf period (Charged.dletter period false Degree.one)
      rw [Charged.chargeOf_dletter, h, Degree.charge_one]
    · refine ⟨true, ?_⟩
      show _ = Charged.chargeOf period (Charged.dletter period false Degree.negOne)
      rw [Charged.chargeOf_dletter, h, Degree.charge_negOne]
  have e := Charged.chargeOf_dletter period (Charged.dletterEquiv period a).1 (Charged.dletterEquiv period a).2
  rw [Charged.dletter_dletterEquiv] at e
  have ha' : Charged.IsKept period (Charged.chargeOf period a) := ha
  rw [e] at ha' hl ⊢
  exact key _ _ ha' hl

/-- **The word of a code followed by a letter `W`, `Wᵛ`, as a passive word.** -/
def wordLetterPassive (O : OpenedCode S) (l : List Bool) (h : O.word = wireKept period l) (b : Bool) :
    PassiveWord S where
  tree := .tensor (WireTree.ofList l) (.letter b)
  W := WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word × Fin q
  ξ := (treeWordEquiv (q := q) l h).prodCongr (Equiv.refl (Fin q))
  carrier := (oldWordCarrier S O.word).tensor (chargedDCarrier period S.V S.W (wireDLetter period b))
  wireTreePass_eq := by
    show successiveCarrierPassage (wireTreePass S (WireTree.ofList l)) (wireTreePass S (.letter b)) = _
    rw [wireTreePass_word S l h,
      pairPassage_carrierTensor (oldWordCarrier S O.word) (chargedDCarrier period S.V S.W (wireDLetter period b)),
      successiveCarrierPassage_submatrix_left]
    rfl

/-- **A letter `W`, `Wᵛ` followed by the word of a code, as a passive word.** -/
def letterWordPassive (O : OpenedCode S) (l : List Bool) (h : O.word = wireKept period l) (b : Bool) :
    PassiveWord S where
  tree := .tensor (.letter b) (WireTree.ofList l)
  W := Fin q × WordIdx (fun _ : Fin (Charged.dLetters period) => q) O.word
  ξ := (Equiv.refl (Fin q)).prodCongr (treeWordEquiv (q := q) l h)
  carrier := (chargedDCarrier period S.V S.W (wireDLetter period b)).tensor (oldWordCarrier S O.word)
  wireTreePass_eq := by
    show successiveCarrierPassage (wireTreePass S (.letter b)) (wireTreePass S (WireTree.ofList l)) = _
    rw [wireTreePass_word S l h,
      pairPassage_carrierTensor (chargedDCarrier period S.V S.W (wireDLetter period b)) (oldWordCarrier S O.word),
      successiveCarrierPassage_reindexRight]
    rfl

/-- The cable of an opened word through the word of a code followed by a letter. -/
theorem treeCable_wordLetter (Os : OpenedCode S) {Ot : OpenedCode S} (l : List Bool) (h : Ot.word = wireKept period l)
    (b : Bool) :
    treeCable (fun b' => Os.letterPassA (wireDLetter period b')) (wordLetterPassive Ot l h b).tree =
      (successiveCarrierPassage (listCable Os.letterPassA Ot.word) (Os.letterPassA (wireDLetter period b))).submatrix
        (Prod.map (wordLetterPassive Ot l h b).ξ id) (Prod.map id (wordLetterPassive Ot l h b).ξ) := by
  show successiveCarrierPassage (treeCable _ (WireTree.ofList l)) (Os.letterPassA (wireDLetter period b)) = _
  rw [treeCable_word Os.letterPassA _ (fun _ => rfl) l h, successiveCarrierPassage_submatrix_left]
  rfl

/-- The cable of an opened word through a letter followed by the word of a code. -/
theorem treeCable_letterWord (Os : OpenedCode S) {Ot : OpenedCode S} (l : List Bool) (h : Ot.word = wireKept period l)
    (b : Bool) :
    treeCable (fun b' => Os.letterPassA (wireDLetter period b')) (letterWordPassive Ot l h b).tree =
      (successiveCarrierPassage (Os.letterPassA (wireDLetter period b)) (listCable Os.letterPassA Ot.word)).submatrix
        (Prod.map (letterWordPassive Ot l h b).ξ id) (Prod.map id (letterWordPassive Ot l h b).ξ) := by
  show successiveCarrierPassage (Os.letterPassA (wireDLetter period b)) (treeCable _ (WireTree.ofList l)) = _
  rw [treeCable_word Os.letterPassA _ (fun _ => rfl) l h, successiveCarrierPassage_reindexRight]
  rfl

namespace RealizedCode

variable {R : OnePairRead S} {Os Ot : OpenedCode S} (Xs : RealizedCode R Os) (Xt : RealizedCode R Ot)

/-- The half-passage of a realized code at a letter of the left shore is its half-passage at the letter `W` or `Wᵛ`
of the same charge. -/
theorem passA_eq_wire {O : OpenedCode S} (X : RealizedCode R O) {a : Fin (Charged.dLetters period)}
    (ha : Charged.IsKeptD period a) (b : Bool)
    (hab : Charged.chargeOf period a = Charged.chargeOf period (wireDLetter period b)) :
    O.passA a ha = O.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b) :=
  (X.pass_read a ha b hab).trans (X.pass_read _ _ b rfl).symm

/-- **The reading of the passage of a code through a letter `W`, `Wᵛ`**, in the coordinates of its word followed by
the letter and of the letter followed by its word. -/
def letterRead (b : Bool) :
    Matrix (oneSlotPt S × (Fin q × WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))
      (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word × Fin q)) ℂ :=
  (R.read (Xt.pass b)).submatrix (Prod.map id ((letterWordPassive Ot Xt.l Xt.word b).coord R).symm)
    (Prod.map id ((wordLetterPassive Ot Xt.l Xt.word b).coord R).symm)

/-- The cable reading at a letter is the reading of the code word. -/
theorem cabRead_letter (b : Bool) :
    R.cabRead (wireWordCoords R Xt.l Xt.word) Xt.pass (.letter b) =
      (Xt.letterRead b).submatrix id
        (Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q)) := by
  ext ⟨a, f, w⟩ ⟨⟨a', w'⟩, f'⟩
  rfl

/-- **(R5) in the coordinates of the passive words**: the half-passage at a letter `W`, `Wᵛ` is the reading of the
passage of the code through the letter, after the pins pass the letter. -/
theorem passA_letterRead (b : Bool) :
    Ot.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b) =
      (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) * Xt.letterRead b).submatrix id
        (Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q)) := by
  rw [Xt.pass_read _ _ b rfl, Xt.cabRead_letter b]
  exact mul_submatrix_id_right _ _ _

/-- **The reading of the passage of a code through a letter is natural for the outer codes**, from the old
naturality of its half-passage at the letter and the braid of the letter. -/
theorem letterRead_hom (b : Bool) :
    CodeFamily.Carrier.Hom ((pinCarrier S).tensor (wordLetterPassive Ot Xt.l Xt.word b).carrier)
      ((pinCarrier S).tensor (letterWordPassive Ot Xt.l Xt.word b).carrier) (Xt.letterRead b) := by
  obtain ⟨c1, -⟩ := pairPassage_unitary (chargedDCarrier period S.V S.W (wireDLetter period b))
  have hm : ∀ M : Matrix (Fin q × (oneSlotPt S × WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))
      (oneSlotPt S × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word × Fin q)) ℂ,
      M.submatrix id (Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
        (Fin q)) * CodeFamily.Carrier.assocMat (oneSlotPt S)
          (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q) = M := by
    intro M
    ext i ⟨a, w, f⟩
    rw [CodeFamily.Carrier.mul_assocMat_apply]
    rfl
  have e : Xt.letterRead b =
      (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ *
      (Ot.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b) *
        CodeFamily.Carrier.assocMat (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)
          (Fin q)) := by
    rw [Xt.passA_letterRead b, hm, ← Matrix.mul_assoc, Fine.passInMat_adj_mul _ c1, Matrix.one_mul]
  rw [e]
  exact ((CodeFamily.Carrier.Hom.assoc (pinCarrier S) (oldWordCarrier S Ot.word)
    (chargedDCarrier period S.V S.W (wireDLetter period b))).comp
      (Ot.oldPass (wireDLetter period b) (isKeptD_shoreDLetter_wire b))).comp
      (passInMat_hom (chargedDCarrier period S.V S.W (wireDLetter period b)) (oldWordCarrier S Ot.word)).adjoint

end RealizedCode

section LetterLaws

variable {R : OnePairRead S} (Kp : KPairRead R) {Os Ot : OpenedCode S} (Xs : RealizedCode R Os)
  (Xt : RealizedCode R Ot)

/-- **The cross law at a letter `W`, `Wᵛ`, cut by the range of the first code** (Section 15): the
opened cable followed by the half-passage of the first code at the letter, and the half-passage followed by the opened
cable, each cut by the range of the first code at the input, intertwine the half-passage of the second code at the
letter, from the square of the cut crossing with the passage of the second code through the letter
at independent slot pairs. -/
theorem letter_intertwines_cut (b : Bool)
    (sq : Kp.beside (R.wire Xs.l) (Xt.pass b) ≫
        Kp.place (Xs.cutCab (.tensor (.letter b) (WireTree.ofList Xt.l))) =
      Kp.place (Xs.cutCab (.tensor (WireTree.ofList Xt.l) (.letter b))) ≫ Kp.beside' (R.wire Xs.l) (Xt.pass b)) :
    Kp.model.Intertwines
      (successiveCarrierPassage (Os.openedCable Ot.word)
        (Os.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b)) *
          ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word × Fin q) (openedIdx S Ot.word × Fin q) ℂ)))
      (successiveCarrierPassage (Os.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b))
        (Os.openedCable Ot.word) *
          ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (Fin q × openedIdx S Ot.word) (Fin q × openedIdx S Ot.word) ℂ)))
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        Ot.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b))
      (Ot.passA (wireDLetter period b) (isKeptD_shoreDLetter_wire b) ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  have hb := isKeptD_shoreDLetter_wire (period := period) b
  obtain ⟨c1, c2⟩ := pairPassage_unitary (chargedDCarrier period S.V S.W (wireDLetter period b))
  have hpa : Os.letterPassA (wireDLetter period b) = Os.passA (wireDLetter period b) hb := Os.letterPassA_kept _ hb
  have hpaHom : CodeFamily.Carrier.Hom
      ((oldCarrier S Os.word).tensor (chargedDCarrier period S.V S.W (wireDLetter period b)))
      ((chargedDCarrier period S.V S.W (wireDLetter period b)).tensor (oldCarrier S Os.word))
      (Os.letterPassA (wireDLetter period b)) := by
    rw [hpa]
    exact Os.oldPass _ hb
  have hE₁ := (Os.oldE.kron (CodeFamily.Carrier.Hom.id (wordLetterPassive Ot Xt.l Xt.word b).carrier)).comp
    (successive_hom (letterCable_hom Os Ot) hpaHom)
  have hE₂ := (Os.oldE.kron (CodeFamily.Carrier.Hom.id (letterWordPassive Ot Xt.l Xt.word b).carrier)).comp
    (successive_hom hpaHom (letterCable_hom Os Ot))
  have eA := passive_cable_of_read Kp Xs (wordLetterPassive Ot Xt.l Xt.word b) (Xs.cutCab_act _) _ hE₁
    (Xs.cutCab_read_passive (wordLetterPassive Ot Xt.l Xt.word b) _ (treeCable_wordLetter Os Xt.l Xt.word b))
  have eA' := passive_cable_of_read Kp Xs (letterWordPassive Ot Xt.l Xt.word b) (Xs.cutCab_act _) _ hE₂
    (Xs.cutCab_read_passive (letterWordPassive Ot Xt.l Xt.word b) _ (treeCable_letterWord Os Xt.l Xt.word b))
  have key : Kp.model.Intertwines
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (successiveCarrierPassage (listCable Os.letterPassA Ot.word) (Os.letterPassA (wireDLetter period b))) *
          ((Os.emb * Os.embᴴ) ⊗ₖ
            (1 : Matrix (oneSlotPt S × ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) × Fin q))
            (oneSlotPt S × ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) × Fin q)) ℂ)))
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
        (successiveCarrierPassage (Os.letterPassA (wireDLetter period b)) (listCable Os.letterPassA Ot.word)) *
          ((Os.emb * Os.embᴴ) ⊗ₖ
            (1 : Matrix (oneSlotPt S × (Fin q × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)))
            (oneSlotPt S × (Fin q × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))) ℂ)))
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ Xt.letterRead b)
      (Xt.letterRead b ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) :=
    passive_intertwines_of Kp Xs (wordLetterPassive Ot Xt.l Xt.word b)
      (letterWordPassive Ot Xt.l Xt.word b) (h := Xt.pass b) (Xt.pass_act b) (Xs.cutCab_act _) (Xs.cutCab_act _)
      ((pins_cut_out Os _).symm.trans eA) ((pins_cut_out Os _).symm.trans eA')
      (pairPassage_natural (Xt.letterRead_hom b)) sq
  have hU : ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
      (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ) *
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
      (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Fine.passInMat_adj_mul _ c1, Matrix.one_kronecker_one]
  have hswap := successive_swap_word (pairPassage (oldCarrier S Os.word))ᴴ (Os.letterPassA (wireDLetter period b))
    (listCable Os.letterPassA Ot.word) (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
    (pins_letter_swap hpaHom)
  have e2u : successiveCarrierPassage (Os.letterPassA (wireDLetter period b))
        (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ (listCable Os.letterPassA Ot.word)) =
      ((Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ ⊗ₖ
        (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ))ᴴ *
        successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
          (successiveCarrierPassage (Os.letterPassA (wireDLetter period b)) (listCable Os.letterPassA Ot.word)) *
        ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
          (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, hswap,
      Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Fine.passInMat_mul_adj _ c2,
      Matrix.one_kronecker_one, Matrix.mul_one]
  have hcomm : ((Os.emb * Os.embᴴ) ⊗ₖ
            (1 : Matrix (oneSlotPt S × (Fin q × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)))
        (oneSlotPt S × (Fin q × (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))) ℂ)) *
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ) =
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
        (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ) *
      ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (Fin q × openedIdx S Ot.word) (Fin q × openedIdx S Ot.word) ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.mul_one]
  have key2 := key.of_conj 1
    ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
      (Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ) 1
    ((Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word))ᴴ ⊗ₖ
      (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) hU (by simp)
    (A₁' := successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ
      (successiveCarrierPassage (listCable Os.letterPassA Ot.word) (Os.letterPassA (wireDLetter period b))) *
        ((Os.emb * Os.embᴴ) ⊗ₖ
          (1 : Matrix (oneSlotPt S × ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) × Fin q))
            (oneSlotPt S × ((WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) × Fin q)) ℂ)))
    (A₂' := successiveCarrierPassage (Os.letterPassA (wireDLetter period b))
      (successiveCarrierPassage (pairPassage (oldCarrier S Os.word))ᴴ (listCable Os.letterPassA Ot.word)) *
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (Fin q × openedIdx S Ot.word) (Fin q × openedIdx S Ot.word) ℂ)))
    (ML' := (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ
      ((Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)) * Xt.letterRead b))
    (MR' := ((Fine.passInMat (pairPassage (chargedDCarrier period S.V S.W (wireDLetter period b)))
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word)) * Xt.letterRead b) ⊗ₖ
      (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ))
    (by simp)
    (by rw [e2u]; simp only [Matrix.mul_assoc]; rw [hcomm])
    (by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
    (by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
  refine key2.of_reindex
    ((Equiv.refl (openedIdx S Os.word)).prodCongr
      (Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q)))
    (Equiv.refl _)
    ((Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q)).prodCongr
      (Equiv.refl (openedIdx S Os.word)))
    (Equiv.refl _) ?_ ?_ ?_ ?_
  · rw [← Matrix.submatrix_mul_equiv _ _ _
      ((Equiv.refl (openedIdx S Os.word)).prodCongr
        (Equiv.prodAssoc (oneSlotPt S) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) Ot.word) (Fin q)))]
    congr 1
    · unfold OpenedCode.openedCable
      rw [oldCables_adjoint, ← hpa, successiveCarrierPassage_assocReindex]
      rfl
    · ext ⟨i, ⟨a, w⟩, f⟩ ⟨i', ⟨a', w'⟩, f'⟩
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff, and_assoc]
  · simp only [Equiv.coe_refl, Matrix.submatrix_id_id]
    unfold OpenedCode.openedCable
    rw [oldCables_adjoint, ← hpa]
  · rw [Xt.passA_letterRead b]
    ext ⟨i, f, a, w⟩ ⟨i', ⟨a', w'⟩, f'⟩
    rfl
  · rw [Xt.passA_letterRead b]
    ext ⟨⟨f, a, w⟩, i⟩ ⟨⟨⟨a', w'⟩, f'⟩, i'⟩
    rfl

/-- **natPassL, cut** (Lemma 15.17): the cross law at every letter of charge `±1` of the left shore, from the squares of
the crossing with the passages of the second code through the letters `W`, `Wᵛ` at independent slot pairs. -/
theorem passL_intertwines_cut
    (sq : ∀ b, Kp.beside (R.wire Xs.l) (Xt.pass b) ≫
        Kp.place (Xs.cutCab (.tensor (.letter b) (WireTree.ofList Xt.l))) =
      Kp.place (Xs.cutCab (.tensor (WireTree.ofList Xt.l) (.letter b))) ≫ Kp.beside' (R.wire Xs.l) (Xt.pass b))
    (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a)
    (hl : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false) :
    Kp.model.Intertwines (successiveCarrierPassage (Os.openedCable Ot.word) (Os.passA a ha) *
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (openedIdx S Ot.word × Fin q) (openedIdx S Ot.word × Fin q) ℂ)))
      (successiveCarrierPassage (Os.passA a ha) (Os.openedCable Ot.word) *
        ((Os.emb * Os.embᴴ) ⊗ₖ (1 : Matrix (Fin q × openedIdx S Ot.word) (Fin q × openedIdx S Ot.word) ℂ)))
      ((1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ) ⊗ₖ Ot.passA a ha)
      (Ot.passA a ha ⊗ₖ (1 : Matrix (openedIdx S Os.word) (openedIdx S Os.word) ℂ)) := by
  obtain ⟨b, hab⟩ := exists_wireDLetter a ha hl
  rw [Xs.passA_eq_wire ha b hab, Xt.passA_eq_wire ha b hab]
  exact letter_intertwines_cut Kp Xs Xt b (sq b)
end LetterLaws

end SymPlGH.Evaluation.Odd.Record
