module

public import SymPlGH.Evaluation.Odd.Record.TwoPairMatRead
public import SymPlGH.Evaluation.Odd.Fine.SecondPairFrame

/-!
# The reading over two slot pairs from the frame of the cell (Lemma 15.17)

The proof of Lemma 15.17 (`K := A ⊗ B` with the old symmetry ordering the factors; the
relative crossing of Lemma 15.16 between `X¹` and `Y²` is transported through the base change) and the base change
(the inverse passages).

In the frame of the cell the second slot pair holds a second pair of points; read on two pairs of points, a map of
words read at the cell is the identity on the first pair beside its reading on the second (`Fine.SecondPair.pairLift`),
and the exchange of the second slot pair with the cell is the passage of the pins through the pins
(`pairPassage_pin_eq_cross`: the self-crossings of the two outer codes, the mixed crossings being literal). In the
free openings (`OnePairRead.twoPairRead`):

* a map of the second factor beside, or in front of, the first factor is its reading on the second pair
  (`besideMat_eq_pairLift`, `besideMat'_eq_pairLift`);
* a map placed at the first pair, natural for the outer codes passing the pins and the word, is its reading on the
  second pair conjugated by the passage of the pins through the pins (`placeMat_eq_pinConj`): the pins of the second
  pair, passed behind the word, come back across the word and the first pins (`pinBehind_pinPass`).

So the vanishing of the expression of a square read on the two pairs, with the exchange of the second pair with the
cell inserted at the maps of the second factor, gives the square in the free openings (`twoPairRead_sq_of_pairs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Abstract

variable {A Ws Wt Wt' : Type} [Fintype A] [DecidableEq A] [Fintype Ws] [DecidableEq Ws] [Fintype Wt]
  [DecidableEq Wt] [Fintype Wt'] [DecidableEq Wt']

/-- **The base change of the second pins is the opening of their passage beside the first pins.** -/
theorem pinChange_eq_kron (c : Matrix (Ws × A) (A × Ws) ℂ) :
    pinChange (Wt := Wt) c = ((1 : Matrix A A ℂ) ⊗ₖ (Fine.passInMat c Wt)ᴴ).submatrix (Equiv.prodAssoc A A (Ws × Wt))
      (Equiv.prodAssoc A Ws (A × Wt)) := by
  ext ⟨⟨a, a'⟩, ws, wt⟩ ⟨⟨b, ws'⟩, b', wt'⟩
  simp only [pinChange, Fine.passInMat, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Equiv.prodAssoc_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
  by_cases h : wt = wt'
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **A map read beside the first pins after the base change is the identity on them beside the reading of the map
moved past the first word.** -/
theorem pinChange_conj (c : Matrix (Ws × A) (A × Ws) ℂ) (g : Matrix (A × Wt') (A × Wt) ℂ) :
    pinChange (Wt := Wt') c * ((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ g) * (pinChange (Wt := Wt) c)ᴴ =
      ((1 : Matrix A A ℂ) ⊗ₖ Fine.ltensorMat c g).submatrix (Equiv.prodAssoc A A (Ws × Wt'))
        (Equiv.prodAssoc A A (Ws × Wt)) := by
  have hg : ((1 : Matrix (A × Ws) (A × Ws) ℂ) ⊗ₖ g) =
      ((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix Ws Ws ℂ) ⊗ₖ g)).submatrix (Equiv.prodAssoc A Ws (A × Wt'))
        (Equiv.prodAssoc A Ws (A × Wt)) := by
    ext ⟨⟨a, ws⟩, x⟩ ⟨⟨b, ws'⟩, y⟩
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.prodAssoc_apply, Matrix.one_apply,
      Prod.mk.injEq]
    by_cases h1 : a = b <;> by_cases h2 : ws = ws' <;> simp [h1, h2]
  rw [pinChange_eq_kron, pinChange_eq_kron, hg, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]
  rfl

/-- **The second pins carried behind a word come back across the word and the first pins by the inverse of the
passage of the pins through the pins.** -/
theorem pinBehind_pinPass (pp : Matrix (A × A) (A × A) ℂ) (c : Matrix (Ws × A) (A × Ws) ℂ) (hc : cᴴ * c = 1) :
    (successiveCarrierPassage pp c)ᴴ * pinBehind c =
      (ppᴴ ⊗ₖ (1 : Matrix Ws Ws ℂ)).submatrix (Equiv.prodAssoc A A Ws).symm id := by
  have hS : ∀ x y, (∑ p : Ws × A, star (c p x) * c p y) = if x = y then 1 else 0 := by
    intro x y
    have := congrFun (congrFun hc x) y
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using this
  ext ⟨u, x, y⟩ ⟨⟨b, b'⟩, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Matrix.conjTranspose_apply, successiveCarrierPassage_apply, pinBehind,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, star_sum, star_mul',
    Equiv.prodAssoc_symm_apply, id]
  rw [Finset.sum_eq_single b (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul]
  have hS' : ∀ h : A, (∑ y₁ : Ws, ∑ u₁ : A, star (c (y₁, u₁) (h, y)) * c (y₁, u₁) (b', w)) =
      if (h, y) = (b', w) then 1 else 0 := fun h => by rw [← hS, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  refine (Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  rw [Finset.sum_eq_single b' ?_ ?_]
  · simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hS' b']
    simp
  · intro h _ hh
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hS' h]
    simp [hh]
  · simp

end Abstract

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **The passage of the pins through the pins is the self-crossings of the two outer codes**, between the points of
the two pairs (the mixed crossings are literal). -/
theorem pairPassage_pin_eq_cross :
    pairPassage (pinCarrier S) = (Fine.SecondPair.cross₀ (F := S.outer) * Fine.SecondPair.cross₁ :
      Matrix (Fine.PairPts S.outer) (Fine.PairPts S.outer) ℂ) := by
  rw [show pairPassage (pinCarrier S) =
    successiveCablePassage ((linePins S.outer).pass false) ((linePins S.outer).pass true) from rfl]
  ext ⟨⟨x₁, x₂⟩, q₁, q₂⟩ ⟨⟨r₁, r₂⟩, c₁, c₂⟩
  rw [linePins_cable_apply S.outer (outer_mixed_block S (by decide)) (outer_mixed_block S (by decide)),
    Matrix.mul_apply, Finset.sum_eq_single ((r₁, x₂), (c₁, q₂))]
  · simp [Fine.SecondPair.cross₀, Fine.SecondPair.cross₁]
  · rintro ⟨⟨z₁, z₂⟩, e₁, e₂⟩ _ hz
    simp only [Fine.SecondPair.cross₀, Fine.SecondPair.cross₁, Matrix.of_apply]
    by_cases h0 : x₂ = z₂ ∧ q₂ = e₂
    · by_cases h1 : z₁ = r₁ ∧ e₁ = c₁
      · exact absurd (by rw [h0.1, h0.2, h1.1, h1.2]) hz
      · rw [ite_eq_right h1, mul_zero]
    · rw [ite_eq_right h0, zero_mul]
  · simp

/-- The pair passage of the pin carrier is the crossing. -/
theorem pairPassage_pin_eq_cross' :
    pairPassage (pinCarrier S) = (Fine.SecondPair.cross₁ (F := S.outer) * Fine.SecondPair.cross₀ :
      Matrix (Fine.PairPts S.outer) (Fine.PairPts S.outer) ℂ) := by
  have sa : ∀ s, (S.outer.cross s s)ᴴ = S.outer.cross s s := fun s => (S.outer.opposite s s).symm
  have h0 : (Fine.SecondPair.cross₀ (F := S.outer))ᴴ = Fine.SecondPair.cross₀ := by
    ext b a
    simp only [Fine.SecondPair.cross₀, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero]
    refine if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ ?_ rfl
    rw [← Matrix.conjTranspose_apply (S.outer.cross false false), sa]
  have h1 : (Fine.SecondPair.cross₁ (F := S.outer))ᴴ = Fine.SecondPair.cross₁ := by
    ext b a
    simp only [Fine.SecondPair.cross₁, Matrix.conjTranspose_apply, Matrix.of_apply, apply_ite star, star_zero]
    refine if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ ?_ rfl
    rw [← Matrix.conjTranspose_apply (S.outer.cross true true), sa]
  rw [← pairPassage_pin_selfAdjoint, pairPassage_pin_eq_cross, Matrix.conjTranspose_mul, h0, h1]

/-- The pair passage of the pin carrier is an involution. -/
theorem pairPassage_pin_mul_self : pairPassage (pinCarrier S) * pairPassage (pinCarrier S) = 1 := by
  conv_lhs => arg 1; rw [← pairPassage_pin_selfAdjoint]
  exact (pairPassage_unitary (pinCarrier S)).1

namespace OnePairRead

variable (R : OnePairRead S)

/-- **A map of the second factor beside the first is its reading on the second pair.** -/
theorem besideMat_eq_pairLift (U : R.𝒜) {T T' : R.𝒜} {h : T ⟶ T'} (hh : R.act h) :
    R.besideMat U h = Fine.SecondPair.pairLift (F := S.outer) (R.read (U ◁ h)) := by
  rw [R.read_whiskerLeft U hh]
  unfold besideMat
  rw [pinChange_conj]
  ext ⟨⟨a, a'⟩, t⟩ ⟨⟨b, b'⟩, t'⟩
  simp only [Matrix.submatrix_apply, Fine.SecondPair.pairLift, Matrix.of_apply, Prod.map_apply, id,
    Equiv.prodAssoc_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]

/-- **A map of the first factor in front of the second is its reading on the second pair.** -/
theorem besideMat'_eq_pairLift (U : R.𝒜) {T T' : R.𝒜} {h : T ⟶ T'} (hh : R.act h) :
    R.besideMat' U h = Fine.SecondPair.pairLift (F := S.outer) (R.read (h ▷ U)) := by
  rw [R.read_whiskerRight hh U]
  ext ⟨⟨a, a'⟩, t⟩ ⟨⟨b, b'⟩, t'⟩
  simp only [besideMat', Matrix.submatrix_apply, Fine.SecondPair.pairLift, Matrix.of_apply, Prod.map_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fine.rtensorMat]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab]

/-- The passage of a front pin through the pins and a word. -/
abbrev pinWordPass (U : R.𝒜) :
    Matrix ((oneSlotPt S × R.idx U) × oneSlotPt S) (oneSlotPt S × (oneSlotPt S × R.idx U)) ℂ :=
  successiveCarrierPassage (pairPassage (pinCarrier S)) (R.pass U)

/-- **A map placed at the first pair, natural for the outer codes passing the pins and the word, is its reading on the
second pair conjugated by the passage of the pins through the pins.** -/
theorem placeMat_eq_pinConj {U V : R.𝒜} (g : U ⟶ V) (hU : (R.pass U)ᴴ * R.pass U = 1)
    (hV : (R.pass V)ᴴ * R.pass V = 1) (hU' : R.pass U * (R.pass U)ᴴ = 1)
    (hn : R.pinWordPass V * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read g) =
      (R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * R.pinWordPass U) :
    (pinBehind (R.pass V))ᴴ * (R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pinBehind (R.pass U) =
      (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx V) (R.idx V) ℂ)) *
        Fine.SecondPair.pairLift (F := S.outer) (R.read g) *
        (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx U) (R.idx U) ℂ)) := by
  obtain ⟨pp1, pp2⟩ := pairPassage_unitary (pinCarrier S)
  obtain ⟨_, uU⟩ := successiveCarrierPassage_unitary (pairPassage (pinCarrier S)) (R.pass U) pp1 pp2 hU hU'
  have hr : R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) =
      R.pinWordPass V * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read g) * (R.pinWordPass U)ᴴ := by
    rw [hn, Matrix.mul_assoc, uU, Matrix.mul_one]
  have QU := pinBehind_pinPass (pairPassage (pinCarrier S)) (R.pass U) hU
  have QV := pinBehind_pinPass (pairPassage (pinCarrier S)) (R.pass V) hV
  rw [pairPassage_pin_selfAdjoint] at QU QV
  have hL : Fine.SecondPair.pairLift (F := S.outer) (R.read g) =
      ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read g).submatrix (Equiv.prodAssoc _ _ _)
        (Equiv.prodAssoc _ _ _) := by
    ext ⟨⟨a, a'⟩, t⟩ ⟨⟨b, b'⟩, t'⟩
    simp only [Fine.SecondPair.pairLift, Matrix.of_apply, Matrix.submatrix_apply, Equiv.prodAssoc_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab]
  calc (pinBehind (R.pass V))ᴴ * (R.read g ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * pinBehind (R.pass U)
      = ((R.pinWordPass V)ᴴ * pinBehind (R.pass V))ᴴ *
          ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read g) *
          ((R.pinWordPass U)ᴴ * pinBehind (R.pass U)) := by
        rw [hr, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        have key : ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read g) =
            (Fine.SecondPair.pairLift (F := S.outer) (R.read g)).submatrix (Equiv.prodAssoc _ _ _).symm
              (Equiv.prodAssoc _ _ _).symm := by
          rw [hL, Matrix.submatrix_submatrix]
          simp
        rw [QU, QV, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
          pairPassage_pin_selfAdjoint, key, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_id_id]

/-- **The square in the free openings from its reading on the two pairs** (Lemma 15.17): for maps `x`, `x′` placed at
the first pair, natural for the outer codes passing the pins and the word, and a map `h` of the second factor, the
vanishing of `x′ · Π (U ◁ h) Π − Π (h ▷ U) Π · x` read on the two pairs, `Π` the passage of the pins through the pins,
gives the square `beside U h ≫ place x′ = place x ≫ beside' U h`. -/
theorem twoPairRead_sq_of_pairs (U : R.𝒜) {T T' : R.𝒜} {h : T ⟶ T'} (hh : R.act h) (x : U ⊗ T ⟶ T ⊗ U)
    (x' : U ⊗ T' ⟶ T' ⊗ U) (hpass : ∀ Z : R.𝒜, (R.pass Z)ᴴ * R.pass Z = 1 ∧ R.pass Z * (R.pass Z)ᴴ = 1)
    (hn : R.pinWordPass (T ⊗ U) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read x) =
      (R.read x ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * R.pinWordPass (U ⊗ T))
    (hn' : R.pinWordPass (T' ⊗ U) * ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ R.read x') =
      (R.read x' ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) * R.pinWordPass (U ⊗ T'))
    (hG : Fine.SecondPair.pairLift (F := S.outer) (R.read x') *
        ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (U ⊗ T')) (R.idx (U ⊗ T')) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) (R.read (U ◁ h)) *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (U ⊗ T)) (R.idx (U ⊗ T)) ℂ))) -
      ((pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (T' ⊗ U)) (R.idx (T' ⊗ U)) ℂ)) *
          Fine.SecondPair.pairLift (F := S.outer) (R.read (h ▷ U)) *
          (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (T ⊗ U)) (R.idx (T ⊗ U)) ℂ))) *
        Fine.SecondPair.pairLift (F := S.outer) (R.read x) = 0) :
    (R.twoPairRead).beside U h ≫ (R.twoPairRead).place x' = (R.twoPairRead).place x ≫ (R.twoPairRead).beside' U h := by
  rw [twoPairRead_sq_iff]
  change ((pinBehind (R.pass (T' ⊗ U)))ᴴ * (R.read x' ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
      pinBehind (R.pass (U ⊗ T'))) * R.besideMat U h =
    R.besideMat' U h * ((pinBehind (R.pass (T ⊗ U)))ᴴ * (R.read x ⊗ₖ (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ)) *
      pinBehind (R.pass (U ⊗ T)))
  have ki : ∀ Z : Type, ∀ [Fintype Z] [DecidableEq Z],
      (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Z Z ℂ)) * (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix Z Z ℂ)) = 1 :=
    fun Z _ _ => by rw [← Matrix.mul_kronecker_mul, pairPassage_pin_mul_self, Matrix.one_mul,
      Matrix.one_kronecker_one]
  rw [R.besideMat_eq_pairLift U hh, R.besideMat'_eq_pairLift U hh,
    R.placeMat_eq_pinConj x' (hpass _).1 (hpass _).1 (hpass _).2 hn',
    R.placeMat_eq_pinConj x (hpass _).1 (hpass _).1 (hpass _).2 hn]
  have e := congrArg (fun M => (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (T' ⊗ U)) (R.idx (T' ⊗ U)) ℂ)) * M *
    (pairPassage (pinCarrier S) ⊗ₖ (1 : Matrix (R.idx (U ⊗ T)) (R.idx (U ⊗ T)) ℂ))) hG
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_zero, Matrix.zero_mul] at e
  rw [sub_eq_zero] at e
  simp only [Matrix.mul_assoc] at e ⊢
  rw [ki, Matrix.mul_one] at e
  simp only [← Matrix.mul_assoc] at e ⊢
  rw [ki, Matrix.one_mul] at e
  exact e

end OnePairRead

section Reindex

variable {A W W' I J I' J' : Type} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W] [Fintype W']
  [DecidableEq W'] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype I'] [DecidableEq I'] [Fintype J']
  [DecidableEq J']

/-- The successive carrier passage commutes with reindexing. -/
theorem successiveCarrierPassage_reindex (pp : Matrix (A × A) (A × A) ℂ) (c : Matrix (W × A) (A × W) ℂ) (f : W' ≃ W) :
    successiveCarrierPassage pp (c.submatrix (Prod.map f id) (Prod.map id f)) =
      (successiveCarrierPassage pp c).submatrix (Prod.map (Prod.map id f) id) (Prod.map id (Prod.map id f)) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, x₀, y₀⟩
  simp [successiveCarrierPassage_apply]

/-- `1 ⊗ M` reindexed is `1 ⊗` the reindexed `M`. -/
theorem one_kron_submatrix (M : Matrix I J ℂ) (f : I' → I) (g : J' → J) :
    (1 : Matrix A A ℂ) ⊗ₖ M.submatrix f g = ((1 : Matrix A A ℂ) ⊗ₖ M).submatrix (Prod.map id f) (Prod.map id g) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp

/-- `M ⊗ 1` reindexed is the reindexed `M ⊗ 1`. -/
theorem submatrix_kron_one (M : Matrix I J ℂ) (f : I' → I) (g : J' → J) :
    M.submatrix f g ⊗ₖ (1 : Matrix A A ℂ) = (M ⊗ₖ (1 : Matrix A A ℂ)).submatrix (Prod.map f id) (Prod.map g id) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp

end Reindex

namespace RealizedCode

variable {R : OnePairRead S} {Os : OpenedCode S} (Xs : RealizedCode R Os)

end RealizedCode

end SymPlGH.Evaluation.Odd.Record
