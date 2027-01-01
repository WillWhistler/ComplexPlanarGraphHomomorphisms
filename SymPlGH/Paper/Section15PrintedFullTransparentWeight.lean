module

public import SymPlGH.Paper.Section15FinePassagesLemma

@[expose] public section
/-!
# Lemma 15.26 (iii) at the weight of the support pair, as printed

Lemma 15.26 (iii) names the weight `w` of the support pair `(S, T, w)`: the wire `F_L` passes the part `Y` of the
leg on `S` by a realisable passage for which `w` is transparent, and `F_R` passes the support wire of the leg
`l(L, 1)` by one for which `C̃ w` is transparent.

* `OddSupportPair.weight`: the weight `w` of the support pair, read from its right unary: the conjugate of the
  right unary when the field of the pair is on the left (the right unary is its response), the right unary
  itself otherwise.
* `OddSupportPair.weight_case`: `w ≠ 0`, `supp w = S`, `supp Hw = T`, and the two readings of `w` and `H w` from
  the unaries of the pair.
* `lemma_15_26_iii_printed`: **Lemma 15.26** at a fine palette whose transparent weights are `w` itself on the
  side of the rows and `H w` (proportional to `C̃ w`) on the side of the columns, and every multiple of them
  (so also the normalised weight, with entries roots of unity on `S`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition
open SymPlGH.TwoSorted.FieldReaderCycle (leftColourEmbedding controlEmbedding)
open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical Matrix BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The field of the support pair is on the left: a word of grade one on the left shore is the left unary,
and the right unary is its response. -/
def OddSupportPair.FieldOnLeft (pair : OddSupportPair R) : Prop :=
  ∃ word : List (Fin P.leftFields.length), (word.map R.left_grade).sum ≡ 1 [MOD R.leftOrder] ∧
    pair.left.grade = 1 ∧ pair.right.grade = -1 ∧
    (∀ x, pair.left.gadget.tensor (fun _ => x.val) = gradedProductTable P.leftFields word (leftUnaryIndex x)) ∧
    (∀ y, pair.right.gadget.tensor (fun _ => y.val) =
      ∑ x, gradedProductTable P.leftFields word x * P.block x (rightUnaryIndex y))

/-- **The weight `w` of the support pair** `(S, T, w)` in complex coordinates: the conjugate of the right unary
when the field of the pair is on the left, the right unary itself when it is on the right. -/
def OddSupportPair.weight (pair : OddSupportPair R) : Fin q → ℂ :=
  if pair.FieldOnLeft then fun i => star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))
  else fun i => P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i))

theorem printedLeftSupport_iff (pair : OddSupportPair R) (i : Fin q) :
    i ∈ pair.leftSupport ↔ pair.left.gadget.tensor (fun _ => Sum.inl i) ≠ 0 := by
  have read := pair.left.gadget.swapShores_tensor (fun _ => rfl) (fun _ => Sum.inl i)
  change pair.left.swapShores.gadget.tensor (fun _ => Sum.inr i) = _ at read
  simp only [OddSupportPair.leftSupport,SelectedUnary.rightSupport,Finset.mem_filter,
    Finset.mem_univ,true_and,read]

theorem printedRightSupport_iff (pair : OddSupportPair R) (i : Fin q) :
    i ∈ pair.rightSupport ↔ pair.right.gadget.tensor (fun _ => Sum.inr i) ≠ 0 := by
  simp only [OddSupportPair.rightSupport,SelectedUnary.rightSupport,Finset.mem_filter,
    Finset.mem_univ,true_and]

/-- The source vector of the support pair together with the side of its field. -/
theorem OddSupportPair.exists_sourceSupport_branch (pair : OddSupportPair R)
    (hadamard : (core P).IsHadamard) :
    ∃ w : Fin q → ℂ, (w ≠ 0 ∧ (∀ a, w a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
      (∀ b, (core P *ᵥ w) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
      ((pair.right.grade = -1 ∧ ∀ i,
          w i = star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∨
        (pair.right.grade = 1 ∧ ∀ i,
          w i = P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∧
      ((pair.left.grade = 1 ∧ ∀ i, (core P *ᵥ w) i =
          (Fintype.card (Fin q) : ℂ) * star (P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) ∨
        (pair.left.grade = -1 ∧ ∀ i,
          (core P *ᵥ w) i = P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i))))) ∧
      ((pair.FieldOnLeft ∧ ∀ i,
          w i = star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∨
        (¬ pair.FieldOnLeft ∧ ∀ i, w i = P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) := by
  let embed := P.field.complexEmbedding
  let V := core P
  obtain ⟨a,active⟩ := pair.right.rightSupport_nonempty
  by_cases hb : pair.FieldOnLeft
  · obtain ⟨word,_,gL,gR,mark,response⟩ := id hb
    let t := gradedProductTable P.leftFields word
    let v : Fin q → ℂ := fun i => embed (t i)
    have before (i : Fin q) : v i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [printedLeftSupport_iff]
      have raw := mark (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = t i at raw
      rw [raw]
      exact map_ne_zero embed
    have after (i : Fin q) : (Vᵀ *ᵥ v) i ≠ 0 ↔ i ∈ pair.rightSupport := by
      rw [printedRightSupport_iff]
      have raw := response (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = ∑ x, t x * P.block x i at raw
      have value : embed (pair.right.gadget.tensor (fun _ => Sum.inr i)) = (Vᵀ *ᵥ v) i := by
        rw [raw,map_sum]
        simp only [map_mul,mulVec,dotProduct,transpose_apply,V,v,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [← value]
      exact map_ne_zero embed
    let w := star (Vᵀ *ᵥ v)
    have own (i : Fin q) : w i ≠ 0 ↔ i ∈ pair.rightSupport := star_ne_zero.trans (after i)
    have reverse : Vᵀᵀ *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v := by
      rw [show w = star (Vᵀ *ᵥ v) from rfl,mulVec_transpose,star_mulVec,
        vecMul_vecMul,hadamard.transpose.conjTranspose_mul,vecMul_smul,vecMul_one]
    have countLive : (Fintype.card (Fin q) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a⟩).ne'
    have image (i : Fin q) : (V *ᵥ w) i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [show V *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v by
          simpa only [transpose_transpose] using reverse,
        Pi.smul_apply,smul_eq_mul,mul_ne_zero_iff,Pi.star_apply,star_ne_zero,before,
        and_iff_right countLive]
    refine ⟨w,⟨fun dead => (own a).mpr active (congrFun dead a),own,image,Or.inl ⟨gR,fun i => ?_⟩,
      Or.inl ⟨gL,fun i => ?_⟩⟩,Or.inl ⟨hb,fun i => ?_⟩⟩
    · have raw := response (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = ∑ x, t x * P.block x i at raw
      have value : embed (pair.right.gadget.tensor (fun _ => Sum.inr i)) = (Vᵀ *ᵥ v) i := by
        rw [raw,map_sum]
        simp only [map_mul,mulVec,dotProduct,transpose_apply,V,v,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      change star ((Vᵀ *ᵥ v) i) = _
      rw [← value]
    · have raw := mark (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = t i at raw
      have hw : V *ᵥ w = (Fintype.card (Fin q) : ℂ) • star v := by
        simpa only [transpose_transpose] using reverse
      change (V *ᵥ w) i = _
      rw [hw, Pi.smul_apply, smul_eq_mul, Pi.star_apply, raw]
    · have raw := response (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = ∑ x, t x * P.block x i at raw
      have value : embed (pair.right.gadget.tensor (fun _ => Sum.inr i)) = (Vᵀ *ᵥ v) i := by
        rw [raw,map_sum]
        simp only [map_mul,mulVec,dotProduct,transpose_apply,V,v,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      change star ((Vᵀ *ᵥ v) i) = _
      rw [← value]
  · obtain ⟨word,_,gR,gL,mark,response⟩ := pair.original.resolve_left hb
    let t := gradedProductTable P.rightFields word
    let w : Fin q → ℂ := fun i => embed (t i)
    have before (i : Fin q) : w i ≠ 0 ↔ i ∈ pair.rightSupport := by
      rw [printedRightSupport_iff]
      have raw := mark (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = t i at raw
      rw [raw]
      exact map_ne_zero embed
    have after (i : Fin q) : (V *ᵥ w) i ≠ 0 ↔ i ∈ pair.leftSupport := by
      rw [printedLeftSupport_iff]
      have raw := response (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = ∑ y, t y * P.block i y at raw
      have value : embed (pair.left.gadget.tensor (fun _ => Sum.inl i)) = (V *ᵥ w) i := by
        rw [raw,map_sum]
        simp only [map_mul,mulVec,dotProduct,V,w,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      rw [← value]
      exact map_ne_zero embed
    refine ⟨w,⟨fun dead => (before a).mpr active (congrFun dead a),before,after,Or.inr ⟨gR,fun i => ?_⟩,
      Or.inr ⟨gL,fun i => ?_⟩⟩,Or.inr ⟨hb,fun i => ?_⟩⟩
    · have raw := mark (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = t i at raw
      change embed (t i) = _
      rw [raw]
    · have raw := response (⟨.inl i,rfl⟩ : UnmarkedUnary.Colour q q false)
      change pair.left.gadget.tensor (fun _ => Sum.inl i) = ∑ y, t y * P.block i y at raw
      have value : embed (pair.left.gadget.tensor (fun _ => Sum.inl i)) = (V *ᵥ w) i := by
        rw [raw,map_sum]
        simp only [map_mul,mulVec,dotProduct,V,w,core,of_apply]
        exact Finset.sum_congr rfl fun x _ => mul_comm _ _
      exact value.symm
    · have raw := mark (⟨.inr i,rfl⟩ : UnmarkedUnary.Colour q q true)
      change pair.right.gadget.tensor (fun _ => Sum.inr i) = t i at raw
      change embed (t i) = _
      rw [raw]

/-- **The weight of the support pair**: `w ≠ 0`, `supp w = S`, `supp Hw = T`, and the readings of `w` and `H w`
from the right and left unaries of the pair (Lemma 15.8). -/
theorem OddSupportPair.weight_case (pair : OddSupportPair R) (hadamard : (core P).IsHadamard) :
    pair.weight ≠ 0 ∧ (∀ a, pair.weight a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
      (∀ b, (core P *ᵥ pair.weight) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
      ((pair.right.grade = -1 ∧ ∀ i,
          pair.weight i = star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∨
        (pair.right.grade = 1 ∧ ∀ i,
          pair.weight i = P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∧
      ((pair.left.grade = 1 ∧ ∀ i, (core P *ᵥ pair.weight) i =
          (Fintype.card (Fin q) : ℂ) * star (P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) ∨
        (pair.left.grade = -1 ∧ ∀ i,
          (core P *ᵥ pair.weight) i = P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) := by
  obtain ⟨w, hw, hside⟩ := pair.exists_sourceSupport_branch hadamard
  have e : pair.weight = w := by
    funext i
    rcases hside with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [OddSupportPair.weight, h, ↓reduceIte]
      exact (h' i).symm
    · simp only [OddSupportPair.weight, h, ↓reduceIte]
      exact (h' i).symm
  rw [e]
  exact hw

theorem printedRight_comp (f : Colour q q true → P.field.K) :
    (fun j => f ⟨.inr j, rfl⟩) ∘ rightUnaryIndex = f := by
  funext x
  rcases x with ⟨a | b, typed⟩
  · cases typed
  · rfl

theorem printedLeft_comp (f : Colour q q false → P.field.K) :
    (fun j => f ⟨.inl j, rfl⟩) ∘ leftUnaryIndex = f := by
  funext x
  rcases x with ⟨a | b, typed⟩
  · rfl
  · cases typed

theorem printedMem_leftSupport (pair : OddSupportPair R) (j : Fin q) :
    j ∈ pair.leftSupport ↔ pair.left.gadget.tensor (fun _ => .inl j) ≠ 0 :=
  printedLeftSupport_iff pair j

theorem printedMem_rightSupport (pair : OddSupportPair R) (j : Fin q) :
    j ∈ pair.rightSupport ↔ pair.right.gadget.tensor (fun _ => .inr j) ≠ 0 :=
  printedRightSupport_iff pair j

/-- **The masks and the flat fields of a support pair at a given source vector** (for Lemma 13.11): every vector
`w₀` with the supports and the readings of the source vector of the pair is the source of masks and flat fields. -/
theorem OddSupportPair.exists_flatPalette_source (pair : OddSupportPair R)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (w₀ : Fin q → ℂ) (hw₀ : w₀ ≠ 0) (hS₀ : ∀ a, w₀ a ≠ 0 ↔ a ∈ pair.rightSupport)
    (hT₀ : ∀ b, (core P *ᵥ w₀) b ≠ 0 ↔ b ∈ pair.leftSupport)
    (hcase : (pair.right.grade = -1 ∧ ∀ i,
          w₀ i = star (P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i)))) ∨
        (pair.right.grade = 1 ∧ ∀ i,
          w₀ i = P.field.complexEmbedding (pair.right.gadget.tensor (fun _ => Sum.inr i))))
    (hcaseL : (pair.left.grade = 1 ∧ ∀ i, (core P *ᵥ w₀) i =
          (Fintype.card (Fin q) : ℂ) * star (P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) ∨
        (pair.left.grade = -1 ∧ ∀ i,
          (core P *ᵥ w₀) i = P.field.complexEmbedding (pair.left.gadget.tensor (fun _ => Sum.inl i)))) :
    ∃ F : pair.FlatPalette, F.source = w₀ := by
  obtain ⟨a₀, _⟩ := pair.right.rightSupport_nonempty
  have countLive : (Fintype.card (Fin q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨a₀⟩).ne'
  have resR := pair.right.flatSupportResources_of_finiteRawType (finite 1 _)
  have resL := pair.left.flatSupportResources_of_finiteRawType (finite 1 _)
  obtain ⟨fR, gR, ⟨placeFR⟩, ⟨placeGR⟩, offR, unitR, conjR, seedR⟩ :=
    pair.right.exists_flatPair_seed resR w₀ hcase
  obtain ⟨fL, gL, ⟨placeFL⟩, ⟨placeGL⟩, offL, unitL, conjL, seedL⟩ :=
    pair.left.exists_flatPair_seed_left resL (core P *ᵥ w₀) (Fintype.card (Fin q) : ℂ) countLive hcaseL
  obtain ⟨maskR⟩ := pair.right.nonempty_rightMask resR
  obtain ⟨maskL⟩ := pair.nonempty_leftMask (finite 1 _)
  exact ⟨{
    source := w₀
    source_ne := hw₀
    source_right := hS₀
    source_left := hT₀
    flatR := fun j => fR ⟨.inr j, rfl⟩
    coflatR := fun j => gR ⟨.inr j, rfl⟩
    flatL := fun j => fL ⟨.inl j, rfl⟩
    coflatL := fun j => gL ⟨.inl j, rfl⟩
    maskR := maskR
    maskL := maskL
    placeFlatR := PlacedUnaryField.recast rfl (printedRight_comp fR).symm placeFR
    placeCoflatR := PlacedUnaryField.recast rfl (printedRight_comp gR).symm placeGR
    placeFlatL := PlacedUnaryField.recast rfl (printedLeft_comp fL).symm placeFL
    placeCoflatL := PlacedUnaryField.recast rfl (printedLeft_comp gL).symm placeGL
    conjR := fun b => conjR ⟨.inr b, rfl⟩
    conjL := fun a => conjL ⟨.inl a, rfl⟩
    offR := fun a out => offR ⟨.inr a, rfl⟩ (not_not.mp fun h => out ((printedMem_rightSupport pair a).mpr h))
    unitR := fun a hit => unitR ⟨.inr a, rfl⟩ ((printedMem_rightSupport pair a).mp hit)
    offL := fun a out => offL ⟨.inl a, rfl⟩ (not_not.mp fun h => out ((printedMem_leftSupport pair a).mpr h))
    unitL := fun a hit => unitL ⟨.inl a, rfl⟩ ((printedMem_leftSupport pair a).mp hit)
    seedR := seedR
    seedL := seedL }, rfl⟩

/-- **The fine palette of a support pair at given masks and flat fields** (for Lemma 13.11): its flat field of
grade `−1` is, up to a nonzero scalar, the conjugate of the source vector of `F`, and its left flat field of grade
`−1` is, up to a nonzero scalar, `H` times that source. -/
theorem OddSupportPair.exists_supportFinePalette_flat (pair : OddSupportPair R) (F : pair.FlatPalette)
    (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N) (rightDivides : R.rightOrder ∣ N)
    (torsion : ∀ x y, P.block x y ^ N = 1) (hadamard : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    ∃ X : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      (∃ κ : ℂ, κ ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldR j) = κ * star (F.source j)) ∧
        ∃ κL : ℂ, κL ≠ 0 ∧ ∀ j, X.presentation.field.complexEmbedding (X.fieldL j) = κL * (core P *ᵥ F.source) j := by
  let e := P.field.complexEmbedding
  let FP := F.palette
  let Q := FP.presentation
  let G := FP.residuePalette.regraded N positive (threeGrades N) (threeGrades N)
    (threeGrades_lt positive) (threeGrades_lt positive)
  have finiteG : ∀ {n : ℕ} (word : Fin n → Bool), (ResidueBoundaryGadget.rays G word).Finite := by
    intro n word
    refine ((FP.finite_rays_of_original (finite n word)).subset ?_)
    exact ResidueBoundaryGadget.rays_regraded_subset FP.residuePalette N positive leftDivides rightDivides
      (threeGrades N) (threeGrades N) (threeGrades_lt positive) (threeGrades_lt positive)
      (F.palette_leftSame leftDivides positive) (F.palette_rightSame rightDivides positive) word
  let M : MarkedMirrorPlacement G :=
    { period := N
      positive := positive
      leftDivides := dvd_refl N
      rightDivides := dvd_refl N
      leftLabel := threeSwap
      rightLabel := threeSwap
      left_grade := threeSwap_grade positive
      right_grade := threeSwap_grade positive }
  have pred : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt positive), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have zero : ((0 : ℕ) : ZMod N) = 0 := Nat.cast_zero
  let gMaskR : PlacedUnaryField G true 0 (pair.right.rightMaskTable ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast zero rfl (rightLabelPlacement G (0 : Fin 3))
  let gFieldR : PlacedUnaryField G true (-1) (F.flatR ∘ rightUnaryIndex) :=
    PlacedUnaryField.recast pred rfl (rightLabelPlacement G (1 : Fin 3))
  let gMaskL : PlacedUnaryField G false 0 (pair.leftMaskTable ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast zero rfl (leftLabelPlacement G (0 : Fin 3))
  let gFieldL : PlacedUnaryField G false (-1) (F.flatL ∘ leftUnaryIndex) :=
    PlacedUnaryField.recast pred rfl (leftLabelPlacement G (1 : Fin 3))
  have edge (a b : Fin q) : Q.field.complexEmbedding (Q.block a b ^ (M.period - 1)) =
      star (Q.field.complexEmbedding (Q.block a b)) :=
    complexEmbedding_pow_pred Q positive torsion a b
  obtain ⟨hL, readL⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  obtain ⟨hR, readR⟩ := roots (Fintype.card (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))
    (by simp only [Fintype.card_fin]; exact Nat.div_le_self _ _)
  exact ⟨⟨Q, G, rfl, hadamard, rfl, fun a b => torsion a b, M, fun a b => torsion a b, edge,
    F.palette_leftConj, F.palette_rightConj, conj, keep, finiteG, pair.right.rightSupport_nonempty,
    pair.left.swapShores.rightSupport_nonempty, hL, hR, readL, readR, pair.right.rightMaskTable, gMaskR,
    pair.right.rightMaskTable_read e, F.flatR, gFieldR, F.offR, F.unitR, pair.leftMaskTable, gMaskL,
    pair.leftMaskTable_read, F.flatL, gFieldL, F.offL, F.unitL⟩, F.seedR, F.seedL⟩

end SymPlGH.Evaluation.Odd

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  MarkedRectangularOperator
open scoped Classical Matrix Kronecker

section Pair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : OddSupportPair R)
  (X : DoubleHadamardCharts P pair.rightSupport pair.leftSupport)

set_option maxHeartbeats 4000000 in
/-- **Lemma 15.26, (iii) at the weight of the pair, as printed.** When the field has a conjugation and the square
roots of `0, …, q`, both moduli divide a period `N` of the interaction, the core is Hadamard and the palette has
finite raw type, the support pair `(S, T, w)`, with `w = pair.weight` its weight (`supp w = S`, `supp Hw = T`), has
a fine palette `Xf` at which Lemma 15.26 holds with the weight `w` of the pair transparent for the passage `c` of
`F_L` through `Y`, and `H w` (proportional to `C̃ w`) transparent for the passage of `F_R` through the support wire
of the leg `l(L, 1)`; the same holds for every multiple `a w` and `b H w` (in particular for the normalised
weight). -/
theorem lemma_15_26_iii_printed (N : ℕ) (positive : 0 < N) (leftDivides : R.leftOrder ∣ N)
    (rightDivides : R.rightOrder ∣ N) (torsion : ∀ x y, P.block x y ^ N = 1) (had : (core P).IsHadamard)
    (finite : ∀ n (word : Fin n → Bool), (ResidueBoundaryGadget.rays R word).Finite)
    (conj : P.field.K →+* P.field.K)
    (keep : ∀ a, P.field.complexEmbedding (conj a) = star (P.field.complexEmbedding a))
    (roots : ∀ n ≤ q, ∃ root : P.field.K, P.field.complexEmbedding root = balancedCopyScale n) :
    pair.weight ≠ 0 ∧ (∀ a, pair.weight a ≠ 0 ↔ a ∈ pair.rightSupport) ∧
      (∀ b, (core P *ᵥ pair.weight) b ≠ 0 ↔ b ∈ pair.leftSupport) ∧
    ∃ Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport,
      (∀ (a : ℂ) φ φ', passageBlock (X.rightForm.chargedFineCrossing (star fun s : pair.rightSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s)))))
            φ' φ *ᵥ (a • fun s : pair.rightSupport => pair.weight (X.right.column.symm (X.right.referenceClass, s))) =
        if φ' = φ then (a • fun s : pair.rightSupport => pair.weight (X.right.column.symm (X.right.referenceClass, s)))
          else 0) ∧
      (∀ (b : ℂ) ψ ψ', passageBlock (X.leftForm.chargedFineCrossing fun t : pair.leftSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t))))
            ψ' ψ *ᵥ (b • fun t : pair.leftSupport =>
              (core P *ᵥ pair.weight) (X.left.column.symm (X.left.referenceClass, t))) =
        if ψ' = ψ then (b • fun t : pair.leftSupport =>
              (core P *ᵥ pair.weight) (X.left.column.symm (X.left.referenceClass, t)))
          else 0) ∧
      type_of% (lemma_15_26 pair X had Xf) := by
  obtain ⟨hw0, hS, hT, hcase, hcaseL⟩ := pair.weight_case had
  obtain ⟨F, hF⟩ := pair.exists_flatPalette_source finite pair.weight hw0 hS hT hcase hcaseL
  obtain ⟨Xf, ⟨κ, hκ, hR⟩, ⟨κL, hκL, hL⟩⟩ :=
    pair.exists_supportFinePalette_flat F N positive leftDivides rightDivides torsion had finite conj keep roots
  rw [hF] at hR hL
  refine ⟨hw0, hS, hT, Xf, fun a φ φ' => ?_, fun b ψ ψ' => ?_, lemma_15_26 pair X had Xf⟩
  · have e : (star fun s : pair.rightSupport =>
        Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s)))) =
        star κ • fun s : pair.rightSupport => pair.weight (X.right.column.symm (X.right.referenceClass, s)) := by
      funext s
      simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, hR, star_mul', star_star]
    have ht := (Xf.fineSupportWireBarred X.right X.rightForm).2.2.2.2.2.2.2.1
    have h1 : passageBlock (X.rightForm.chargedFineCrossing (star fun s : pair.rightSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldR (X.right.column.symm (X.right.referenceClass, s)))))
            φ' φ *ᵥ (fun s : pair.rightSupport => pair.weight (X.right.column.symm (X.right.referenceClass, s))) =
        if φ' = φ then (fun s : pair.rightSupport => pair.weight (X.right.column.symm (X.right.referenceClass, s)))
          else 0 := by
      refine mulVec_eq_ite_of_smul _ _ (star_ne_zero.mpr hκ) (fun φ φ' => ?_) φ φ'
      rw [← e]
      exact ht φ φ'
    rw [Matrix.mulVec_smul, h1]
    split_ifs <;> simp
  · have e : (fun t : pair.leftSupport =>
        Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t)))) =
        κL • fun t : pair.leftSupport => (core P *ᵥ pair.weight) (X.left.column.symm (X.left.referenceClass, t)) := by
      funext t
      simp only [Pi.smul_apply, smul_eq_mul, hL]
    have ht := (Xf.transpose.fineSupportWire X.left X.leftForm).2.2.2.2.2.2.2.1
    have h1 : passageBlock (X.leftForm.chargedFineCrossing fun t : pair.leftSupport =>
          Xf.presentation.field.complexEmbedding (Xf.fieldL (X.left.column.symm (X.left.referenceClass, t))))
            ψ' ψ *ᵥ (fun t : pair.leftSupport => (core P *ᵥ pair.weight) (X.left.column.symm (X.left.referenceClass, t))) =
        if ψ' = ψ then (fun t : pair.leftSupport =>
            (core P *ᵥ pair.weight) (X.left.column.symm (X.left.referenceClass, t))) else 0 := by
      refine mulVec_eq_ite_of_smul _ _ hκL (fun ψ ψ' => ?_) ψ ψ'
      rw [← e]
      exact ht ψ ψ'
    rw [Matrix.mulVec_smul, h1]
    split_ifs <;> simp

end Pair

end SymPlGH.Paper.Section15Steps
