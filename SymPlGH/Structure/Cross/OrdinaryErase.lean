module

public import SymPlGH.Problem.Actual.ActualCrossTranspose
public import SymPlGH.Problem.Actual.ActualCrossTorus
public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import SymPlGH.Problem.Native.NativePhaseCycleUniform
public import SymPlGH.Util.SharedFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Erasing the sorts of an actual cross gadget in ordinary mode

Section 24: after erasing the sorts, an actual
cross gadget of `B` is an ordinary gadget with the same table, and the
whole cross family is closed under transposition.
Interchanging the sorts in any actual cross gadget is possible because `B`
is symmetric, so the relation lattice of Section 22 is invariant under
transposition of entry positions.

In ordinary mode both shores of the sorted double carry the same `q`
colours and the block is symmetric. `actualBinaryValue_shoreColour`: the
value of an actual cross gadget at a left colour `x` and a right colour `y`
is the ordinary value of the same plane graph with every edge labelled by
the block (Section 18 language of `coloredSignature`); the private shore tags
disappear. `ActualBipartiteBinary.mirror` interchanges the sorts of a
transposed gadget, so its value at `(x, y)` is the value of the original at
`(y, x)` (`actualBinaryValue_mirror`). Hence the saturated relations are
invariant under transposition (`RespectsActualCrossRelations.transposeCross`).
-/

noncomputable section

namespace SymPlGH.Structure.Cross

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom PlanarHom.TwoTerminal SymPlGH.TwoSorted.TwinPhaseCompletionData
open scoped Classical BigOperators

section Colours

variable {q : ℕ}

/-- The colour of the sorted double on shore `a` with ordinary number `i`. -/
def shoreColour (q : ℕ) (a : Fin 2) (i : Fin q) : Fin (q + q) :=
  if a = 0 then Fin.castAdd q i else Fin.natAdd q i

/-- The ordinary number of a colour of the sorted double. -/
def foldColour (i : Fin (q + q)) : Fin q := Sum.elim id id (finSumFinEquiv.symm i)

/-- Every element of `Fin 2` is 0 or 1. -/
alias fin2_cases := SymPlGH.Shared.fin2_cases

/-- Shore 0 colours are the first `q` colours. -/
@[simp] theorem shoreColour_zero (i : Fin q) : shoreColour q 0 i = Fin.castAdd q i := by
  simp [shoreColour]

/-- Shore 1 colours are the last `q` colours. -/
@[simp] theorem shoreColour_one (i : Fin q) : shoreColour q 1 i = Fin.natAdd q i := by
  simp [shoreColour]

/-- Left colours are on side false. -/
theorem colourSide_castAdd (i : Fin q) : colourSide (Fin.castAdd q i : Fin (q + q)) = false := by
  unfold colourSide
  rw [finSumFinEquiv_symm_apply_castAdd]

/-- Right colours are on side true. -/
theorem colourSide_natAdd (i : Fin q) : colourSide (Fin.natAdd q i : Fin (q + q)) = true := by
  unfold colourSide
  rw [finSumFinEquiv_symm_apply_natAdd]

/-- Folding a left colour gives its index. -/
theorem foldColour_castAdd (i : Fin q) : foldColour (Fin.castAdd q i : Fin (q + q)) = i := by
  unfold foldColour
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Folding a right colour gives its index. -/
theorem foldColour_natAdd (i : Fin q) : foldColour (Fin.natAdd q i : Fin (q + q)) = i := by
  unfold foldColour
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Folding a shore colour gives its index. -/
@[simp] theorem foldColour_shoreColour (a : Fin 2) (i : Fin q) :
    foldColour (shoreColour q a i) = i := by
  obtain rfl | rfl := fin2_cases a
  · rw [shoreColour_zero, foldColour_castAdd]
  · rw [shoreColour_one, foldColour_natAdd]

/-- Shore colours lie in the cross domain of their shore. -/
theorem shoreColour_mem (a : Fin 2) (i : Fin q) : shoreColour q a i ∈ crossDomains q q a := by
  change colourSide (shoreColour q a i) = decide (a = 1)
  obtain rfl | rfl := fin2_cases a
  · rw [shoreColour_zero, colourSide_castAdd]
    rfl
  · rw [shoreColour_one, colourSide_natAdd]
    rfl

/-- A colour in a cross domain is the shore colour of its fold. -/
theorem shoreColour_foldColour {a : Fin 2} {i : Fin (q + q)} (h : i ∈ crossDomains q q a) :
    shoreColour q a (foldColour i) = i := by
  change colourSide i = decide (a = 1) at h
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    change colourSide (Fin.castAdd q j : Fin (q + q)) = decide (a = 1) at h
    change shoreColour q a (foldColour (Fin.castAdd q j : Fin (q + q))) = Fin.castAdd q j
    rw [colourSide_castAdd] at h
    rw [foldColour_castAdd]
    obtain rfl | rfl := fin2_cases a
    · exact shoreColour_zero j
    · exact absurd h (by decide)
  | inr j =>
    change colourSide (Fin.natAdd q j : Fin (q + q)) = decide (a = 1) at h
    change shoreColour q a (foldColour (Fin.natAdd q j : Fin (q + q))) = Fin.natAdd q j
    rw [colourSide_natAdd] at h
    rw [foldColour_natAdd]
    obtain rfl | rfl := fin2_cases a
    · exact absurd h (by decide)
    · exact shoreColour_one j

/-- Each shore colour map is injective. -/
theorem shoreColour_injective (a : Fin 2) : Function.Injective (shoreColour q a) := by
  intro i j h
  have := congrArg foldColour h
  rwa [foldColour_shoreColour, foldColour_shoreColour] at this

/-- On opposite shores, the symmetric block reads the block. -/
theorem symmetricBlock_shoreColour {K : Type} [Zero K] {B : Fin q → Fin q → K}
    (symm : ∀ x y, B x y = B y x) {a b : Fin 2} (hab : a ≠ b) (u w : Fin q) :
    symmetricBlock B (shoreColour q a u) (shoreColour q b w) = B u w := by
  unfold symmetricBlock
  obtain rfl | rfl := fin2_cases a <;> obtain rfl | rfl := fin2_cases b
  · exact absurd rfl hab
  · rw [shoreColour_zero, shoreColour_one, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd]
  · rw [shoreColour_zero, shoreColour_one, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd]
    exact symm w u
  · exact absurd rfl hab

/-- The other shore. -/
def otherShore (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

/-- Other shores differ exactly when the shores differ. -/
theorem otherShore_ne_iff (a b : Fin 2) : otherShore a ≠ otherShore b ↔ a ≠ b := by
  obtain rfl | rfl := fin2_cases a <;> obtain rfl | rfl := fin2_cases b <;> decide

/-- A shore different from another is the other shore. -/
theorem eq_otherShore_of_ne {a b : Fin 2} (h : a ≠ b) : a = otherShore b := by
  obtain rfl | rfl := fin2_cases a <;> obtain rfl | rfl := fin2_cases b <;> simp_all [otherShore]

end Colours

/-- The same plane graph with every private sort interchanged, read at the
other pair of exposed shores. -/
def reshoreGadget {s t : Fin 2} (A : ActualBipartiteBinary s t) (s' t' : Fin 2) (hs : s' ≠ s)
    (ht : t' ≠ t) : ActualBipartiteBinary s' t' where
  privateVertices := A.privateVertices
  edges := A.edges
  graph := A.graph
  privateTag := fun j => otherShore (A.privateTag j)
  plane := A.plane
  cross := by
    have read : ∀ v, TwoTerminal.extend s' t' (fun j => otherShore (A.privateTag j)) v =
        otherShore (TwoTerminal.extend s t A.privateTag v) := by
      intro v
      rcases v with b | v
      · cases b
        · exact eq_otherShore_of_ne hs
        · exact eq_otherShore_of_ne ht
      · rfl
    intro k
    rw [read, read]
    exact (otherShore_ne_iff _ _).mpr (A.cross k)

/-- **(Lemma 24.1)**: the transposed gadget with its sorts interchanged, again a
left-to-right actual cross gadget. -/
def mirrorGadget (A : ActualBipartiteBinary 0 1) : ActualBipartiteBinary 0 1 :=
  reshoreGadget A.transpose 0 1 (by decide) (by decide)

namespace TwinData

variable {F : ExactFieldPresentation} {q c d : ℕ} (D : TwinPhaseCompletionData F q q c d)

/-- **(for Theorem 24.2)**: an actual cross gadget of a symmetric ordinary edge, with its
sorts erased, is the ordinary plane gadget with every edge labelled by the
block. -/
theorem actualBinaryValue_shoreColour
    (symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x)
    {s t : Fin 2} (A : ActualBipartiteBinary s t) (x y : Fin q) :
    D.actualBinaryValue A (shoreColour q s x) (shoreColour q t y) =
      coloredSignature A.graph (fun _ => Matrix.of D.originalPresentation.block) (fun _ => 1) x y := by
  let B : Fin q → Fin q → F.K := D.originalPresentation.block
  let NT : Matrix (Fin (q + q)) (Fin (q + q)) F.K := D.nativeTable
  let lift (κ : Fin A.privateVertices → Fin q) : Fin A.privateVertices → Fin (q + q) :=
    fun j => shoreColour q (A.privateTag j) (κ j)
  have liftInj : Function.Injective lift := by
    intro κ κ' h
    funext j
    exact shoreColour_injective _ (congrFun h j)
  let g (η : Fin A.privateVertices → Fin (q + q)) : F.K :=
    (∏ j, PrescribedDomains.indicator (R := F.K) (crossDomains q q (A.privateTag j)) (η j)) *
      ∏ i, NT (TwoTerminal.extend (shoreColour q s x) (shoreColour q t y) η (A.graph.src i))
        (TwoTerminal.extend (shoreColour q s x) (shoreColour q t y) η (A.graph.dst i))
  have outside (η : Fin A.privateVertices → Fin (q + q)) (h : η ∉ Finset.univ.image lift) : g η = 0 := by
    have : ∃ j, η j ∉ crossDomains q q (A.privateTag j) := by
      by_contra all
      push Not at all
      apply h
      refine Finset.mem_image.mpr ⟨fun j => foldColour (η j), Finset.mem_univ _, ?_⟩
      funext j
      exact shoreColour_foldColour (all j)
    obtain ⟨j, hj⟩ := this
    unfold g
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [PrescribedDomains.indicator, hj]), zero_mul]
  have extendRead (κ : Fin A.privateVertices → Fin q) (v : Bool ⊕ Fin A.privateVertices) :
      TwoTerminal.extend (shoreColour q s x) (shoreColour q t y) (lift κ) v =
        shoreColour q (TwoTerminal.extend s t A.privateTag v) (TwoTerminal.extend x y κ v) := by
    rcases v with b | v
    · cases b <;> rfl
    · rfl
  have term (κ : Fin A.privateVertices → Fin q) :
      g (lift κ) = (∏ _j : Fin A.privateVertices, (1 : F.K)) *
        ∏ i, Matrix.of B (TwoTerminal.extend x y κ (A.graph.src i))
          (TwoTerminal.extend x y κ (A.graph.dst i)) := by
    unfold g
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [PrescribedDomains.indicator, lift, shoreColour_mem]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [extendRead, extendRead]
      exact symmetricBlock_shoreColour symm (A.cross i) _ _
  unfold actualBinaryValue nativeBinaryValue PlanarHom.TypedGadgetAppend.coloredDomainInteraction
    coloredSignature
  calc _ = ∑ η, g η := Finset.sum_congr rfl fun η _ => rfl
    _ = ∑ κ : Fin A.privateVertices → Fin q, g (lift κ) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift))
        (fun η _ h => outside η h), Finset.sum_image (fun κ _ κ' _ h => liftInj h)]
    _ = _ := (Finset.sum_congr rfl fun κ _ => term κ).trans
      (Finset.sum_congr (Finset.ext fun κ => by simp) fun κ _ => rfl)

/-- **(Lemma 24.1)**: the mirrored gadget reads the original at interchanged
ordinary colours. -/
theorem actualBinaryValue_mirror
    (symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x)
    (A : ActualBipartiteBinary 0 1) (x y : Fin q) :
    D.actualBinaryValue (mirrorGadget A) (shoreColour q 0 x) (shoreColour q 1 y) =
      D.actualBinaryValue A (shoreColour q 0 y) (shoreColour q 1 x) := by
  rw [actualBinaryValue_shoreColour D symm, ← D.actualBinaryValue_transpose A]
  exact (actualBinaryValue_shoreColour D symm A.transpose x y).symm

local notation "Dom" => crossDomains q q

/-- The ordinary number of a left domain colour. -/
def leftNumber (x : Dom 0) : Fin q := (leftDomainEquiv q q).symm x

/-- The ordinary number of a right domain colour. -/
def rightNumber (y : Dom 1) : Fin q := (rightDomainEquiv q q).symm y

/-- The left shore colour of a left number is the left colour. -/
theorem shoreColour_leftNumber (x : Dom 0) : shoreColour q 0 (leftNumber x) = x.val := by
  rw [shoreColour_zero, ← leftDomainEquiv_val, leftNumber, Equiv.apply_symm_apply]

/-- The right shore colour of a right number is the right colour. -/
theorem shoreColour_rightNumber (y : Dom 1) : shoreColour q 1 (rightNumber y) = y.val := by
  rw [shoreColour_one, ← rightDomainEquiv_val, rightNumber, Equiv.apply_symm_apply]

/-- Interchange of the ordinary numbers of a left and a right colour. -/
def crossSwap : Dom 0 × Dom 1 ≃ Dom 0 × Dom 1 where
  toFun p := (leftDomainEquiv q q (rightNumber p.2), rightDomainEquiv q q (leftNumber p.1))
  invFun p := (leftDomainEquiv q q (rightNumber p.2), rightDomainEquiv q q (leftNumber p.1))
  left_inv p := by
    simp only [leftNumber, rightNumber, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  right_inv p := by
    simp only [leftNumber, rightNumber, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The transposed cross table in ordinary mode. -/
def transposeCross {G : Type*} (C : Dom 0 × Dom 1 → G) : Dom 0 × Dom 1 → G := C ∘ crossSwap

/-- The transposed cross table exchanges the two colours. -/
theorem transposeCross_apply {G : Type*} (C : Dom 0 × Dom 1 → G) (x y : Fin q) :
    transposeCross C (leftDomainEquiv q q x, rightDomainEquiv q q y) =
      C (leftDomainEquiv q q y, rightDomainEquiv q q x) := by
  simp [transposeCross, crossSwap, leftNumber, rightNumber]

/-- The mirrored gadget reads the swapped actual binary value. -/
theorem actualCrossUnitTable_mirror
    (symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x)
    (A : ActualBipartiteBinary 0 1) (p : Dom 0 × Dom 1) :
    D.actualBinaryValue (mirrorGadget A) p.1.val p.2.val =
      D.actualBinaryValue A (crossSwap p).1.val (crossSwap p).2.val := by
  rw [← shoreColour_leftNumber p.1, ← shoreColour_rightNumber p.2, actualBinaryValue_mirror D symm]
  rfl

/-- Reindexing a torus character along a bijection. -/
theorem torusCharacter_equiv {I J G : Type*} [Fintype I] [Fintype J] [CommGroup G] (σ : I ≃ J)
    (e : I → ℤ) (A : J → G) :
    torusCharacter e (A ∘ σ) = torusCharacter (e ∘ σ.symm) A := by
  change (∏ i, A (σ i) ^ e i) = ∏ i, A i ^ e (σ.symm i)
  exact Fintype.prod_equiv σ _ _ fun i => by simp

/-- **(Lemma 24.1)**: in ordinary mode the saturated cross relations are
invariant under transposition. -/
theorem RespectsActualCrossRelations.transposeCross
    (symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x)
    {C : Dom 0 × Dom 1 → Qbarˣ} (hC : D.RespectsActualCrossRelations C) :
    D.RespectsActualCrossRelations (transposeCross C) := by
  intro e torsion
  unfold TwinData.transposeCross
  rw [torusCharacter_equiv]
  apply hC
  intro A
  have live : ∀ (x : Dom 0) (y : Dom 1), D.actualBinaryValue (mirrorGadget A.val) x.val y.val ≠ 0 := by
    intro x y
    rw [show D.actualBinaryValue (mirrorGadget A.val) x.val y.val =
      D.actualBinaryValue A.val (crossSwap (x, y)).1.val (crossSwap (x, y)).2.val from
      actualCrossUnitTable_mirror D symm A.val (x, y)]
    exact A.property _ _
  have mirrored := torsion ⟨(mirrorGadget A.val), live⟩
  have table : D.actualCrossUnitTable ⟨(mirrorGadget A.val), live⟩ = D.actualCrossUnitTable A ∘ crossSwap := by
    funext p
    apply Units.ext
    exact congrArg F.intoQbar (actualCrossUnitTable_mirror D symm A.val p)
  rw [table, torusCharacter_equiv] at mirrored
  have inv : (crossSwap : Dom 0 × Dom 1 ≃ Dom 0 × Dom 1).symm = crossSwap := rfl
  simpa [inv] using mirrored

end TwinData

end SymPlGH.Structure.Cross
