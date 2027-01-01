module

public import SymPlGH.Evaluation.Odd.Codes.FrobOldWordOrder
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameWord
public import SymPlGH.Evaluation.Odd.Fine.FrameSlotConj

/-!
# The slot twists of the chain of the old reference into the regular frame (Theorem 13.16 and
Lemmas 13.19, 13.27 and 15.16)Theorem

Lemma 13.27 (the slot permutations act on the frame by unitary algebra automorphisms `α_g`, `α_g` moving factor
`i` to `g_s(i)`), Lemma 13.19 (the regular part of the frame), Lemma 15.16 (the old reference inside the regular frame
of the extended family, the old slots at the places of the opening).

A permutation of the places of `b ++ a` keeping the two parts, by `ν` on `b` and by `ψ` on `a`, carries the regular
unit of `b` beside the identity of `a` to itself after the permutation `ψ` of `a`
(`FrobCodeFamily.regUnit_tensor_permDiag`): the regular points of `b` are permuted among themselves.

For the chain of the old reference into the regular frame (`FrameChain.frameChainOf`, the new points first and the
old points at the slots of the opening), a slot permutation `g'` of the extended family moves the places of the frame
word keeping the new and the old parts (`FrameChain.placesMove`); on the old part it is the permutation of the slots of
the opening carrying the slot of a point to the slot of its image (`FrameChain.oldSlotMove`). Hence the head diagram
followed by the slot exchange of `g'` is the permutation diagram of the old word followed by the head diagram
(`FrameChain.head_slotExch`), which reads on the tuples as the slot exchange of the opening
(`CopyFrame.tmat_oldPermDiag`): `S'_g' H = H S_g` (`FrameChain.exchMat_headMat`) and `α'_g' K = K α_g` for the column
map `K` of the chain (`FrameChain.slotAct_frameChainOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily Equiv
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Matrix Kronecker

section Entries

variable {ρ : Type} (X : ρ → Type)

/-- The entries of the first part of a point of an appended word. -/
theorem entry_wordAppend_fst (u w : List ρ) (z : wordOf X (u ++ w)) (i : ℕ) (hi : i < u.length) :
    entry X u (wordAppend X u w z).1 ⟨i, hi⟩ =
      entry X (u ++ w) z ⟨i, by simp only [List.length_append]; omega⟩ := by
  have h := entry_wordAppend_symm_left X u w (wordAppend X u w z).1 (wordAppend X u w z).2 i hi
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h.symm

/-- The entries of the second part of a point of an appended word. -/
theorem entry_wordAppend_snd (u w : List ρ) (z : wordOf X (u ++ w)) (i : ℕ) (hi : i < w.length) :
    entry X w (wordAppend X u w z).2 ⟨i, hi⟩ =
      entry X (u ++ w) z ⟨i + u.length, by simp only [List.length_append]; omega⟩ := by
  have h := entry_wordAppend_symm_right X u w (wordAppend X u w z).1 (wordAppend X u w z).2 i hi
  rw [Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h.symm

end Entries

namespace FrobCodeFamily

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ)

/-- **The regular unit of `b` beside the identity of `a`, followed by a permutation of the places keeping the two
parts**, is the permutation of `a` followed by the regular unit beside the identity. -/
theorem regUnit_tensor_permDiag (b a : List ρ) (κ : Fin (b ++ a).length ≃ Fin (b ++ a).length)
    (hκ : ∀ i, (b ++ a).get (κ i) = (b ++ a).get i) (ν : Fin b.length ≃ Fin b.length)
    (hν : ∀ i, b.get (ν i) = b.get i) (ψ : Fin a.length ≃ Fin a.length) (hψ : ∀ i, a.get (ψ i) = a.get i)
    (hκb : ∀ (i : ℕ) (hi : i < b.length), (κ ⟨i, by simp only [List.length_append]; omega⟩ : ℕ) = ν ⟨i, hi⟩)
    (hκa : ∀ (j : ℕ) (hj : j < a.length),
      (κ ⟨j + b.length, by simp only [List.length_append]; omega⟩ : ℕ) = ψ ⟨j, hj⟩ + b.length) :
    ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) ≫ Φ.permDiag (b ++ a) (b ++ a) κ hκ =
      Φ.permDiag a a ψ hψ ≫ ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) := by
  obtain ⟨C⟩ := Φ.nonempty_coords
  apply C.read_injective
  have hU : ∀ (z : wordOf C.X b) (u : wordOf C.X []),
      C.read [] b (Φ.wordUnit b ≫ Φ.injProj b) z u = if Regular C.X b z then 1 else 0 := by
    intro z u
    cases u
    rw [Coords.read_regUnit, dInd, Matrix.diagonal_mul]
    simp [unitColumn]
  have hR : ∀ (z : wordOf C.X (b ++ a)) (x : wordOf C.X a),
      C.read a (b ++ a) ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) z x =
        if Regular C.X b (wordAppend C.X b a z).1 ∧ (wordAppend C.X b a z).2 = x then 1 else 0 := by
    intro z x
    change C.read ([] ++ a) (b ++ a) ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) z x = _
    rw [C.read_kron, C.read_id, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hU]
    change (if Regular C.X b (wordAppend C.X b a z).1 then (1 : ℂ) else 0) *
      (if (wordAppend C.X b a z).2 = x then 1 else 0) = _
    by_cases h1 : Regular C.X b (wordAppend C.X b a z).1 <;>
      by_cases h2 : (wordAppend C.X b a z).2 = x <;> simp [h1, h2]
  rw [C.read_comp, C.read_comp]
  change C.read (b ++ a) (b ++ a) (Φ.permDiag (b ++ a) (b ++ a) κ hκ) *
      C.read a (b ++ a) ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) =
    C.read a (b ++ a) ((Φ.wordUnit b ≫ Φ.injProj b) ⊗ₘ 𝟙 (⟨a⟩ : Φ.Diag)) *
      C.read a a (Φ.permDiag a a ψ hψ)
  rw [Coords.read_permDiag, Coords.read_permDiag,
    SymPlGH.OrderedCoordinateMatrix.ofEquiv_mul, SymPlGH.OrderedCoordinateMatrix.mul_ofEquiv]
  ext z x
  obtain ⟨z₀, rfl⟩ := (permEquiv C.X (b ++ a) (b ++ a) κ hκ).surjective z
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hR, hR]
  have h1 : (wordAppend C.X b a (permEquiv C.X (b ++ a) (b ++ a) κ hκ z₀)).1 =
      permEquiv C.X b b ν hν (wordAppend C.X b a z₀).1 := by
    refine entry_injective C.X b (funext fun ⟨i, hi⟩ => ?_)
    rw [entry_wordAppend_fst, entry_permEquiv, entry_permEquiv]
    have e : κ ⟨i, by simp only [List.length_append]; omega⟩ =
        ⟨(ν ⟨i, hi⟩ : ℕ), by simp only [List.length_append]; omega⟩ := Fin.ext (hκb i hi)
    rw [e, ← entry_wordAppend_fst]
  have hA : ∀ j : Fin a.length, entry C.X a (wordAppend C.X b a (permEquiv C.X (b ++ a) (b ++ a) κ hκ z₀)).2 j =
      entry C.X a (wordAppend C.X b a z₀).2 (ψ j) := by
    rintro ⟨j, hj'⟩
    rw [entry_wordAppend_snd, entry_permEquiv]
    have e : κ ⟨j + b.length, by simp only [List.length_append]; omega⟩ =
        ⟨(ψ ⟨j, hj'⟩ : ℕ) + b.length, by simp only [List.length_append]; omega⟩ := Fin.ext (hκa j hj')
    rw [e, ← entry_wordAppend_snd]
  have h2 : ∀ x : wordOf C.X a, (wordAppend C.X b a (permEquiv C.X (b ++ a) (b ++ a) κ hκ z₀)).2 =
      permEquiv C.X a a ψ hψ x ↔ (wordAppend C.X b a z₀).2 = x := by
    intro x
    constructor
    · intro h
      refine entry_injective C.X a (funext fun j => ?_)
      obtain ⟨j₀, rfl⟩ := ψ.surjective j
      have hj := congrArg (fun p => entry C.X a p j₀) h
      simp only [entry_permEquiv, hA] at hj
      exact hj
    · intro h
      subst h
      exact entry_injective C.X a (funext fun j => by rw [hA, entry_permEquiv])
  simp only [id, h1, regular_permEquiv, h2]

end FrobCodeFamily

namespace FrameChain

open CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  (O : OuterOpening F)

/-- **The old slot move of a slot permutation of the extended family**: the slot of the opening of a point of an
old code goes to the slot of its image. -/
def oldSlotMove (g : C.SlotPerm) : Perm (Fin (O.n + 2)) :=
  (finCongr (sortWord_length _).symm).trans ((oldPos F G M C O).symm.trans
    ((Equiv.sigmaCongrRight fun s => g (Sum.inl s)).trans ((oldPos F G M C O).trans (finCongr (sortWord_length _)))))

/-- The position of an old slot in the old word is the index of its point among the positions of its sort. -/
theorem oldPos_val (a : Σ s, C.X (Sum.inl s)) :
    ((oldPos F G M C O a : Fin (oldWord τ O.sort).length) : ℕ) =
      ((Fintype.equivOfCardEq (card_old F G M C O a.1) a.2 : {j // O.sort j = a.1}) : Fin (O.n + 2)) := rfl

/-- The position of an old slot carries the sort of the slot. -/
theorem sort_oldPos (a : Σ s, C.X (Sum.inl s)) :
    O.sort (Fin.cast (sortWord_length _) (oldPos F G M C O a)) = a.1 :=
  (Fintype.equivOfCardEq (card_old F G M C O a.1) a.2).2

/-- The old slot at a position of the old word has the sort of that position. -/
theorem oldPos_symm_fst (j : Fin (O.n + 2)) :
    ((oldPos F G M C O).symm (Fin.cast (sortWord_length _).symm j)).1 = O.sort j := by
  have h := sort_oldPos F G M C O ((oldPos F G M C O).symm (Fin.cast (sortWord_length _).symm j))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The old slot move keeps the sorts. -/
theorem sort_oldSlotMove (g : C.SlotPerm) (j : Fin (O.n + 2)) : O.sort (oldSlotMove F G M C O g j) = O.sort j := by
  unfold oldSlotMove
  simp only [Equiv.trans_apply, finCongr_apply]
  rw [sort_oldPos]
  exact oldPos_symm_fst F G M C O j

/-- The inverse move of the old slots preserves the sorts of the positions. -/
theorem sort_oldSlotMove_inv (g : C.SlotPerm) (j : Fin (O.n + 2)) :
    O.sort j = O.sort ((oldSlotMove F G M C O g)⁻¹ j) := by
  have h := sort_oldSlotMove F G M C O g ((oldSlotMove F G M C O g)⁻¹ j)
  rwa [show oldSlotMove F G M C O g ((oldSlotMove F G M C O g)⁻¹ j) = j from Equiv.apply_symm_apply _ _] at h

/-- The old slot move at the slot of a point of an old code. -/
theorem oldSlotMove_oldPos (g : C.SlotPerm) (a : Σ s, C.X (Sum.inl s)) :
    oldSlotMove F G M C O g (Fin.cast (sortWord_length _) (oldPos F G M C O a)) =
      Fin.cast (sortWord_length _) (oldPos F G M C O ⟨a.1, g (Sum.inl a.1) a.2⟩) := by
  unfold oldSlotMove
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply,
    Equiv.sigmaCongrRight_apply]

/-- **The permutation of the old places by the old slot move**: the place of a point goes to the place of its
preimage. -/
theorem oldPerm_oldSlotMove (g : C.SlotPerm) (a : Σ s, C.X (Sum.inl s)) :
    oldPerm O.sort O.sort (oldSlotMove F G M C O g) (oldPos F G M C O a) =
      oldPos F G M C O ⟨a.1, (g (Sum.inl a.1)).symm a.2⟩ := by
  have h := oldSlotMove_oldPos F G M C O g ⟨a.1, (g (Sum.inl a.1)).symm a.2⟩
  simp only [Equiv.apply_symm_apply] at h
  apply Fin.ext
  rw [oldPerm_val, ← h, Equiv.symm_apply_apply]
  rfl

/-- **The places of the frame word moved by a slot permutation**, read on the new and the old parts. -/
def placesMove (g : C.SlotPerm) :
    Fin (newWord F G M C ++ oldWord τ O.sort).length ≃ Fin (newWord F G M C ++ oldWord τ O.sort).length :=
  (places F G M C O).symm.trans ((C.slotPlaces g).symm.trans (places F G M C O))

/-- Moving the places by a slot permutation sends the place of a slot to the place of the moved slot. -/
theorem placesMove_places (g : C.SlotPerm) (a : Σ c, C.X c) :
    placesMove F G M C O g (places F G M C O (C.framePos a)) =
      places F G M C O (C.framePos ⟨a.1, (g a.1).symm a.2⟩) := by
  simp [placesMove, Coords.slotPlaces]

/-- The places followed by their move are the inverse slot places followed by the places. -/
theorem places_trans_placesMove (g : C.SlotPerm) :
    (places F G M C O).trans (placesMove F G M C O g) = (C.slotPlaces g).symm.trans (places F G M C O) := by
  ext i
  simp [placesMove]

/-- Moving the places keeps the letters of the joined word. -/
theorem get_placesMove (g : C.SlotPerm) (i : Fin (newWord F G M C ++ oldWord τ O.sort).length) :
    (newWord F G M C ++ oldWord τ O.sort).get (placesMove F G M C O g i) =
      (newWord F G M C ++ oldWord τ O.sort).get i := by
  obtain ⟨j, rfl⟩ := (places F G M C O).surjective i
  rw [show placesMove F G M C O g (places F G M C O j) = places F G M C O ((C.slotPlaces g).symm j) by
    simp [placesMove], places_get, places_get, Coords.frameWord_get_slotPlaces_symm]

/-- The place of a new slot is its position in the new word. -/
theorem places_new_val (a : Σ t, C.X (Sum.inr t)) :
    ((places F G M C O (C.framePos ⟨Sum.inr a.1, a.2⟩) : Fin _) : ℕ) = newPos F G M C a := by
  simp [places]

/-- The place of an old slot is its position in the old word after the new word. -/
theorem places_old_val (a : Σ s, C.X (Sum.inl s)) :
    ((places F G M C O (C.framePos ⟨Sum.inl a.1, a.2⟩) : Fin _) : ℕ) =
      oldPos F G M C O a + (newWord F G M C).length := by
  simp [places]
  omega

/-- **The new places moved by a slot permutation**: the place of a point of a new code goes to the place of its
preimage. -/
def newMove (g : C.SlotPerm) : Fin (newWord F G M C).length ≃ Fin (newWord F G M C).length :=
  (newPos F G M C).symm.trans ((Equiv.sigmaCongrRight fun t => (g (Sum.inr t)).symm).trans (newPos F G M C))

/-- Moving the new positions keeps the letters of the new word. -/
theorem get_newMove (g : C.SlotPerm) (i : Fin (newWord F G M C).length) :
    (newWord F G M C).get (newMove F G M C g i) = (newWord F G M C).get i := by
  obtain ⟨a, rfl⟩ := (newPos F G M C).surjective i
  simp only [newMove, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply, newWord_get]

/-- On the new word, the move of the places is the move of the new positions. -/
theorem placesMove_new (g : C.SlotPerm) (i : ℕ) (hi : i < (newWord F G M C).length) :
    (placesMove F G M C O g ⟨i, by simp only [List.length_append]; omega⟩ : ℕ) = newMove F G M C g ⟨i, hi⟩ := by
  set a := (newPos F G M C).symm ⟨i, hi⟩ with ha
  have hp : places F G M C O (C.framePos ⟨Sum.inr a.1, a.2⟩) = ⟨i, by simp only [List.length_append]; omega⟩ :=
    Fin.ext (by rw [places_new_val, ha, Equiv.apply_symm_apply])
  rw [← hp, placesMove_places]
  exact places_new_val F G M C O ⟨a.1, (g (Sum.inr a.1)).symm a.2⟩

/-- On the old word, the move of the places is the permutation of the old positions, after the new word. -/
theorem placesMove_old (g : C.SlotPerm) (j : ℕ) (hj : j < (oldWord τ O.sort).length) :
    (placesMove F G M C O g ⟨j + (newWord F G M C).length, by simp only [List.length_append]; omega⟩ : ℕ) =
      oldPerm O.sort O.sort (oldSlotMove F G M C O g) ⟨j, hj⟩ + (newWord F G M C).length := by
  set a := (oldPos F G M C O).symm ⟨j, hj⟩ with ha
  have hp : places F G M C O (C.framePos ⟨Sum.inl a.1, a.2⟩) =
      ⟨j + (newWord F G M C).length, by simp only [List.length_append]; omega⟩ :=
    Fin.ext (by rw [places_old_val, ha, Equiv.apply_symm_apply])
  have hq : (⟨j, hj⟩ : Fin (oldWord τ O.sort).length) = oldPos F G M C O a := by
    rw [ha, Equiv.apply_symm_apply]
  rw [← hp, placesMove_places, hq, oldPerm_oldSlotMove]
  exact places_old_val F G M C O ⟨a.1, (g (Sum.inl a.1)).symm a.2⟩

/-- **The head diagram followed by the slot exchange** of a slot permutation of the extended family is the
permutation diagram of the old word by the old slot move followed by the head diagram. -/
theorem head_slotExch (g : C.SlotPerm) :
    head F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) ≫ Coords.slotExch C g =
      oldPermDiag F G M O.sort O.sort (oldSlotMove F G M C O g) (sort_oldSlotMove_inv F G M C O g) ≫
        head F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) := by
  have e1 : head F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) =
      (((F.toFrob.sum G M).wordUnit (newWord F G M C) ≫ (F.toFrob.sum G M).injProj (newWord F G M C)) ⊗ₘ
        𝟙 (⟨oldWord τ O.sort⟩ : (F.toFrob.sum G M).Diag)) ≫
        (F.toFrob.sum G M).permDiag C.frameWord (newWord F G M C ++ oldWord τ O.sort) (places F G M C O)
          (places_get F G M C O) := rfl
  have e2 := regUnit_tensor_permDiag (F.toFrob.sum G M) (newWord F G M C) (oldWord τ O.sort)
    (placesMove F G M C O g) (get_placesMove F G M C O g) (newMove F G M C g) (get_newMove F G M C g)
    (oldPerm O.sort O.sort (oldSlotMove F G M C O g)) (oldPerm_get (sort_oldSlotMove_inv F G M C O g))
    (placesMove_new F G M C O g) (placesMove_old F G M C O g)
  rw [e1, Category.assoc]
  unfold oldPermDiag
  conv_rhs => rw [← Category.assoc]
  rw [← e2, Category.assoc]
  congr 1
  unfold Coords.slotExch
  rw [permDiag_comp, permDiag_comp]
  exact permDiag_congr _ (places_trans_placesMove F G M C O g).symm _ _

/-- **The slot exchange of the extended family after the head matrix** is the head matrix after the coherent
exchange of the old slot move: `S'_g' H = H S`. -/
theorem exchMat_headMat (g : C.SlotPerm) :
    mat (Coords.slotExch C g) * headMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) =
      headMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) *
        F.orderMat O.sort O.sort (oldSlotMove F G M C O g) := by
  have e := congrArg mat (head_slotExch F G M C O g)
  rw [mat_comp, mat_comp] at e
  rw [← tmat_oldPermDiag F G M (oldSlotMove F G M C O g) O.sort O.sort (sort_oldSlotMove_inv F G M C O g)]
  ext y x
  simp only [headMat, tmat, Matrix.mul_apply, Matrix.submatrix_apply, id]
  have h := congrFun (congrFun e y) ((tupWord F G M O.sort).symm x)
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  refine h.trans ?_
  exact ((tupWord F G M O.sort).symm.sum_comp (fun p =>
    mat (head F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O)) y p *
      mat (oldPermDiag F G M O.sort O.sort (oldSlotMove F G M C O g) (sort_oldSlotMove_inv F G M C O g)) p
        ((tupWord F G M O.sort).symm x))).symm

variable {k' : ℕ} (R'' : C.FrameResolution k')

/-- The slot action of a frame resolution followed by the adjoint inclusion is the adjoint inclusion followed by the
exchange matrix of the slot permutation. -/
theorem α_mul_conjTranspose_ι (g : C.SlotPerm) : R''.α g * R''.ιᴴ = R''.ιᴴ * C.exchMat g := by
  have h := congrArg conjTranspose (R''.ι_mul_α g⁻¹)
  rwa [conjTranspose_mul, conjTranspose_mul, R''.conjTranspose_α, inv_inv, Coords.conjTranspose_exchMat, inv_inv]
    at h

/-- **The slot actions are intertwined by the chain of the old reference into the regular frame**:
`α'_g' K = K α_g` for every slot permutation `g'` of the extended family and the slot permutation `g` of the
opening acting on the slots as the old slot move of `g'`. -/
theorem slotAct_frameChainOf (g : C.SlotPerm) (g₀ : SlotPerm (F.slotCount O.sort))
    (hg : slotPerm O.sort g₀ = oldSlotMove F G M C O g) :
    R''.α g * (frameChainOf F G M C O R'').K = (frameChainOf F G M C O R'').K * O.res.α g₀ := by
  set H := headMat F G M C O (newWord F G M C) (places F G M C O) (places_get F G M C O) with hH
  have h2 : mat (Coords.slotExch C g) * H = H * F.slotExchange O.sort g₀ := by
    rw [hH, exchMat_headMat, ← hg]
    rfl
  have h3 : F.slotExchange O.sort g₀ * O.res.ι = O.res.ι * O.res.α g₀ := by
    rw [O.res.α_def]
    calc F.slotExchange O.sort g₀ * O.res.ι = F.slotExchange O.sort g₀ * (O.res.ι * O.res.ιᴴ) * O.res.ι := by
          rw [Matrix.mul_assoc (F.slotExchange O.sort g₀) (O.res.ι * O.res.ιᴴ), Matrix.mul_assoc O.res.ι,
            O.res.iso, Matrix.mul_one]
      _ = O.res.ι * (O.res.ιᴴ * F.slotExchange O.sort g₀ * O.res.ι) := by
          rw [Fine.slotExchange_range O.res g₀]; simp only [Matrix.mul_assoc]
  have h1 : R''.α g * (Jw F G M C R'')ᴴ = (Jw F G M C R'')ᴴ * mat (Coords.slotExch C g) :=
    α_mul_conjTranspose_ι F G M C R'' g
  show R''.α g * ((Jw F G M C R'')ᴴ * H * O.res.ι) = ((Jw F G M C R'')ᴴ * H * O.res.ι) * O.res.α g₀
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.mul_assoc ((Jw F G M C R'')ᴴ), h2,
    Matrix.mul_assoc, Matrix.mul_assoc, h3]
  simp only [Matrix.mul_assoc]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
