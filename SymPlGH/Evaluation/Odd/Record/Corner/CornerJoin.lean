module

public import SymPlGH.Evaluation.Odd.Record.BlockPerm
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTensor
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle
public import SymPlGH.Evaluation.Odd.Record.BlockDiagram
public import SymPlGH.Evaluation.Odd.Record.DensityKron
public import SymPlGH.Evaluation.Odd.Record.PhysicalTensor

/-!
# The corner of a concatenation absorbs the corners of its halves

Lemma 15.24 (for consecutive intervals I, J,
D_(I J) <= D_I (x) D_J as operators on the physical word too; the desired orthogonal
projection $P$ satisfies $P\le P_V$, which for physical and spin spaces is subgroup inclusion).

For a word of pieces `A ++ B` with a class map `cls` refining the letters, the class maps of the halves are
the restrictions `clsL`, `clsR`. A pair of permutations, one class-even on each half, acts on `A ++ B` by a
class-even permutation (`blockPerm_mem_classPerms`: the sign on each class is the product of the signs on
its two parts). The tensor product of the two averages is the average over this subgroup
(`kron_classAverageOp`), so the average of `A ++ B` absorbs it (`classAverageOp_mul_kron`), and for corner
states `D` of `A ++ B` and `D₁`, `D₂` of the halves, `D (D₁ ⊗ D₂) = D` and `(D₁ ⊗ D₂) D = D`
(`wordProd_corner_tensor`, `wordProd_tensor_corner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron wordParity sgn)
open RecordDatum
open scoped BigOperators

namespace CornerJoin

/-- **The sign on a class of a permutation acting separately on two parts** is the product of the signs on
the two parts. -/
theorem sign_subtypePerm_permCongr_sumCongr {α β γ C : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] [DecidableEq C] (e : α ⊕ β ≃ γ) (cl : γ → C)
    (σ₁ : Perm α) (σ₂ : Perm β) (h₁ : ∀ a, cl (e (Sum.inl (σ₁ a))) = cl (e (Sum.inl a)))
    (h₂ : ∀ b, cl (e (Sum.inr (σ₂ b))) = cl (e (Sum.inr b))) (c : C)
    (h : ∀ x, cl (e.permCongr (σ₁.sumCongr σ₂) x) = c ↔ cl x = c) :
    Perm.sign ((e.permCongr (σ₁.sumCongr σ₂)).subtypePerm (p := fun x => cl x = c) h) =
      Perm.sign (σ₁.subtypePerm (p := fun a => cl (e (Sum.inl a)) = c) fun a => by rw [h₁]) *
      Perm.sign (σ₂.subtypePerm (p := fun b => cl (e (Sum.inr b)) = c) fun b => by rw [h₂]) := by
  classical
  let G : {x // cl x = c} ≃ {a // cl (e (Sum.inl a)) = c} ⊕ {b // cl (e (Sum.inr b)) = c} :=
    (Equiv.subtypeEquiv (p := fun x => cl x = c) (q := fun s => cl (e s) = c) e.symm fun x => by
      rw [Equiv.apply_symm_apply]).trans (Equiv.subtypeSum (p := fun s => cl (e s) = c))
  have key : (e.permCongr (σ₁.sumCongr σ₂)).subtypePerm (p := fun x => cl x = c) h =
      G.symm.permCongr ((σ₁.subtypePerm (p := fun a => cl (e (Sum.inl a)) = c) fun a => by rw [h₁]).sumCongr
        (σ₂.subtypePerm (p := fun b => cl (e (Sum.inr b)) = c) fun b => by rw [h₂])) := by
    ext ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := e.surjective x
    rcases s with a | b
    · simp [G, Equiv.permCongr_apply, Equiv.subtypeSum]
    · simp [G, Equiv.permCongr_apply, Equiv.subtypeSum]
  rw [key, Perm.sign_permCongr, Perm.sign_sumCongr]

end CornerJoin

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The positions of `A ++ B` as the positions of `A` followed by those of `B`. -/
def blockEquiv (A B : List (Fin V.pieces)) : Fin A.length ⊕ Fin B.length ≃ Fin (A ++ B).length :=
  finSumFinEquiv.trans (finCongr (show A.length + B.length = (A ++ B).length by simp))

/-- The block permutation is the sum of `σ₁` and `σ₂` conjugated by the block identification. -/
theorem blockPerm_eq (A B : List (Fin V.pieces)) (σ₁ : Perm (Fin A.length)) (σ₂ : Perm (Fin B.length)) :
    blockPerm A B σ₁ σ₂ = (blockEquiv A B).permCongr (σ₁.sumCongr σ₂) := rfl

/-- The letter of `A ++ B` at a position of the first part is the letter of `A` there. -/
theorem get_blockEquiv_inl (A B : List (Fin V.pieces)) (a : Fin A.length) :
    (A ++ B).get (blockEquiv A B (Sum.inl a)) = A.get a := by
  simp [blockEquiv, List.getElem_append_left]

/-- The letter of `A ++ B` at a position of the second part is the letter of `B` there. -/
theorem get_blockEquiv_inr (A B : List (Fin V.pieces)) (b : Fin B.length) :
    (A ++ B).get (blockEquiv A B (Sum.inr b)) = B.get b := by
  simp [blockEquiv, List.getElem_append_right]

/-- The class map of the first half. -/
def clsL (A B : List (Fin V.pieces)) {C : Type} (cls : Fin (A ++ B).length → C) : Fin A.length → C :=
  fun a => cls (blockEquiv A B (Sum.inl a))

/-- The class map of the second half. -/
def clsR (A B : List (Fin V.pieces)) {C : Type} (cls : Fin (A ++ B).length → C) : Fin B.length → C :=
  fun b => cls (blockEquiv A B (Sum.inr b))

/-- If the classes of `A ++ B` determine the letters, so do the left classes on `A`. -/
theorem clsL_refines (A B : List (Fin V.pieces)) {C : Type} (cls : Fin (A ++ B).length → C)
    (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j) :
    ∀ i j, clsL A B cls i = clsL A B cls j → A.get i = A.get j := fun i j h => by
  rw [← get_blockEquiv_inl A B i, ← get_blockEquiv_inl A B j]
  exact hcls _ _ h

/-- If the classes of `A ++ B` determine the letters, so do the right classes on `B`. -/
theorem clsR_refines (A B : List (Fin V.pieces)) {C : Type} (cls : Fin (A ++ B).length → C)
    (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j) :
    ∀ i j, clsR A B cls i = clsR A B cls j → B.get i = B.get j := fun i j h => by
  rw [← get_blockEquiv_inr A B i, ← get_blockEquiv_inr A B j]
  exact hcls _ _ h

/-- **A pair of class-even permutations of the halves is class-even on `A ++ B`.** -/
theorem blockPerm_mem_classPerms (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) {σ₁ : Perm (Fin A.length)} {σ₂ : Perm (Fin B.length)}
    (h₁ : σ₁ ∈ V.classPerms A (clsL A B cls)) (h₂ : σ₂ ∈ V.classPerms B (clsR A B cls)) :
    blockPerm A B σ₁ σ₂ ∈ V.classPerms (A ++ B) cls := by
  rw [mem_classPerms] at h₁ h₂ ⊢
  obtain ⟨p₁, s₁⟩ := h₁
  obtain ⟨p₂, s₂⟩ := h₂
  have hp : ∀ i, cls (blockPerm A B σ₁ σ₂ i) = cls i := by
    intro i
    obtain ⟨s, rfl⟩ := (blockEquiv A B).surjective i
    rw [blockPerm_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases s with a | b
    · exact p₁ a
    · exact p₂ b
  refine ⟨hp, fun c => ?_⟩
  have := CornerJoin.sign_subtypePerm_permCongr_sumCongr (blockEquiv A B) cls σ₁ σ₂ p₁ p₂ c
    (fun i => by rw [← blockPerm_eq, hp i])
  refine this.trans ?_
  have e₁ := s₁ c
  have e₂ := s₂ c
  unfold clsL at e₁
  unfold clsR at e₂
  rw [e₁, e₂, mul_one]

/-- The block permutation is injective. -/
theorem blockPerm_injective (A B : List (Fin V.pieces)) :
    Function.Injective fun σ : Perm (Fin A.length) × Perm (Fin B.length) => blockPerm A B σ.1 σ.2 := by
  intro ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩ h
  simp only [blockPerm_eq] at h
  have h'' : σ₁.sumCongr σ₂ = τ₁.sumCongr τ₂ := by
    have := congrArg (fun π => (blockEquiv A B).permCongr.symm π) h
    simpa using this
  refine Prod.ext ?_ ?_
  · ext a
    have := congrArg (fun π : Perm (Fin A.length ⊕ Fin B.length) => π (Sum.inl a)) h''
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at this
    rw [this]
  · ext b
    have := congrArg (fun π : Perm (Fin A.length ⊕ Fin B.length) => π (Sum.inr b)) h''
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at this
    rw [this]

/-- The pairs of class-even permutations of the two halves, acting on `A ++ B`. -/
def blockGroup (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C] (cls : Fin (A ++ B).length → C) :
    Finset (Perm (Fin (A ++ B).length)) :=
  (V.classPerms A (clsL A B cls) ×ˢ V.classPerms B (clsR A B cls)).image fun σ => blockPerm A B σ.1 σ.2

/-- The block group lies in the class permutations. -/
theorem blockGroup_subset (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) : blockGroup A B cls ⊆ V.classPerms (A ++ B) cls := by
  intro π hπ
  obtain ⟨⟨σ₁, σ₂⟩, hσ, rfl⟩ := Finset.mem_image.mp hπ
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hσ
  exact blockPerm_mem_classPerms A B cls h₁ h₂

/-- The block group is nonempty. -/
theorem blockGroup_nonempty (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) : (blockGroup A B cls).Nonempty :=
  ⟨_, Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨one_mem_classPerms A _, one_mem_classPerms B _⟩, rfl⟩⟩

/-- **The tensor product of the averages of the halves is the average over the block group.** -/
theorem kron_classAverageOp (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j) :
    (Matrix.kroneckerMap (· * ·) (V.classAverageOp A (clsL A B cls)) (V.classAverageOp B (clsR A B cls))).submatrix
        (appendEquiv V.spin A B) (appendEquiv V.spin A B) =
      ((blockGroup A B cls).card : ℂ)⁻¹ • ∑ h ∈ blockGroup A B cls, V.permOp (A ++ B) h := by
  classical
  set G₁ := V.classPerms A (clsL A B cls)
  set G₂ := V.classPerms B (clsR A B cls)
  have hcard : (blockGroup A B cls).card = G₁.card * G₂.card := by
    unfold blockGroup
    rw [Finset.card_image_of_injective _ (blockPerm_injective A B), Finset.card_product]
  have hsum : ∑ h ∈ blockGroup A B cls, V.permOp (A ++ B) h =
      ∑ σ ∈ G₁ ×ˢ G₂, (Matrix.kroneckerMap (· * ·) (V.permOp A σ.1) (V.permOp B σ.2)).submatrix
        (appendEquiv V.spin A B) (appendEquiv V.spin A B) := by
    unfold blockGroup
    rw [Finset.sum_image fun x _ y _ h => blockPerm_injective A B h]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hσ
    exact permOp_blockPerm A B σ.1 σ.2
      (letters_of_classEven A _ (clsL_refines A B cls hcls) ((mem_classPerms A _ _).mp h₁))
      (letters_of_classEven B _ (clsR_refines A B cls hcls) ((mem_classPerms B _ _).mp h₂))
  rw [hsum, hcard]
  ext i j
  simp only [classAverageOp, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  rw [Finset.sum_product, Nat.cast_mul, mul_inv, mul_mul_mul_comm, Finset.sum_mul_sum]

/-- Evenness of an operator from the evenness of its coordinates. -/
theorem heven_of_opCoords (U : List (Fin V.pieces)) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ)
    (hev : SiteEven (opCoords U X)) (r c : WordIdx V.spin U) (h : X r c ≠ 0) : idxParity r = idxParity c := by
  have hne : opCoords U X (siteOf r c) () ≠ 0 := by
    simp only [opCoords, Matrix.of_apply, rowOf_siteOf, colOf_siteOf]
    refine mul_ne_zero ?_ h
    unfold sgn; split_ifs <;> norm_num
  have := hev _ _ hne
  rw [wordParity_eq_idxParity, rowOf_siteOf, colOf_siteOf] at this
  have h0 : ∀ z : Overlap.WordSiteIdx (pieceSites V.spin V.parity) [], wordParity _ z = 0 := fun z => by
    cases z; rfl
  rw [h0] at this
  have : idxParity r = -idxParity c := eq_neg_of_add_eq_zero_left this
  rw [this, ZModModule.neg_eq_self]

end VerShared

namespace VerificationData
open VerShared (blockGroup blockGroup_nonempty blockGroup_subset classAverageOp classAverageOp_mul_average clsL clsR
  heven_of_opCoords kron_classAverageOp opCoords permOp siteKron_opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **The fibre image of the tensor product of the corners of the halves** is the average over the block
group. -/
theorem ω_tensor_corners (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D₁ : V.NMor [] A) (D₂ : V.NMor [] B)
    (hD₁ : D₁.ω = opCoords A (V.classAverageOp A (clsL A B cls)))
    (hD₂ : D₂.ω = opCoords B (V.classAverageOp B (clsR A B cls))) :
    (D₁.tensor D₂).ω = opCoords (A ++ B)
      (((blockGroup A B cls).card : ℂ)⁻¹ • ∑ h ∈ blockGroup A B cls, V.permOp (A ++ B) h) := by
  rw [NMor.ω_tensor, hD₁, hD₂, siteKron_opCoords A B _ _ (heven_of_opCoords B _ (hD₂ ▸ V.siteEven_nmorω D₂)),
    kron_classAverageOp A B cls hcls]

/-- **The corner of `A ++ B` absorbs the tensor product of the corners of the halves** (Section 15). -/
theorem wordProd_corner_tensor (A B : List (Fin V.pieces)) {C : Type} [DecidableEq C]
    (cls : Fin (A ++ B).length → C) (hcls : ∀ i j, cls i = cls j → (A ++ B).get i = (A ++ B).get j)
    (D : V.NMor [] (A ++ B)) (hD : D.ω = opCoords (A ++ B) (V.classAverageOp (A ++ B) cls))
    (D₁ : V.NMor [] A) (D₂ : V.NMor [] B)
    (hD₁ : D₁.ω = opCoords A (V.classAverageOp A (clsL A B cls)))
    (hD₂ : D₂.ω = opCoords B (V.classAverageOp B (clsR A B cls))) :
    V.wordProd D (D₁.tensor D₂) = D ∧ V.wordProd (D₁.tensor D₂) D = D := by
  have ht := ω_tensor_corners A B cls hcls D₁ D₂ hD₁ hD₂
  have hav := classAverageOp_mul_average (A ++ B) cls hcls (blockGroup A B cls) (blockGroup_subset A B cls)
    (blockGroup_nonempty A B cls)
  refine ⟨NMor.ω_injective ?_, NMor.ω_injective ?_⟩
  · rw [ω_wordProd hD ht, hav.1, hD]
  · rw [ω_wordProd ht hD, hav.2, hD]

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- The chain composite of right-linear maps of the two halves, read on the word of `A ++ B`. -/
abbrev chainOn (A B : List (Fin V.pieces))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (B.map V.base)) (R.Reg × Unit) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim ((A ++ B).map V.base)) (R.Reg × Unit) L.K :=
  (R.chainComp X₁ X₂).submatrix
    (Equiv.prodCongr (Equiv.refl _) (Equiv.cast (congrArg (WordIdx R.letterDim) (V.mapAppend A B)))) id

end VerShared

namespace VerificationData
open VerShared (chainOn classAverageOp clsL clsR opCoords)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
