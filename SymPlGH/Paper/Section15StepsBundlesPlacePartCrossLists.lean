module

public import SymPlGH.Paper.Section15StepsBundlesPlacePartCrossFree
public import SymPlGH.Paper.Section15StepsBundlesPlacePartRenum

/-!
# Section 15.11, Lemma 15.59: the entries of the list at a place, carried through the bundle and the string

At a place `c` of a list algebra `𝒩`, `γ_c : 𝒪 → 𝒩` puts a pair of coarse classes at the two numbers of `c` and the
unit at the others. For the proof of the passage of the lifts through one another (Lemma 15.59):

* `vecIns`, `vecInsR`, `adjLeft_mul_unitIns`, `listRight_unitInsR`, `adjRight_mul_unitIns`: the free generators
  `η ⊗ y` and `y ⊗ η`;
* `appendEmb`, `framePassage_appendEmb`, `longOut_mul_appendEmb`: `e ↦ e ⊗ 𝟙_ℛ` is carried through every wire, and
  through the passage of `ℛ`;
* `framePassage_embed`: `γ = β (· ⊗ 𝟙_ℛ)` is carried through every wire, for a renumbering `β`;
* `partAdj_right`: the adjoint of an isometry carrying the right actions carries them back;
* `partQ_tauCol`, `partQ_pointInsR`: the map `Q = W^* P^* (1 ⊗ γ)` on the columns of the passage of `𝒪` and on the
  points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Vec

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) (Y : Type) [Fintype Y] [DecidableEq Y]

theorem adjLeft_mul_unitIns (η : F.Tup sort → ℂ) :
    adjLeft (Y := Y) F sort η * unitIns (F := F) sort Y = (vecInsL η : Matrix (F.Tup sort × Y) Y ℂ) := by
  rw [(isLeftActionOf_adjLeft (F := F) (sort := sort) (Y := Y)).expand η, Matrix.sum_mul]
  simp only [Matrix.smul_mul, adjLeft_single_unitIns]
  ext ⟨z, y⟩ y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, pointIns, vecInsL, Matrix.of_apply, smul_eq_mul, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem listRight_unitInsR (η : F.Tup sort → ℂ) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ listRight F sort η) * unitInsR (F := F) sort Y =
      (vecInsR η : Matrix (Y × F.Tup sort) Y ℂ) := by
  have hR : ∀ z z', listRight F sort η z z' = ∑ a, F.frameMul sort z (z', a) * η a := by
    intro z z'; simp [listRight, rightMulM]
  ext ⟨y, z⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitInsR, vecInsR, Matrix.of_apply,
    Matrix.one_apply, hR, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases hy : y = y'
  · subst hy
    simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
    simp only [ite_true]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, F.frame_unit_mul sort z, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · simp [hy]

theorem adjRight_mul_unitIns (P : F.Carrier Y) (η : F.Tup sort → ℂ) :
    adjRight F sort P η * unitIns (F := F) sort Y =
      (F.framePassage P sort)ᴴ * (vecInsR η : Matrix (Y × F.Tup sort) Y ℂ) := by
  rw [adjRight_eq_conj, Matrix.mul_assoc, framePassage_unitIns, Matrix.mul_assoc, listRight_unitInsR]

variable {N' : ℕ} {sort' : Fin N' → Bool}

theorem kron_one_mul_pointIns (γ : Matrix (F.Tup sort') (F.Tup sort) ℂ) (a : F.Tup sort) :
    (γ ⊗ₖ (1 : Matrix Y Y ℂ)) * pointIns (F := F) sort Y a = (vecInsL (γ *ᵥ Pi.single a 1) : Matrix (F.Tup sort' × Y) Y ℂ) := by
  ext ⟨w, y⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, pointIns, vecInsL, Matrix.of_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.single_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, one_mul]
  by_cases hy : y = y' <;> simp [hy, eq_comm]

theorem one_kron_mul_pointInsR (γ : Matrix (F.Tup sort') (F.Tup sort) ℂ) (a : F.Tup sort) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ γ) * pointInsR (F := F) sort Y a = (vecInsR (γ *ᵥ Pi.single a 1) : Matrix (Y × F.Tup sort') Y ℂ) := by
  ext ⟨y, w⟩ y'
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, pointInsR, vecInsR, Matrix.of_apply,
    Matrix.one_apply, Matrix.mulVec, dotProduct, Pi.single_apply, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, zero_mul, one_mul]
  by_cases hy : y = y' <;> simp [hy]

end Vec

section Emb

variable (F : CodeFamily Bool) {N P : ℕ} (s : Fin N → Bool) (t : Fin P → Bool) {Y : Type} [Fintype Y]
  [DecidableEq Y]

/-- **`e ↦ e ⊗ 𝟙_ℛ`**, from `𝒩` to `𝒩 ⊗ ℛ`. -/
def appendEmb : Matrix (F.Tup (CodeFamily.appendSort t s)) (F.Tup s) ℂ :=
  Matrix.of fun w z => if (F.tupSplit t s w).1 = z then 1 else 0

theorem appendEmb_mulVec (v : F.Tup s → ℂ) : appendEmb F s t *ᵥ v = F.appendedConst t s v := by
  funext w
  simp [appendEmb, Matrix.mulVec, dotProduct, CodeFamily.appendedConst]

/-- **`e ↦ e ⊗ 𝟙_ℛ` is carried through every wire**: `(1 ⊗ ι) P_{𝒩} = P_{𝒩⊗ℛ} (ι ⊗ 1)`. -/
theorem framePassage_appendEmb (Pc : F.Carrier Y) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ appendEmb F s t) * F.framePassage Pc s =
      F.framePassage Pc (CodeFamily.appendSort t s) * (appendEmb F s t ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hU := framePassage_unitAcross F t Pc
  ext ⟨y, w'⟩ ⟨a, y'⟩
  rw [← F.tupJoin_tupSplit t s w']
  generalize (F.tupSplit t s w').1 = w
  generalize (F.tupSplit t s w').2 = wt
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [kroneckerMap_apply, Matrix.one_apply, appendEmb, Matrix.of_apply, F.tupSplit_tupJoin, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hL : ∀ (x₁ : F.Tup t), F.framePassage Pc (CodeFamily.appendSort t s) (y, F.tupJoin t s w wt)
      (F.tupJoin t s a x₁, y') =
        ∑ m, cableBlocks (fun i => Pc.pass (s i)) w a y m * cableBlocks (fun i => Pc.pass (t i)) wt x₁ m y' := by
    intro x₁
    change cableBlocks (fun i => Pc.pass (CodeFamily.appendSort t s i)) (F.tupJoin t s w wt)
      (F.tupJoin t s a x₁) y y' = _
    rw [F.cableBlocks_appendSort (fun r => Pc.pass r) t s, Matrix.mul_apply]
  have hu : ∀ m, ∑ x₁, cableBlocks (fun i => Pc.pass (t i)) wt x₁ m y' = if m = y' then 1 else 0 := by
    intro m; exact hU m wt y'
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun _ _ => if_neg hb) (by simp)]
  simp only [ite_true, hL]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- **`Γ` carries `(e ⊗ 𝟙_ℛ) ⊗ y` to `(e ⊗ y) ⊗ 𝟙_ℛ`.** -/
theorem longOut_mul_appendEmb (Pc : F.Carrier Y) :
    longOut F s t Pc * (appendEmb F s t ⊗ₖ (1 : Matrix Y Y ℂ)) =
      Matrix.of fun (p : (F.Tup s × Y) × F.Tup t) (q : F.Tup s × Y) => if p.1 = q then (1 : ℂ) else 0 := by
  ext ⟨⟨z, y⟩, r⟩ ⟨a, y'⟩
  have hU := framePassage_unitAcross F t Pc y r y'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, F.sum_tupJoin t s]
  simp only [longOut_apply', kroneckerMap_apply, appendEmb, Matrix.of_apply, F.tupSplit_tupJoin, Matrix.one_apply,
    Prod.mk.injEq, ite_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
  simp only [ite_true]
  by_cases hz : z = a
  · subst hz
    simp only [ite_true, true_and, Finset.sum_ite_eq', Finset.mem_univ]
    exact hU
  · simp [hz]

theorem longOut_adj_ones (Pc : F.Carrier Y) :
    (longOut F s t Pc)ᴴ *
        (Matrix.of fun (p : (F.Tup s × Y) × F.Tup t) (q : F.Tup s × Y) => if p.1 = q then (1 : ℂ) else 0) =
      appendEmb F s t ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [← longOut_mul_appendEmb, ← Matrix.mul_assoc, (longOut_unitary F s t Pc).2, Matrix.one_mul]

variable {sB : Fin (P + N) → Bool} {β : Matrix (F.Tup sB) (F.Tup (CodeFamily.appendSort t s)) ℂ}

/-- **`γ = β (· ⊗ 𝟙_ℛ)` is carried through every wire** that `β` passes naturally. -/
theorem framePassage_embed (Pc : F.Carrier Y) (hP : RenumPasses β Pc) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (β * appendEmb F s t)) * F.framePassage Pc s =
      F.framePassage Pc sB * ((β * appendEmb F s t) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [show ((1 : Matrix Y Y ℂ) ⊗ₖ (β * appendEmb F s t)) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ β) * ((1 : Matrix Y Y ℂ) ⊗ₖ appendEmb F s t) by
    rw [← mul_kronecker_mul, Matrix.one_mul], Matrix.mul_assoc, framePassage_appendEmb, ← Matrix.mul_assoc, hP,
    Matrix.mul_assoc, renumW, ← mul_kronecker_mul, Matrix.one_mul]

end Emb

section Equiv

variable {F : CodeFamily Bool} {N : ℕ} (sort : Fin N → Bool) {U X : Type} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X]

/-- **The adjoint of an isometry carrying the right actions carries them back**, when the left multiplications are
closed under adjoints. -/
theorem partAdj_right (Pc : F.Carrier X) {rU : (F.Tup sort → ℂ) → Matrix U U ℂ}
    (hstar : ∀ η : F.Tup sort → ℂ, ∃ η', (listLeft F sort η)ᴴ = listLeft F sort η')
    (W : Matrix (F.Tup sort × X) U ℂ) (hW : Wᴴ * W = 1) (hWr : ∀ η, W * rU η = adjRight F sort Pc η * W)
    (η : F.Tup sort → ℂ) : Wᴴ * adjRight F sort Pc η = rU η * Wᴴ := by
  obtain ⟨η', h'⟩ := hstar η
  have hR := listRight_adj_of_listLeft_adj F sort η η' h'
  have hA : (adjRight F sort Pc η')ᴴ = adjRight F sort Pc η := by
    rw [adjRight_eq_conj, adjRight_eq_conj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, ← hR, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hc : rU η' = Wᴴ * adjRight F sort Pc η' * W := by
    rw [Matrix.mul_assoc, ← hWr, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hc' : (rU η')ᴴ = rU η := by
    rw [hc, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ W, ← hWr, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have e := congrArg conjTranspose (hWr η')
  rw [conjTranspose_mul, conjTranspose_mul, hc', hA] at e
  exact e.symm

variable {M₀ : ℕ} {s₀ : Fin M₀ → Bool} {lU rU : (F.Tup sort → ℂ) → Matrix U U ℂ}
  (Pc : F.Carrier X) (W : Matrix (F.Tup sort × X) U ℂ)
  (hDl : ∀ η, Wᴴ * adjLeft (Y := X) F sort η = lU η * Wᴴ)
  (hDr : ∀ η, Wᴴ * adjRight F sort Pc η = rU η * Wᴴ)
  (γ : Matrix (F.Tup sort) (F.Tup s₀) ℂ) (τ : Matrix (X × F.Tup s₀) (F.Tup s₀ × X) ℂ)
  (hγ : ((1 : Matrix X X ℂ) ⊗ₖ γ) * τ = F.framePassage Pc sort * (γ ⊗ₖ (1 : Matrix X X ℂ)))

/-- **`Q = W^* P^* (1 ⊗ γ)`**, from `X̲ ⊗ 𝒪` to the lift. -/
abbrev partQ : Matrix U (X × F.Tup s₀) ℂ := Wᴴ * (F.framePassage Pc sort)ᴴ * ((1 : Matrix X X ℂ) ⊗ₖ γ)

include hDl hγ in
/-- **`Q` on the columns of the passage of `𝒪`**: `Q τ(e_a ⊗ ·) = l(γ e_a) i_X`. -/
theorem partQ_tauCol (a : F.Tup s₀) :
    partQ sort Pc W γ * tauCol s₀ τ a = lU (γ *ᵥ Pi.single a 1) * partIns sort W := by
  have e : tauCol s₀ τ a = τ * pointIns (F := F) s₀ X a := by
    ext p y
    simp [tauCol, Matrix.mul_apply, pointIns, Fintype.sum_prod_type, ite_and]
  rw [e, partQ, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix X X ℂ) ⊗ₖ γ), hγ,
    Matrix.mul_assoc, kron_one_mul_pointIns, ← Matrix.mul_assoc (F.framePassage Pc sort)ᴴ,
    framePassage_adj_mul' Pc sort, Matrix.one_mul, ← adjLeft_mul_unitIns, ← Matrix.mul_assoc, hDl,
    Matrix.mul_assoc]

include hDr in
/-- **`Q` on the points**: `Q (· ⊗ e_a) = r(γ e_a) i_X`. -/
theorem partQ_pointInsR (a : F.Tup s₀) :
    partQ sort Pc W γ * pointInsR (F := F) s₀ X a = rU (γ *ᵥ Pi.single a 1) * partIns sort W := by
  rw [partQ, Matrix.mul_assoc, one_kron_mul_pointInsR, Matrix.mul_assoc, ← adjRight_mul_unitIns,
    ← Matrix.mul_assoc, hDr, Matrix.mul_assoc]

end Equiv

end SymPlGH.Paper.Section15Steps
