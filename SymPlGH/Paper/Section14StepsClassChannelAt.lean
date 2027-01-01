module

public import SymPlGH.Paper.Section14StepsClassChannel
public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsChannelLeft
public import SymPlGH.Paper.Section14StepsChannelConj
public import SymPlGH.Paper.Section14StepsChannelWire
public import SymPlGH.Paper.Section14StepsFiveWirePassages
public import SymPlGH.Paper.Section14StepsDisplacementTranspose
public import SymPlGH.Paper.Section14StepsFiveWireCrossing
public import SymPlGH.Paper.Section14StepsSquareClassPassages

@[expose] public section

attribute [local simp] Function.swap

/-!
# The induced passage of the square classes carries a displacement wire into itself (Lemma 14.24 (C))

Let `c` be a realisable passage of a self-dual wire `𝔻` through a self-dual colour wire `V`, whose entries
`c_{J'J}` are orthogonal projections with sum `1` in every row and column and with `c_{J'J} 𝟙 = [J = J'] 𝟙`, and
let `ĉ_{J'J}(Z) = ∑_{J''} c_{J''J} Z c_{J''J'}` (`chat`).

* `chatFamily_conj_isChannel`: for a displacement wire `𝕄 = W 𝒜` read off a channel (the auxiliary wire on the
  right) whose map is that of `W E_g`, the family closed with `𝔻` and formed with the conjugate entries
  `conj c_{J'J}` is a channel: its Stinespring isometry passes `𝔻` back through `V` by the mate of `c`, applies
  the channel of `𝕄` and passes `𝔻` through by the mate.
* `chat_conj_mem`: then `ĉ` formed with the conjugate entries carries `𝕄` into itself; equivalently
  (`chat_mem_conjWire`) `ĉ` carries the complex conjugate `conj 𝕄` into itself.
* `chat_mem_of_conjChannel`, `chat_mem_of_left`: given a channel for `conj 𝕄` (or a channel of `𝕄` with the
  auxiliary wire on the left), `ĉ` carries `𝕄` into itself.
* `dispCompress`, `realisablePassage_compress`, `compress_induced_blocks`: the compression of `ĉ` (the induced
  passage through the matrices) to `𝕄` is realisable, and its entries form an array of orthogonal projections.
* `passage_through_displacementWire` (**Step C (i)**): for a displacement wire read off a channel, the conjugate
  channel (Lemma 6.6) gives all of this.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsClassChannelAt

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsOtherPassageChannel SymPlGH.Paper.StepsOtherPassageRealisable SymPlGH.Paper.StepsSquareRange
  SymPlGH.Paper.StepsClassChannel SymPlGH.Paper.StepsChannelWire
open scoped Kronecker ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-! ### The conjugate array -/

/-- The array of the complex conjugate entries. -/
def conjArr (c : Λ → Λ → Matrix ι ι ℂ) : Λ → Λ → Matrix ι ι ℂ := fun a b => (c a b).map star

theorem map_star_mul (X Y : Matrix ι ι ℂ) : (X * Y).map star = X.map star * Y.map star := by
  ext i j
  simp [Matrix.mul_apply, star_sum]

theorem conjTranspose_mapStar (X : Matrix ι ι ℂ) : (X.map star)ᴴ = Xᴴ.map star := by
  ext i j; simp [conjTranspose_apply]

theorem map_star_sum {κ : Type} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    (∑ k ∈ s, f k).map star = ∑ k ∈ s, (f k).map star := by
  ext i j; simp [Matrix.sum_apply, star_sum]

theorem map_star_star (X : Matrix ι ι ℂ) : (X.map star).map star = X := by
  ext i j; simp

theorem passageArray_conjArr {c : Λ → Λ → Matrix ι ι ℂ} (hc : PassageArray c) : PassageArray (conjArr c) where
  herm i j := by rw [StepsClassChannelAt.conjArr, conjTranspose_mapStar, hc.herm]
  row i j j' := by
    simp only [StepsClassChannelAt.conjArr]
    rw [← map_star_mul, hc.row]
    split_ifs <;> ext <;> simp
  col i i' j := by
    simp only [StepsClassChannelAt.conjArr]
    rw [← map_star_mul, hc.col]
    split_ifs <;> ext <;> simp
  rowSum i := by
    simp only [StepsClassChannelAt.conjArr]
    rw [← map_star_sum, hc.rowSum]
    ext a b; simp [Matrix.one_apply, apply_ite star]
  colSum j := by
    simp only [StepsClassChannelAt.conjArr]
    rw [← map_star_sum, hc.colSum]
    ext a b; simp [Matrix.one_apply, apply_ite star]

theorem conjArr_ones {c : Λ → Λ → Matrix ι ι ℂ}
    (hones : ∀ J' J, c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (J' J : Λ) :
    conjArr c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ) := by
  funext a
  have h := congrArg star (congrFun (hones J' J) a)
  simp only [mulVec, dotProduct, star_sum, star_mul', star_one, mul_one] at h
  simp only [conjArr, mulVec, dotProduct, Matrix.map_apply, mul_one]
  rw [h]
  split_ifs <;> simp

/-- Conjugating `ĉ` formed with the conjugate entries. -/
theorem chat_conjArr (c : Λ → Λ → Matrix ι ι ℂ) (J' J : Λ) (Z : Matrix ι ι ℂ) :
    (chat (conjArr c) J' J Z).map star = chat c J' J (Z.map star) := by
  simp only [chat, conjArr, map_star_sum, map_star_mul, map_star_star]

/-! ### The mate on self-dual wires -/

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}

/-- **The mate of a passage between self-dual wires** is a passage between the same wires. -/
theorem realisablePassage_mate_self {V : FramedWire D Λ} {W : FramedWire D ι}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfW : W.dualWord = W.word)
    (selfWc : W.dualChart = W.chart) {f : Matrix (ι × Λ) (Λ × ι) ℂ} (h : RealisablePassage V W f) :
    RealisablePassage V W (mateMat f) := by
  have g := realisablePassage_mate h
  unfold RealisablePassage at g ⊢
  change mateMat f ∈ D.neutralCodeMapBank (Fin.append V.dualWord W.dualWord) (Fin.append W.dualWord V.dualWord)
    (orderedProductChart V.dualChart W.dualChart) (orderedProductChart W.dualChart V.dualChart) at g
  rw [selfV, selfVc, selfW, selfWc] at g
  exact g

theorem passageBlock_mateMat_herm {f : Matrix (ι × Λ) (Λ × ι) ℂ} (hb : CheckerboardBlockProjections f)
    (z x : Λ) : passageBlock (mateMat f) z x = conjArr (passageBlock f) x z := by
  rw [passageBlock_mateMat]
  have h := (hb.hermitian x z).eq
  ext a b
  have := congrFun (congrFun h b) a
  simp only [conjTranspose_apply] at this
  simp only [transpose_apply, conjArr, Matrix.map_apply, ← this, star_star]

/-! ### The channel closed with `𝔻` -/

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

include positive periodic in
/-- **The map closed with `𝔻`, formed with the conjugate entries, is a channel.** -/
theorem chatFamily_conj_isChannel [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfR : Vr.dualWord = Vr.word)
    (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hc : RealisablePassage Vr V c)
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    IsChannel D V (chatFamilyW (conjArr (passageBlock c)) M) := by
  have hA : PassageArray (passageBlock c) :=
    ⟨fun a x => (hb.hermitian a x).eq, hb.rowProduct, fun i i' j => hb.columnProduct j i i', hb.rowSum,
      hb.columnSum⟩
  have hcc := passageArray_conjArr hA
  have honc := conjArr_ones hones
  obtain ⟨Mk, _, _, H, K, hS, hkH⟩ := hG.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have m2 := realisablePassage_mate_self selfR selfRc selfV selfVc hc
  have m1 := D.neutralCodeMapBank_adjoint mirror edges left right m2
  have T := stinespring_passage_bank V Vr m1 m2 K hS
  set s : ℂ := (sqd (Fintype.card Λ))⁻¹
  have hs : s ≠ 0 := inv_ne_zero (sqd_ne_zero' Fintype.card_ne_zero)
  have T' := D.neutralCodeMapBank_smul T s hs
  refine ⟨⟨_, inferInstance, inferInstance, fun p => s • ∑ y', passageBlock (mateMat c) p.1 y' *
    H p.2.1 * (passageBlock (mateMat c) p.2.2 y')ᴴ, Vr.prodWire (K.prodWire Vr.dual), ?_, ?_⟩,
    chatFamilyW_unital hcc M, chatFamilyW_tp hcc M, chatFamilyW_ones honc M⟩
  · unfold Realisable at T' ⊢
    convert T' using 1
    ext p x
    simp [stinespring]
  · intro X
    let e : (Λ × Λ) × Mk ≃ Λ × (Mk × Λ) :=
      ⟨fun p => (p.1.2, (p.2, p.1.1)), fun p => ((p.2.2, p.1), p.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← kraus_comp_equiv e]
    have h1 : (fun p : Λ × (Mk × Λ) => s • ∑ y', passageBlock (mateMat c) p.1 y' *
        H p.2.1 * (passageBlock (mateMat c) p.2.2 y')ᴴ) ∘ e =
        fun p => ∑ m, (s • conjArr (passageBlock c) m p.1.2) * H p.2 * conjArr (passageBlock c) m p.1.1 := by
      funext p
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, passageBlock_mateMat_herm hb, hcc.herm, Finset.smul_sum,
        Matrix.smul_mul]
    rw [h1]
    have hFG : ∀ Y, kraus H Y = kraus (fun g => M.W * A.E g) Y := fun Y => (hkH Y).trans (hk Y)
    rw [kraus_sandwich (J := Λ × Λ) (Q := Λ) (fun j m => s • conjArr (passageBlock c) m j.2)
      (fun j m => conjArr (passageBlock c) m j.1) hFG X]
    let e2 : (Λ × Λ) × Fin r ≃ Λ × Λ × Fin r :=
      ⟨fun p => (p.1.1, (p.1.2, p.2)), fun p => ((p.1, p.2.1), p.2.2), fun _ => rfl, fun _ => rfl⟩
    rw [← kraus_comp_equiv e2]
    congr 1
    funext p
    simp only [Function.comp_apply, e2, Equiv.coe_fn_mk, chatFamilyW, chat, Finset.smul_sum, Matrix.smul_mul]
    rfl

include positive periodic in
/-- **`ĉ` formed with the conjugate entries carries `𝕄` into itself** (Lemma 14.24 (C), the argument of
Lemma 14.17 (f) with `c` in place of the passage of the other colour). -/
theorem chat_conj_mem [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfR : Vr.dualWord = Vr.word)
    (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hc : RealisablePassage Vr V c)
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) (J' J : Λ) (g : Fin r) :
    chat (conjArr (passageBlock c)) J' J (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  have hPA : PassageArray (passageBlock c) :=
    ⟨fun a x => (hb.hermitian a x).eq, hb.rowProduct, fun i i' j => hb.columnProduct j i i', hb.rowSum,
      hb.columnSum⟩
  have hK := chatFamily_conj_isChannel entryPeriod positive periodic selfV selfVc selfR selfRc hc hb hones M hG hk
  exact chat_mem_of_normal (passageArray_conjArr hPA) (conjArr_ones hones) M
    (hK.finitePowerRays_psi entryPeriod positive periodic finite) (hA.1 _ _ hK) J' J g

/-! ### The complex conjugate of a displacement wire -/

section Conj

variable [Nonempty ι] (hcA : ∀ g, ∃ h, (A.E g).map star = A.E h)

theorem E_map_star (g : Fin r) : (A.E g).map star = A.E (StepsBaseVectorMap.conjPerm hcA g) :=
  (hcA g).choose_spec

/-- **The complex conjugate `conj 𝕄 = conj(W) 𝒜`** of a displacement wire `𝕄 = W 𝒜`, when `conj 𝒜 = 𝒜`
(Lemma 14.17 (c)). -/
def conjWire (M : DisplacementWire A) : DisplacementWire A where
  W := M.W.map star
  unitary := by
    rw [conjTranspose_mapStar, ← map_star_mul, M.unitary]
    ext a b; simp [Matrix.one_apply]
  fixOne := by
    funext a
    have h := congrArg star (congrFun M.fixOne a)
    simp only [mulVec, dotProduct, star_sum, star_mul', star_one, mul_one] at h
    simpa [mulVec, dotProduct] using h
  τ := M.τ
  parts := fun x a h => by simp [M.parts x a h]
  π := (StepsBaseVectorMap.conjPerm hcA).trans (M.π.trans (StepsBaseVectorMap.conjPerm hcA))
  conjE := fun g => by
    have h := congrArg (fun X : Matrix ι ι ℂ => X.map star) (M.conjE (StepsBaseVectorMap.conjPerm hcA g))
    simp only [map_star_mul, conjTranspose_mapStar] at h
    rw [← E_map_star hcA, map_star_star, E_map_star hcA] at h
    rw [conjTranspose_mapStar]
    exact h

theorem conjWire_W (M : DisplacementWire A) : (conjWire hcA M).W = M.W.map star := rfl

/-- The conjugate basis is the basis of the conjugate wire: `conj X_g = X'_{σ(g)}`. -/
theorem basis_map_star (M : DisplacementWire A) (g : Fin r) :
    (basis M g).map star = basis (conjWire hcA M) (StepsBaseVectorMap.conjPerm hcA g) := by
  unfold basis
  ext a b
  have e := congrFun (congrFun (E_map_star hcA g) b) a
  have e' : ∀ x, star (A.E g x b) = A.E (StepsBaseVectorMap.conjPerm hcA g) x b := fun x => by
    have := congrFun (congrFun (E_map_star hcA g) x) b
    simpa using this
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, star_mul', star_sum,
    star_inv₀, conjWire_W, e']
  rw [show star (sqd d) = sqd d from conj_sqd]

theorem basis_conjWire_map_star (M : DisplacementWire A) (g : Fin r) :
    (basis (conjWire hcA M) g).map star = basis M (StepsBaseVectorMap.conjPerm hcA g) := by
  unfold basis
  ext a b
  have e' : ∀ x, star (A.E g x b) = A.E (StepsBaseVectorMap.conjPerm hcA g) x b := fun x => by
    have := congrFun (congrFun (E_map_star hcA g) x) b
    simpa using this
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, star_mul', star_sum,
    star_inv₀, conjWire_W, e', star_star]
  rw [show star (sqd d) = sqd d from conj_sqd]

/-- Conjugating a combination of a family. -/
theorem map_star_mem_span {κ : Type} [Fintype κ] {v : κ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ}
    (h : X ∈ Submodule.span ℂ (Set.range v)) :
    X.map star ∈ Submodule.span ℂ (Set.range fun k => (v k).map star) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  rw [map_star_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  have : (a k • v k).map star = star (a k) • (v k).map star := by ext; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem map_star_mem_conjWire (M : DisplacementWire A) {X : Matrix ι ι ℂ}
    (h : X ∈ Submodule.span ℂ (Set.range (basis M))) :
    X.map star ∈ Submodule.span ℂ (Set.range (basis (conjWire hcA M))) := by
  have h' := map_star_mem_span h
  refine Submodule.span_le.mpr ?_ h'
  rintro _ ⟨g, rfl⟩
  show (basis M g).map star ∈ _
  rw [basis_map_star hcA]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem map_star_mem_of_conjWire (M : DisplacementWire A) {X : Matrix ι ι ℂ}
    (h : X ∈ Submodule.span ℂ (Set.range (basis (conjWire hcA M)))) :
    X.map star ∈ Submodule.span ℂ (Set.range (basis M)) := by
  have h' := map_star_mem_span h
  refine Submodule.span_le.mpr ?_ h'
  rintro _ ⟨g, rfl⟩
  show (basis (conjWire hcA M) g).map star ∈ _
  rw [basis_conjWire_map_star hcA]
  exact Submodule.subset_span ⟨_, rfl⟩

end Conj

include positive periodic in
/-- **`ĉ` carries the complex conjugate of a displacement wire into itself** (Lemma 14.24 (C)): for a
displacement wire `𝕄` read off a channel with the auxiliary wire on the right, `ĉ_{J'J}` maps `conj 𝕄` into
itself. -/
theorem chat_mem_conjWire [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfR : Vr.dualWord = Vr.word)
    (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hc : RealisablePassage Vr V c)
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) (J' J : Λ) (g : Fin r) :
    chat (passageBlock c) J' J (basis (conjWire hA.2 M) g) ∈
      Submodule.span ℂ (Set.range (basis (conjWire hA.2 M))) := by
  set σ := StepsBaseVectorMap.conjPerm hA.2
  have h := chat_conj_mem entryPeriod positive periodic selfV selfVc selfR selfRc hc hb hones finite hA M hG hk J' J
    (σ.symm g)
  have h2 := map_star_mem_conjWire hA.2 M h
  rw [chat_conjArr, basis_map_star hA.2, Equiv.apply_symm_apply] at h2
  exact h2

include positive periodic in
/-- **`ĉ` carries `𝕄` into itself** (Lemma 14.24 (C), Step C (i)), given a channel with the auxiliary
wire on the right whose map is that of the conjugate family `conj(W E_g)`: its displacement wire is `conj 𝕄`. -/
theorem chat_mem_of_conjChannel [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfR : Vr.dualWord = Vr.word)
    (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hc : RealisablePassage Vr V c)
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => (M.W * A.E g).map star) X) (J' J : Λ)
    (g : Fin r) :
    chat (passageBlock c) J' J (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  set σ := StepsBaseVectorMap.conjPerm hA.2
  have hk' : ∀ X, kraus G X = kraus (fun g => (conjWire hA.2 M).W * A.E g) X := by
    intro X
    rw [hk]
    have e : (fun g => (M.W * A.E g).map star) = (fun h => (conjWire hA.2 M).W * A.E h) ∘ σ := by
      funext g
      simp only [Function.comp_apply, map_star_mul, conjWire_W, E_map_star hA.2]
      rfl
    rw [e, kraus_comp_equiv]
  have h := chat_conj_mem entryPeriod positive periodic selfV selfVc selfR selfRc hc hb hones finite hA
    (conjWire hA.2 M) hG hk' J' J (σ g)
  have h2 := map_star_mem_of_conjWire hA.2 M h
  rw [chat_conjArr, ← basis_map_star hA.2, map_star_star] at h2
  exact h2

include positive periodic in
/-- **`ĉ` carries a displacement wire read off a channel with the auxiliary wire on the left into itself**
(Lemma 14.24 (C), Step C (i)): the conjugate channel has the auxiliary wire on the right. -/
theorem chat_mem_of_left [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (selfR : Vr.dualWord = Vr.word)
    (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ} (hc : RealisablePassage Vr V c)
    (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannelL D V G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) (J' J : Λ) (g : Fin r) :
    chat (passageBlock c) J' J (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) :=
  chat_mem_of_conjChannel entryPeriod positive periodic selfV selfVc selfR selfRc hc hb hones finite hA M
    (IsChannelL.conj entryPeriod positive periodic selfV selfVc hG)
    (fun X => by rw [kraus_map_star, hk, ← kraus_map_star]) J' J g

/-- **Recharting a realisable map** through isometries of the charts. -/
theorem bank_rechart' {a b : ℕ} {I J I' J' : Type} [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    {u : Fin a → Bool} {v : Fin b → Bool} {A₀ : Matrix (Fin a → Fin l ⊕ Fin r₀) I ℂ}
    {B₀ : Matrix (Fin b → Fin l ⊕ Fin r₀) J ℂ} {T : Matrix J I ℂ} (h : T ∈ D.neutralCodeMapBank u v A₀ B₀)
    (E : Matrix I I' ℂ) (F : Matrix J J' ℂ) {M : Matrix J' I' ℂ} (eq : F * M * Eᴴ = T) :
    M ∈ D.neutralCodeMapBank u v (A₀ * E) (B₀ * F) := by
  obtain ⟨G, s, hs, tab⟩ := h
  refine ⟨G, s, hs, ?_⟩
  rw [tab, ← eq, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-! ### The compression of `ĉ` to a displacement wire: the passage of `𝔻_c` through `𝕄` -/

section Compress

variable {Y K : Type} [Fintype Y] [DecidableEq Y] [Fintype K] [DecidableEq K]

/-- **The compression of a passage** of a wire `Λ` through `Y` to the range of an isometry `B : K → Y`. -/
def dispCompress (T : Matrix (Y × Λ) (Λ × Y) ℂ) (B : Matrix Y K ℂ) : Matrix (K × Λ) (Λ × K) ℂ :=
  (Bᴴ ⊗ₖ (1 : Matrix Λ Λ ℂ)) * T * ((1 : Matrix Λ Λ ℂ) ⊗ₖ B)

theorem passageBlock_dispCompress (T : Matrix (Y × Λ) (Λ × Y) ℂ) (B : Matrix Y K ℂ) (z x : Λ) :
    passageBlock (dispCompress T B) z x = Bᴴ * passageBlock T z x * B := by
  ext g g'
  simp only [passageBlock, dispCompress, Matrix.mul_apply, kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type,
    conjTranspose_apply, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- An entry of a passage whose blocks are hermitian and carry the range of `B` into itself commutes with the
projection onto the range. -/
theorem proj_comm_of_preserves {B : Matrix Y K ℂ} {X : Matrix Y Y ℂ} (herm : Xᴴ = X)
    (pres : B * Bᴴ * X * B = X * B) : B * Bᴴ * X = X * (B * Bᴴ) := by
  have h1 : X * (B * Bᴴ) = B * Bᴴ * X * (B * Bᴴ) := by
    rw [← Matrix.mul_assoc, ← pres, Matrix.mul_assoc]
  have h2 : B * Bᴴ * X = B * Bᴴ * X * (B * Bᴴ) := by
    have := congrArg conjTranspose h1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, herm] at this
    simpa only [Matrix.mul_assoc] using this
  rw [h2, ← h1]

theorem compressPass_blocks {T : Matrix (Y × Λ) (Λ × Y) ℂ} (hb : CheckerboardBlockProjections T) {B : Matrix Y K ℂ}
    (iso : Bᴴ * B = 1) (pres : ∀ z x, B * Bᴴ * passageBlock T z x * B = passageBlock T z x * B) :
    CheckerboardBlockProjections (dispCompress T B) := by
  have hA : PassageArray (passageBlock T) :=
    ⟨fun a x => (hb.hermitian a x).eq, hb.rowProduct, fun i i' j => hb.columnProduct j i i', hb.rowSum,
      hb.columnSum⟩
  have hc := hA.compress B iso fun z x => proj_comm_of_preserves (hA.herm z x) (pres z x)
  exact SymPlGH.Paper.StepsSquareRange.blocksOfArray (fun z x => passageBlock_dispCompress T B z x) hc

end Compress

/-- A combination of the basis of `𝕄` is fixed by the projection onto `𝕄`. -/
theorem dispProj_mulVec_vec [Nonempty ι] (M : DisplacementWire A) {X : Matrix ι ι ℂ}
    (h : X ∈ Submodule.span ℂ (Set.range (basis M))) :
    StepsDisplacementFrame.dispProj M *ᵥ StepsFiveWire.vec X = StepsFiveWire.vec X := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  have e : StepsFiveWire.vec (∑ g, a g • basis M g) = StepsDisplacementFrame.dispBasis M *ᵥ a := by
    funext p
    simp [StepsFiveWire.vec, mulVec, dotProduct, StepsDisplacementFrame.dispBasis, mul_comm, Matrix.sum_apply]
  rw [e, StepsDisplacementFrame.dispProj, mulVec_mulVec, Matrix.mul_assoc, StepsDisplacementFrame.dispBasis_iso,
    Matrix.mul_one]

/-- **The induced passage carries `𝕄` into itself, as matrices**: if every `ĉ_{J'J}` maps the basis of `𝕄`
into `𝕄`, the entries of `inducedPass` carry the range of `dispBasis M` into itself. -/
theorem induced_preserves [Nonempty ι] (M : DisplacementWire A) {L : Λ → Λ → Matrix ι ι ℂ}
    (mem : ∀ z x g, chat L z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) (z x : Λ) :
    StepsDisplacementFrame.dispBasis M * (StepsDisplacementFrame.dispBasis M)ᴴ *
        passageBlock (inducedPass L) z x * StepsDisplacementFrame.dispBasis M =
      passageBlock (inducedPass L) z x * StepsDisplacementFrame.dispBasis M := by
  ext p g
  have col : (fun q => StepsDisplacementFrame.dispBasis M q g) = StepsFiveWire.vec (basis M g) := rfl
  have e1 : (passageBlock (inducedPass L) z x * StepsDisplacementFrame.dispBasis M) p g =
      (passageBlock (inducedPass L) z x *ᵥ StepsFiveWire.vec (basis M g)) p := by
    simp [Matrix.mul_apply, mulVec, dotProduct, ← col]
  have e2 : (StepsDisplacementFrame.dispBasis M * (StepsDisplacementFrame.dispBasis M)ᴴ *
      passageBlock (inducedPass L) z x * StepsDisplacementFrame.dispBasis M) p g =
      (StepsDisplacementFrame.dispProj M *ᵥ (passageBlock (inducedPass L) z x *ᵥ StepsFiveWire.vec (basis M g))) p := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [StepsDisplacementFrame.dispProj, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
  rw [e1, e2, passageBlock_inducedPass, induced_mulVec]
  exact congrFun (dispProj_mulVec_vec M (mem z x g)) p

/-- **The compression of `ĉ` to `𝕄` is a passage of `𝔻` through `𝕄`**: its entries are orthogonal projections
with sum `1` in every row and column. -/
theorem compress_induced_blocks [Nonempty ι] (M : DisplacementWire A) {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hb : CheckerboardBlockProjections c)
    (mem : ∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    CheckerboardBlockProjections (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) :=
  compressPass_blocks (induced_blocks hb) (StepsDisplacementFrame.dispBasis_iso M) (induced_preserves M mem)

/-- **The compression of a realisable passage through the matrices to a displacement wire is realisable.** -/
theorem realisablePassage_compress [Nonempty ι] {V : FramedWire D ι} {Vr : FramedWire D Λ} (M : DisplacementWire A)
    (proj : RealisableOnMatrices V (StepsDisplacementFrame.dispProj M))
    {T : Matrix ((ι × ι) × Λ) (Λ × (ι × ι)) ℂ} (hT : RealisablePassage Vr V.matrices T) :
    RealisablePassage Vr (StepsDisplacementFrame.dispFrame V M proj)
      (dispCompress T (StepsDisplacementFrame.dispBasis M)) := by
  set B := StepsDisplacementFrame.dispBasis M
  have p1 := D.neutralCodeMapBank_parallel Vr.unit proj
  have p2 := D.neutralCodeMapBank_parallel proj Vr.unit
  unfold RealisablePassage at hT ⊢
  change T ∈ D.neutralCodeMapBank (Fin.append Vr.word V.matricesWord) (Fin.append V.matricesWord Vr.word)
    (orderedProductChart Vr.chart V.matricesChart) (orderedProductChart V.matricesChart Vr.chart) at hT
  have s1 := D.neutralCodeMapBank_series (by convert orderedProductChart_isometry _ _ Vr.iso (matricesChart_iso V)) p1 hT
  have s2 := D.neutralCodeMapBank_series (by convert orderedProductChart_isometry _ _ (matricesChart_iso V) Vr.iso) s1 p2
  have r := bank_rechart' s2 ((1 : Matrix Λ Λ ℂ) ⊗ₖ B) (B ⊗ₖ (1 : Matrix Λ Λ ℂ)) (M := dispCompress T B) (by
    rw [dispCompress, conjTranspose_kronecker, conjTranspose_one]
    simp only [← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← mul_kronecker_mul, Matrix.mul_one]
    simp only [← Matrix.mul_assoc]
    rfl)
  rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker] at r
  simp only [Matrix.mul_one] at r
  exact r

/-- **The passage of `𝔻_c` through a displacement wire** (Lemma 14.24 (C), Step C (i)): when every
`ĉ_{J'J}` carries `𝕄` into itself, the compression of the induced passage `ĉ` to `𝕄` is a realisable passage of
`𝔻` through `𝕄` whose entries are orthogonal projections with sum `1` in every row and column. -/
theorem passage_through_displacement [Nonempty ι] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfR : Vr.dualWord = Vr.word) (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hc : RealisablePassage Vr V c) (hb : CheckerboardBlockProjections c) (M : DisplacementWire A)
    (proj : RealisableOnMatrices V (StepsDisplacementFrame.dispProj M))
    (mem : ∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) :
    RealisablePassage Vr (StepsDisplacementFrame.dispFrame V M proj)
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) ∧
      CheckerboardBlockProjections
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) :=
  ⟨realisablePassage_compress M proj (realisablePassage_induced selfR selfRc hc), compress_induced_blocks M hb mem⟩

include positive periodic in
/-- **Step C (i)** (Lemma 14.24 (C)) for a displacement wire `𝕄` given with a channel, with the auxiliary
wire on the right, whose map is that of `conj(W E_g)`: `ĉ` carries `𝕄` into itself, and its compression is a
realisable passage of `𝔻` through `𝕄`. -/
theorem passage_through_displacement_of_conjChannel [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι}
    {Vr : FramedWire D Λ} (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart)
    (selfR : Vr.dualWord = Vr.word) (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hc : RealisablePassage Vr V c) (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) (proj : RealisableOnMatrices V (StepsDisplacementFrame.dispProj M))
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => (M.W * A.E g).map star) X) :
    (∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) ∧
      RealisablePassage Vr (StepsDisplacementFrame.dispFrame V M proj)
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) ∧
      CheckerboardBlockProjections
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) := by
  have mem := chat_mem_of_conjChannel entryPeriod positive periodic selfV selfVc selfR selfRc hc hb hones finite hA
    M hG hk
  exact ⟨mem, passage_through_displacement selfR selfRc hc hb M proj mem⟩

include positive periodic in
/-- **Step C (i)** (Lemma 14.24 (C)): for a displacement wire `𝕄 = W 𝒜` read off a channel whose map is
that of `W E_g`, on a self-dual colour wire with a real chart, every `ĉ_{J'J}` carries `𝕄` into itself, and the
compression of `ĉ` to `𝕄` is a realisable passage of `𝔻_c` through `𝕄` whose entries are orthogonal projections
with sum `1` in every row and column. The channel of `conj 𝕄` is the conjugate channel (Lemma 6.6). -/
theorem passage_through_displacementWire [Nonempty ι] [Nonempty Λ] {V : FramedWire D ι} {Vr : FramedWire D Λ}
    (selfV : V.dualWord = V.word) (selfVc : V.dualChart = V.chart) (hV : V.chart.map star = V.chart)
    (selfR : Vr.dualWord = Vr.word) (selfRc : Vr.dualChart = Vr.chart) {c : Matrix (ι × Λ) (Λ × ι) ℂ}
    (hc : RealisablePassage Vr V c) (hb : CheckerboardBlockProjections c)
    (hones : ∀ J' J, passageBlock c J' J *ᵥ (fun _ => (1 : ℂ)) = if J' = J then (fun _ => (1 : ℂ)) else (0 : ι → ℂ))
    (finite : FiniteAt D V.matricesWord) (hA : IsSideAlgebra D V A)
    (M : DisplacementWire A) (proj : RealisableOnMatrices V (StepsDisplacementFrame.dispProj M))
    {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    (∀ z x g, chat (passageBlock c) z x (basis M g) ∈ Submodule.span ℂ (Set.range (basis M))) ∧
      RealisablePassage Vr (StepsDisplacementFrame.dispFrame V M proj)
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) ∧
      CheckerboardBlockProjections
        (dispCompress (inducedPass (passageBlock c)) (StepsDisplacementFrame.dispBasis M)) := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  exact passage_through_displacement_of_conjChannel entryPeriod positive periodic selfV selfVc selfR selfRc hc hb
    hones finite hA M proj (IsChannel.conjSame mirror edges left right hV hG)
    (fun X => by rw [kraus_map_star, hk, ← kraus_map_star])

end SymPlGH.Paper.StepsClassChannelAt
