module

public import SymPlGH.Algebra.SuperPoly.NeutralData
public import SymPlGH.Algebra.SuperPoly.TotalGrading

/-!
# The algebra of neutral states in the free graded-commutative algebra

Lemma 15.24: the subalgebra `B` of neutral states. For neutral data `D`
and signs `ε`, the embeddings of the isotypic neutral tensors on the monotone class sequences span a
subalgebra `D.algebra ε` of the free graded-commutative algebra: the product of two of them is, part by
part of fixed class parities, the embedding of the stable sort of their concatenation, again neutral
(`embed_mul_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2}

namespace NeutralData

variable (D : NeutralData cls p) (ε : C → ZMod 2)

/-- The isotypic neutral tensors on a class sequence. -/
def isoN {n : ℕ} (col : Fin n → C) : Submodule ℂ ((Fin n → W) → ℂ) :=
  IsoTensor cls p ε col ⊓ D.N col

/-- The embeddings of the isotypic neutral tensors on the monotone class sequences. -/
def gens : Set (FreeSuper (tupleVars cls p ε)) :=
  {a | ∃ (n : ℕ) (col : Fin n → C), Monotone col ∧ ∃ y ∈ D.isoN ε col, a = embed cls p ε n y}

variable {D ε}

/-- The parity projection of an isotypic tensor is isotypic. -/
theorem parProj_mem_iso {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : x ∈ IsoTensor cls p ε col) (π : C → ZMod 2) : parProj cls p π x ∈ IsoTensor cls p ε col := by
  refine ⟨fun v hv => (parProj_support π hx.1 v hv).1, ?_⟩
  have hcomm : ∀ σ ∈ classPerms col, permVec p σ (parProj cls p π x) =
      parProj cls p π (permVec p σ x) := by
    intro σ _
    funext w
    have hpz : (parZ cls p fun a => w (σ a)) = parZ cls p w := funext fun c => parZ_perm σ w c
    simp only [permVec, parProj, LinearMap.coe_mk, AddHom.coe_mk, hpz]
    split_ifs <;> simp
  rw [isoProj_apply]
  have : ∀ σ ∈ classPerms col, classSign ε col σ • permVec p σ (parProj cls p π x) =
      parProj cls p π (classSign ε col σ • permVec p σ x) := by
    intro σ hσ; rw [hcomm σ hσ, parProj_smul]
  rw [Finset.sum_congr rfl this]
  have hsum : ∀ (s : Finset (Perm (Fin n))) (f : Perm (Fin n) → (Fin n → W) → ℂ),
      ∑ σ ∈ s, parProj cls p π (f σ) = parProj cls p π (∑ σ ∈ s, f σ) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => funext v; simp [parProj]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ih, parProj_add]
  rw [hsum, ← parProj_smul, ← isoProj_apply, hx.2]

/-- The parity projection of a tensor in the neutral isotypic space stays in that space. -/
theorem parProj_mem_isoN {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : x ∈ D.isoN ε col) (π : C → ZMod 2) : parProj cls p π x ∈ D.isoN ε col :=
  ⟨parProj_mem_iso hx.1 π, D.N_parProj hx.2 π⟩

/-- The embedding of a neutral tensor of monotone colouring lies among the generators. -/
theorem embed_mem_gens {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {x : (Fin n → W) → ℂ}
    (hx : x ∈ D.N col) : embed cls p ε n x ∈ D.gens ε := by
  refine ⟨n, col, hmono, isoProj p ε col x, ⟨isoProj_mem (D.N_supported hx), D.N_isoProj hx⟩, ?_⟩
  rw [embed_isoProj hmono (D.N_supported hx)]

/-- **The product of two neutral embeddings is neutral**, part by part. -/
theorem embed_mul_mem {n m : ℕ} {col₁ : Fin n → C} {col₂ : Fin m → C} (h₁ : Monotone col₁)
    (h₂ : Monotone col₂) {x : (Fin n → W) → ℂ} {y : (Fin m → W) → ℂ} (hx : x ∈ D.N col₁)
    (hy : y ∈ D.N col₂) :
    embed cls p ε n x * embed cls p ε m y ∈ Submodule.span ℂ (D.gens ε) := by
  rw [← sum_parProj (cls := cls) (p := p) x, ← sum_parProj (cls := cls) (p := p) y, map_sum, map_sum,
    Finset.sum_mul_sum]
  refine Submodule.sum_mem _ fun π₁ _ => Submodule.sum_mem _ fun π₂ _ => ?_
  have hx' := D.N_parProj hx π₁
  have hy' := D.N_parProj hy π₂
  have hprod := embed_lexSort_tensor (ε := ε) col₁ col₂ h₁ h₂ _ (isLexSort_lexSort _)
    (parProj cls p π₁ x) (parProj cls p π₂ y) π₁ π₂ (parProj_support π₁ (D.N_supported hx))
    (parProj_support π₂ (D.N_supported hy))
  have hz := D.N_permVec (D.N_tensor hx' hy') (lexSort (Fin.append col₁ col₂))
  have hmem := embed_mem_gens (ε := ε) (monotone_sorted (Fin.append col₁ col₂)) hz
  have hb := bitSign_mul_self (crossExp ε (countZ col₁) π₁ (countZ col₂) π₂)
  have : embed cls p ε n (parProj cls p π₁ x) * embed cls p ε m (parProj cls p π₂ y) =
      bitSign (crossExp ε (countZ col₁) π₁ (countZ col₂) π₂) •
        embed cls p ε (n + m) (permVec p (lexSort (Fin.append col₁ col₂))
          (tensorVec (parProj cls p π₁ x) (parProj cls p π₂ y))) := by
    rw [hprod, smul_smul, hb, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- The unit lies in the span of the neutral generators. -/
theorem one_mem_span_gens : (1 : FreeSuper (tupleVars cls p ε)) ∈ Submodule.span ℂ (D.gens ε) := by
  have hmono : Monotone (Fin.elim0 : Fin 0 → C) := fun i => i.elim0
  have h := embed_mem_gens (ε := ε) hmono (D.mem_N_of_mem D.unit_mem)
  rw [embed_zero, one_smul] at h
  exact Submodule.subset_span h

variable (D ε)

/-- **The algebra of neutral states**, spanned by the embeddings of the isotypic neutral tensors on the
monotone class sequences. -/
def algebra : Subalgebra ℂ (FreeSuper (tupleVars cls p ε)) :=
  (Submodule.span ℂ (D.gens ε)).toSubalgebra one_mem_span_gens fun a b ha hb => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨n, col₁, h₁, y₁, hy₁, rfl⟩ := ha
        obtain ⟨m, col₂, h₂, y₂, hy₂, rfl⟩ := hb
        exact embed_mul_mem h₁ h₂ hy₁.2 hy₂.2
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add b b' _ _ hb hb' => rw [mul_add]; exact Submodule.add_mem _ hb hb'
      | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a a' _ _ ha ha' => rw [add_mul]; exact Submodule.add_mem _ ha ha'
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

/-! ### Class multidegrees of neutral elements -/

variable {D ε}

/-- The embedding of a supported tensor lies in the total-grading piece. -/
theorem embed_mem_totGrading {n : ℕ} {col : Fin n → C} {y : (Fin n → W) → ℂ}
    (hy : Supported cls col y) : embed cls p ε n y ∈ totGrading (tupleVars cls p ε) n := by
  have h := freeGrading_le_totGrading (tupleVars cls p ε) (classCountN col) (embed_mem_freeGrading hy)
  rwa [sum_classCountN] at h

/-- **The class multidegree parts of a neutral element are neutral embeddings.** -/
theorem mproj_mem_algebra {a : FreeSuper (tupleVars cls p ε)} (ha : a ∈ D.algebra ε) {n : ℕ}
    {col : Fin n → C} (hmono : Monotone col) :
    ∃ y ∈ D.isoN ε col, mproj cls p ε (classCountN col) a = embed cls p ε n y := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n', col', hmono', y', hy', rfl⟩ := ha
    rw [mproj_of_mem cls p ε (embed_mem_freeGrading hy'.1.1)]
    by_cases hk : classCountN col' = classCountN col
    · have hn : n' = n := by rw [← sum_classCountN col', ← sum_classCountN col, hk]
      subst hn
      have hc := classCountN_injective hmono' hmono hk
      subst hc
      exact ⟨y', hy', by simp⟩
    · exact ⟨0, Submodule.zero_mem _, by simp [hk]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨y₁, hy₁, h₁⟩ := ha
    obtain ⟨y₂, hy₂, h₂⟩ := hb
    exact ⟨y₁ + y₂, Submodule.add_mem _ hy₁ hy₂, by rw [map_add, h₁, h₂, map_add]⟩
  | smul c a _ ha =>
    obtain ⟨y, hy, h⟩ := ha
    exact ⟨c • y, Submodule.smul_mem _ _ hy, by rw [map_smul, h, map_smul]⟩

variable (D ε)

open Classical in
/-- **The projections of the projection argument**: in each monotone class sequence of length `n`,
the orthogonal projection onto the isotypic neutral tensors, read through the embedding. -/
def Eproj (n : ℕ) : FreeSuper (tupleVars cls p ε) →ₗ[ℂ] FreeSuper (tupleVars cls p ε) :=
  ∑ col : Fin n → C, if h : Monotone col then
    embed cls p ε n ∘ₗ projOnto (D.isoN ε col) ∘ₗ (IsoTensor cls p ε col).subtype ∘ₗ
      (embedIso col h).symm.toLinearMap ∘ₗ
      (mproj cls p ε (classCountN col)).codRestrict _ (mproj_mem cls p ε _)
  else 0

variable {D ε}

/-- The inverse embedding isomorphism undoes the embedding on isotypic tensors. -/
theorem embedIso_symm_embed {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {z : (Fin n → W) → ℂ}
    (hz : z ∈ IsoTensor cls p ε col) (h : embed cls p ε n z ∈ freeGrading (tupleVars cls p ε)
      (classCountN col)) :
    (embedIso col hmono).symm ⟨embed cls p ε n z, h⟩ = ⟨z, hz⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  rfl

open Classical in
/-- The projection to rank `n` is the sum, over the monotone colourings `col` of length `n`, of the
    embedding of the orthogonal projection onto the neutral isotypic space of `col` of the
    class-count component of `a`. -/
theorem Eproj_apply (n : ℕ) (a : FreeSuper (tupleVars cls p ε)) :
    D.Eproj ε n a = ∑ col : Fin n → C, if h : Monotone col then
      embed cls p ε n (projOnto (D.isoN ε col) ((embedIso col h).symm
        ⟨mproj cls p ε (classCountN col) a, mproj_mem cls p ε _ a⟩ : (Fin n → W) → ℂ)) else 0 := by
  unfold Eproj
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun col _ => ?_
  split_ifs <;> rfl

/-- On an isotypic tensor of a monotone class sequence the projection is the orthogonal projection. -/
theorem Eproj_embed {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {z : (Fin n → W) → ℂ}
    (hz : z ∈ IsoTensor cls p ε col) :
    D.Eproj ε n (embed cls p ε n z) = embed cls p ε n (projOnto (D.isoN ε col) z) := by
  classical
  rw [Eproj_apply, Finset.sum_eq_single col]
  · simp only [hmono, dite_true]
    have h : (⟨mproj cls p ε (classCountN col) (embed cls p ε n z), mproj_mem cls p ε _ _⟩ :
        freeGrading (tupleVars cls p ε) (classCountN col)) =
        ⟨embed cls p ε n z, embed_mem_freeGrading hz.1⟩ := by
      apply Subtype.ext
      simp [mproj_of_mem cls p ε (embed_mem_freeGrading hz.1)]
    rw [h, embedIso_symm_embed hmono hz]
  · intro col' _ hne
    by_cases hm : Monotone col'
    · simp only [hm, dite_true]
      have hk : classCountN col ≠ classCountN col' := fun e =>
        hne (classCountN_injective hmono hm e).symm
      have h : (⟨mproj cls p ε (classCountN col') (embed cls p ε n z), mproj_mem cls p ε _ _⟩ :
          freeGrading (tupleVars cls p ε) (classCountN col')) = 0 := by
        apply Subtype.ext
        simp [mproj_of_mem cls p ε (embed_mem_freeGrading hz.1), hk]
      rw [h]
      simp
    · simp [hm]
  · simp

/-! ### Compatibility with right multiplication -/

/-- The part of fixed class parities as a linear map. -/
def parProjLin {n : ℕ} (π : C → ZMod 2) : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) where
  toFun := parProj cls p π
  map_add' := parProj_add π
  map_smul' := parProj_smul π

/-- Orthogonal projection onto the neutral isotypic space commutes with the parity projection. -/
theorem projOnto_parProj {n : ℕ} (col : Fin n → C) (π : C → ZMod 2) (z : (Fin n → W) → ℂ) :
    projOnto (D.isoN ε col) (parProj cls p π z) = parProj cls p π (projOnto (D.isoN ε col) z) :=
  projOnto_comm (parProjLin π) (parProjLin π) (fun x y => herm_parProj π x y)
    (fun _ hx => parProj_mem_isoN hx π) (fun _ hx => parProj_mem_isoN hx π) z

/-- Graded permutation of a supported tensor is supported for the permuted colouring. -/
theorem supported_permVec_any {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ}
    (hx : Supported cls col x) (σ : Perm (Fin n)) :
    Supported cls (fun i => col (σ⁻¹ i)) (permVec p σ x) := by
  intro w hw
  have hx' : x (fun a => w (σ a)) ≠ 0 := by
    intro h; apply hw; simp [permVec, h]
  have h1 := hx _ hx'
  funext i
  have := congrFun h1 (σ⁻¹ i)
  simp only [Perm.inv_def, Equiv.apply_symm_apply] at this
  rw [this, Perm.inv_def]

/-- The tensor product of supported tensors is supported on the appended colouring. -/
theorem supported_tensorVec {n m : ℕ} {col₁ : Fin n → C} {col₂ : Fin m → C} {x : (Fin n → W) → ℂ}
    {y : (Fin m → W) → ℂ} (hx : Supported cls col₁ x) (hy : Supported cls col₂ y) :
    Supported cls (Fin.append col₁ col₂) (tensorVec x y) :=
  Factor.supp_tensor (F := ⟨n, col₁, x⟩) (G := ⟨m, col₂, y⟩) hx hy

/-- **The projection argument's compatibility on parts of fixed class parities.** -/
theorem Eproj_mul_part {n m : ℕ} {col : Fin n → C} {col' : Fin m → C} (hmono : Monotone col)
    (hmono' : Monotone col') {z : (Fin n → W) → ℂ} (hz : z ∈ IsoTensor cls p ε col)
    {y : (Fin m → W) → ℂ} (hy : y ∈ D.isoN ε col') (π π' : C → ZMod 2) :
    D.Eproj ε (n + m) (embed cls p ε n (parProj cls p π z) * embed cls p ε m (parProj cls p π' y)) =
      D.Eproj ε n (embed cls p ε n (parProj cls p π z)) * embed cls p ε m (parProj cls p π' y) := by
  set ρ := lexSort (Fin.append col col')
  set cs : Fin (n + m) → C := fun i => Fin.append col col' (ρ⁻¹ i)
  have hcs : Monotone cs := monotone_sorted _
  set yπ := parProj cls p π' y
  have hyπ : yπ ∈ D.isoN ε col' := parProj_mem_isoN hy π'
  set T : ((Fin n → W) → ℂ) →ₗ[ℂ] ((Fin (n + m) → W) → ℂ) :=
    isoProj p ε cs ∘ₗ permVec p ρ ∘ₗ tensorRight yπ ∘ₗ isoProj p ε col
  set T' : ((Fin (n + m) → W) → ℂ) →ₗ[ℂ] ((Fin n → W) → ℂ) :=
    isoProj p ε col ∘ₗ contractRight yπ ∘ₗ permVec p ρ⁻¹ ∘ₗ isoProj p ε cs
  have hadj : ∀ x w, herm (T x) w = herm x (T' w) := by
    intro x w
    simp only [T, T', LinearMap.coe_comp, Function.comp_apply]
    rw [herm_isoProj, herm_permVec, show (tensorRight yπ) ((isoProj p ε col) x) =
      tensorVec ((isoProj p ε col) x) yπ from rfl, herm_tensorVec, herm_isoProj]
    rfl
  have hT : ∀ x ∈ D.isoN ε col, T x ∈ D.isoN ε cs := by
    intro x hx
    have h1 : isoProj p ε col x ∈ D.N col := D.N_isoProj hx.2
    have h2 := D.N_permVec (D.N_tensor h1 hyπ.2) ρ
    have h3 := D.N_isoProj (ε := ε) h2
    exact ⟨isoProj_mem (D.N_supported h2), h3⟩
  have hT' : ∀ w ∈ D.isoN ε cs, T' w ∈ D.isoN ε col := by
    intro w hw
    have h1 : isoProj p ε cs w ∈ D.N cs := D.N_isoProj hw.2
    have h2 := D.N_permVec h1 ρ⁻¹
    have hcol : (fun i => cs ((ρ⁻¹)⁻¹ i)) = Fin.append col col' := by
      funext i; simp [cs, Perm.inv_def]
    rw [hcol] at h2
    have h3 := D.N_contract h2 hyπ.2
    have hcol2 : (fun i => Fin.append col col' (Fin.castAdd m i)) = col := by
      funext i; simp
    rw [hcol2] at h3
    have h4 := D.N_isoProj (ε := ε) h3
    exact ⟨isoProj_mem (D.N_supported h3), h4⟩
  have hcomm := projOnto_comm T T' hadj hT hT'
  have hprod : ∀ u : (Fin n → W) → ℂ, u ∈ IsoTensor cls p ε col →
      (∀ v, u v ≠ 0 → parZ cls p v = π) →
      embed cls p ε n u * embed cls p ε m yπ =
        bitSign (crossExp ε (countZ col) π (countZ col') π') • embed cls p ε (n + m) (T u) := by
    intro u hu hπu
    have hsupp : Supported cls cs (permVec p ρ (tensorVec u yπ)) :=
      supported_permVec_any (supported_tensorVec hu.1 hyπ.1.1) ρ
    have hprod := embed_lexSort_tensor (ε := ε) col col' hmono hmono' ρ (isLexSort_lexSort _) u yπ π π'
      (fun v hv => ⟨hu.1 v hv, hπu v hv⟩) (parProj_support π' hy.1.1)
    have hb := bitSign_mul_self (crossExp ε (countZ col) π (countZ col') π')
    simp only [T, LinearMap.coe_comp, Function.comp_apply, hu.2]
    rw [show (tensorRight yπ) u = tensorVec u yπ from rfl, embed_isoProj hcs hsupp, hprod, smul_smul,
      hb, one_smul]
  have hzπ : parProj cls p π z ∈ IsoTensor cls p ε col := parProj_mem_iso hz π
  have hz' : projOnto (D.isoN ε col) (parProj cls p π z) ∈ D.isoN ε col := projOnto_mem _ _
  have hTz : T (parProj cls p π z) ∈ IsoTensor cls p ε cs := by
    simp only [T, LinearMap.coe_comp, Function.comp_apply, hzπ.2]
    exact isoProj_mem (supported_permVec_any (supported_tensorVec hzπ.1 hyπ.1.1) ρ)
  have hz'homog : ∀ v, projOnto (D.isoN ε col) (parProj cls p π z) v ≠ 0 → parZ cls p v = π := by
    rw [projOnto_parProj]
    intro v hv
    exact (parProj_support π (D.N_supported (projOnto_mem (D.isoN ε col) z).2) v hv).2
  rw [hprod _ hzπ (fun v hv => (parProj_support π hz.1 v hv).2), map_smul, Eproj_embed hcs hTz,
    hcomm, Eproj_embed hmono hzπ, hprod _ hz'.1 hz'homog]

end NeutralData

end SymPlGH.Algebra.SuperPoly
