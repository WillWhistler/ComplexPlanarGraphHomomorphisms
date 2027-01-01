module

public import SymPlGH.Algebra.SuperPoly.PermVecE
public import SymPlGH.Algebra.SuperPoly.NeutralSpanning
public import SymPlGH.Algebra.SuperPoly.ClassSign

/-!
# Invariant neutral tensors are spanned by placed exponent products

Lemma 15.24 (in a fixed multidegree the products of the generators in one
fixed order span; the placements of the spanning family).

For a list `gens` of neutral states with the spanning property of `exists_spanning_generators`, a neutral
tensor on a class sequence `col` invariant under the class-even permutations is a combination of the
exponent products `expF gens ks` (exponents at most the length) carried to the positions of `col` by
class-preserving bijections (`placedSet`, `mem_span_placedSet`). The isotypic parts of the sorted tensor
are recovered from their embeddings (`embedIso`), whose multidegree part only sees the exponent products
of the same class counts, and the isotypic projections are averages of class-preserving reindexings.
Placed products are compared along reindexings of the generators (`Factor.Reidx`, `placedSet_mono`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2}

/-! ### Reindexed factors -/

variable (p) in
/-- `F` is the graded reindexing of `G` along a bijection carrying the classes of `G` to those of
`F`. -/
def Factor.Reidx (F G : Factor C W) : Prop :=
  ∃ e : Fin G.len ≃ Fin F.len, (∀ a, G.col a = F.col (e a)) ∧ F.vec = permVecE p e G.vec

/-- Every factor is a graded reindexing of itself. -/
theorem Factor.Reidx.refl (F : Factor C W) : F.Reidx p F :=
  ⟨Equiv.refl _, fun _ => rfl, (permVecE_refl _).symm⟩

/-- Graded reindexing of factors is transitive. -/
theorem Factor.Reidx.trans {F G H : Factor C W} (h₁ : F.Reidx p G) (h₂ : G.Reidx p H) : F.Reidx p H := by
  obtain ⟨e₁, hc₁, hv₁⟩ := h₁
  obtain ⟨e₂, hc₂, hv₂⟩ := h₂
  exact ⟨e₂.trans e₁, fun a => (hc₂ a).trans (hc₁ _), by rw [hv₁, hv₂, permVecE_trans]⟩

/-- Graded reindexing of factors is compatible with the tensor product. -/
theorem Factor.Reidx.tensor {F F' G G' : Factor C W} (h : F.Reidx p G) (h' : F'.Reidx p G') :
    (F.tensor F').Reidx p (G.tensor G') := by
  obtain ⟨e, hc, hv⟩ := h
  obtain ⟨e', hc', hv'⟩ := h'
  have key : ∀ a : Fin (G.len + G'.len),
      Fin.append G.col G'.col a = Fin.append F.col F'.col (sumEquivE e e' a) := by
    intro a
    refine Fin.addCases (fun i => ?_) (fun j => ?_) a
    · rw [sumEquivE_castAdd, Fin.append_left, Fin.append_left]
      exact hc i
    · rw [sumEquivE_natAdd, Fin.append_right, Fin.append_right]
      exact hc' j
  refine ⟨sumEquivE e e', key, ?_⟩
  · simp only [Factor.tensor]
    rw [hv, hv', tensorVec_permVecE]
    rfl

/-- Graded reindexing of factors is compatible with tensor powers. -/
theorem Factor.Reidx.repF {F G : Factor C W} (h : F.Reidx p G) :
    ∀ k, (repF C W F k).Reidx p (repF C W G k)
  | 0 => Factor.Reidx.refl _
  | k + 1 => h.tensor (Factor.Reidx.repF h k)

/-- Graded reindexing of generator lists, entry by entry, is compatible with exponent products. -/
theorem Factor.Reidx.expF {gens gens' : List (Factor C W)} (h : List.Forall₂ (Factor.Reidx p) gens gens') :
    ∀ ks, (expF C W gens ks).Reidx p (expF C W gens' ks) := by
  induction h with
  | nil => intro ks; exact Factor.Reidx.refl _
  | cons hg _ ih =>
    intro ks
    cases ks with
    | nil => exact Factor.Reidx.refl _
    | cons k ks => exact (hg.repF k).tensor (ih ks)

/-! ### Placed exponent products -/

variable (p) in
/-- **The placed exponent products** of a list of factors on a class sequence: the products
`expF gens ks` with exponents at most `n`, carried to the positions `Fin n` by a bijection preserving the
classes. -/
def placedSet (gens : List (Factor C W)) (n : ℕ) (col : Fin n → C) : Set ((Fin n → W) → ℂ) :=
  {y | ∃ ks : List ℕ, ks.length = gens.length ∧ (∀ k ∈ ks, k ≤ n) ∧
    ∃ e : Fin (expF C W gens ks).len ≃ Fin n, (∀ a, (expF C W gens ks).col a = col (e a)) ∧
      y = permVecE p e (expF C W gens ks).vec}

/-- Reindexing a placed generator tensor gives a placed generator tensor. -/
theorem permVecE_mem_placedSet {gens : List (Factor C W)} {n n' : ℕ} {col : Fin n → C}
    {col' : Fin n' → C} (e' : Fin n ≃ Fin n') (hcol : ∀ i, col i = col' (e' i)) (hn : n ≤ n')
    {y : (Fin n → W) → ℂ} (hy : y ∈ placedSet p gens n col) :
    permVecE p e' y ∈ placedSet p gens n' col' := by
  obtain ⟨ks, hlen, hks, e, hc, rfl⟩ := hy
  exact ⟨ks, hlen, fun k hk => (hks k hk).trans hn, e.trans e', fun a => (hc a).trans (hcol _),
    permVecE_trans _ _ _⟩

/-- Reindexing preserves the span of the placed generator tensors. -/
theorem permVecE_mem_span_placedSet {gens : List (Factor C W)} {n n' : ℕ} {col : Fin n → C}
    {col' : Fin n' → C} (e' : Fin n ≃ Fin n') (hcol : ∀ i, col i = col' (e' i)) (hn : n ≤ n')
    {y : (Fin n → W) → ℂ} (hy : y ∈ Submodule.span ℂ (placedSet p gens n col)) :
    permVecE p e' y ∈ Submodule.span ℂ (placedSet p gens n' col') := by
  have h : (Submodule.span ℂ (placedSet p gens n col)).map (permVecE p e') ≤
      Submodule.span ℂ (placedSet p gens n' col') := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact Submodule.subset_span (permVecE_mem_placedSet e' hcol hn hz)
  exact h (Submodule.mem_map_of_mem hy)

/-- If two generator lists are related entrywise by graded reindexing, the placed products of the
    first lie among those of the second. -/
theorem placedSet_mono {gens gens' : List (Factor C W)} (h : List.Forall₂ (Factor.Reidx p) gens gens')
    (n : ℕ) (col : Fin n → C) : placedSet p gens n col ⊆ placedSet p gens' n col := by
  rintro _ ⟨ks, hlen, hks, e, hc, rfl⟩
  obtain ⟨e₀, hc₀, hv₀⟩ := Factor.Reidx.expF h ks
  exact ⟨ks, hlen.trans h.length_eq, hks, e₀.trans e, fun a => (hc₀ a).trans (hc _),
    by rw [hv₀, permVecE_trans]⟩

/-- Every tensor in the span of the placed generator tensors is supported. -/
theorem supported_of_mem_span_placedSet {gens : List (Factor C W)} (hs : ∀ g ∈ gens, g.Supp cls)
    {n : ℕ} {col : Fin n → C} {y : (Fin n → W) → ℂ}
    (hy : y ∈ Submodule.span ℂ (placedSet p gens n col)) : Supported cls col y := by
  have h : Submodule.span ℂ (placedSet p gens n col) ≤ supportedSub cls col := by
    rw [Submodule.span_le]
    rintro _ ⟨ks, _, _, e, hc, rfl⟩
    have h1 := supported_permVecE (p := p) (expF_supp_list gens ks hs) e
    have h2 : (fun i => (expF C W gens ks).col (e.symm i)) = col := funext fun i => by
      rw [hc, Equiv.apply_symm_apply]
    rw [h2] at h1
    exact h1
  exact h hy

/-! ### The monotone isotypic case -/

/-- The class counts of a colouring are invariant under reindexing. -/
theorem classCountN_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (col : Fin m → C) :
    classCountN (fun i => col (e.symm i)) = classCountN col := by
  funext c
  unfold classCountN
  exact Equiv.sum_comp e.symm (fun i => if col i = c then 1 else 0)

/-- The embedding is compatible with reindexing along an equality of lengths. -/
theorem embed_finCongr {m n : ℕ} (ε : C → ZMod 2) (h : m = n) (z : (Fin m → W) → ℂ) :
    embed cls p ε n (permVecE p (finCongr h) z) = embed cls p ε m z := by
  subst h
  rw [finCongr_refl, permVecE_refl]

/-- For a monotone colouring `col`, if the embeddings of the neutral isotypic tensors of `col` lie
    in the span of the sorted embeddings of the exponent products of `gens` with exponents at most
    `n`, then every neutral isotypic tensor of `col` lies in the span of the placed generator
    tensors. -/
theorem mem_span_placedSet_of_iso (D : NeutralData cls p) (gens : List (Factor C W))
    (hs : ∀ g ∈ gens, g.Supp cls) (ε : C → ZMod 2) {n : ℕ} {col : Fin n → C} (hmono : Monotone col)
    (hgens : ∀ y ∈ D.isoN ε col, embed cls p ε n y ∈ Submodule.span ℂ {a | ∃ ks : Fin gens.length → ℕ,
      (∀ j, ks j ≤ n) ∧ a = sE cls p ε (expF C W gens (List.ofFn ks))})
    {y : (Fin n → W) → ℂ} (hy : y ∈ D.isoN ε col) :
    y ∈ Submodule.span ℂ (placedSet p gens n col) := by
  classical
  set P := Submodule.span ℂ (placedSet p gens n col)
  set M := P.map ((embed cls p ε n).comp (isoProj p ε col))
  have hgen : ∀ ks : Fin gens.length → ℕ, (∀ j, ks j ≤ n) →
      mproj cls p ε (classCountN col) (sE cls p ε (expF C W gens (List.ofFn ks))) ∈ M := by
    intro ks hks
    set F := expF C W gens (List.ofFn ks)
    have hF : F.Supp cls := expF_supp_list gens _ hs
    rw [mproj_of_mem cls p ε (sE_mem_freeGrading (p := p) (ε := ε) hF)]
    by_cases hc : classCountN F.col = classCountN col
    · rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]
      have hlen : F.len = n := by rw [← sum_classCountN F.col, hc, sum_classCountN]
      set e : Fin F.len ≃ Fin n := (lexSort F.col).trans (finCongr hlen)
      have hmonoS : Monotone fun i => F.col (e.symm i) := by
        intro i j hij
        exact monotone_sorted F.col (show (finCongr hlen).symm i ≤ (finCongr hlen).symm j by
          simpa using hij)
      have hcolS : (fun i => F.col (e.symm i)) = col :=
        classCountN_injective hmonoS hmono ((classCountN_equiv e F.col).trans hc)
      have hcol : ∀ a, F.col a = col (e a) := fun a => by
        rw [← hcolS]
        simp only [Equiv.symm_apply_apply]
      have hmem : permVecE p e F.vec ∈ placedSet p gens n col :=
        ⟨List.ofFn ks, by simp, fun k hk => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
          exact hks j, e, hcol, rfl⟩
      refine ⟨permVecE p e F.vec, Submodule.subset_span hmem, ?_⟩
      have hsupp : Supported cls col (permVecE p e F.vec) := by
        have := supported_permVecE (p := p) hF e
        rwa [hcolS] at this
      simp only [LinearMap.coe_comp, Function.comp_apply]
      rw [embed_isoProj hmono hsupp]
      show _ = embed cls p ε F.len (permVec p (lexSort F.col) F.vec)
      rw [← embed_finCongr ε hlen, ← permVecE_perm, permVecE_trans]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hc)]
      exact M.zero_mem
  have hsupp : Supported cls col y := hy.1.1
  have hy₁ : embed cls p ε n y ∈ M := by
    have hfix : mproj cls p ε (classCountN col) (embed cls p ε n y) = embed cls p ε n y := by
      rw [mproj_of_mem cls p ε (embed_mem_freeGrading hsupp), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [← hfix]
    have hle : (Submodule.span ℂ {a | ∃ ks : Fin gens.length → ℕ, (∀ j, ks j ≤ n) ∧
        a = sE cls p ε (expF C W gens (List.ofFn ks))}).map (mproj cls p ε (classCountN col)) ≤ M := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨a, ⟨ks, hks, rfl⟩, rfl⟩
      exact hgen ks hks
    exact hle (Submodule.mem_map_of_mem (hgens y hy))
  obtain ⟨z, hz, hzy⟩ := hy₁
  have hzs : Supported cls col z := supported_of_mem_span_placedSet hs hz
  have hiso : isoProj p ε col z ∈ IsoTensor cls p ε col := isoProj_mem hzs
  have heq : y = isoProj p ε col z := by
    have hinj := (embedIso (cls := cls) (p := p) (ε := ε) col hmono).injective
    have := @hinj ⟨y, hy.1⟩ ⟨isoProj p ε col z, hiso⟩ (Subtype.ext (by
      rw [embedIso_apply, embedIso_apply]
      exact hzy.symm))
    exact congrArg Subtype.val this
  rw [heq, isoProj_apply]
  refine P.smul_mem _ (P.sum_mem fun σ hσ => P.smul_mem _ ?_)
  have hσ' := mem_classPerms.mp hσ
  rw [← permVecE_perm]
  exact permVecE_mem_span_placedSet σ (fun i => (hσ' i).symm) le_rfl hz

/-! ### Invariant tensors -/

/-- Conjugating a class-even permutation by a reindexing gives a class-even permutation. -/
theorem classEvenG_conj {n : ℕ} {col : Fin n → C} (τ : Perm (Fin n)) {ρ : Perm (Fin n)}
    (hρ : ClassEvenG (fun i => col (τ⁻¹ i)) ρ) : ClassEvenG col (τ⁻¹ * ρ * τ) := by
  classical
  obtain ⟨h, hs⟩ := hρ
  have h' : ∀ i, col ((τ⁻¹ * ρ * τ) i) = col i := fun i => by
    have := h (τ i)
    simp only at this
    rw [show τ⁻¹ (τ i) = i by simp] at this
    simpa only [Perm.mul_apply] using this
  refine ⟨h', fun c => ?_⟩
  let e : {j // col (τ⁻¹ j) = c} ≃ {i // col i = c} :=
    { toFun := fun j => ⟨τ⁻¹ j.1, j.2⟩
      invFun := fun i => ⟨τ i.1, by simpa using i.2⟩
      left_inv := fun j => Subtype.ext (by simp)
      right_inv := fun i => Subtype.ext (by simp) }
  have hperm : (τ⁻¹ * ρ * τ).subtypePerm (p := fun i => col i = c) (fun i => by rw [h' i]) =
      e.permCongr (ρ.subtypePerm (p := fun j => col (τ⁻¹ j) = c) fun j => by
        rw [show col (τ⁻¹ (ρ j)) = col (τ⁻¹ j) from h j]) := by
    ext i
    simp [e, Equiv.permCongr_apply]
  rw [hperm, Perm.sign_permCongr]
  exact hs c

/-- **Invariant neutral tensors are spanned by placed exponent products.** -/
theorem mem_span_placedSet (D : NeutralData cls p) (gens : List (Factor C W))
    (hs : ∀ g ∈ gens, g.Supp cls)
    (hgens : ∀ (ε : C → ZMod 2) (n : ℕ) (col : Fin n → C), Monotone col → ∀ y ∈ D.isoN ε col,
      embed cls p ε n y ∈ Submodule.span ℂ {a | ∃ ks : Fin gens.length → ℕ, (∀ j, ks j ≤ n) ∧
        a = sE cls p ε (expF C W gens (List.ofFn ks))})
    {n : ℕ} {col : Fin n → C} {x : (Fin n → W) → ℂ} (hx : x ∈ D.N col)
    (hinv : ∀ σ, ClassEvenG col σ → permVec p σ x = x) :
    x ∈ Submodule.span ℂ (placedSet p gens n col) := by
  classical
  set τ := lexSort col
  set col' : Fin n → C := fun i => col (τ⁻¹ i)
  have hmono : Monotone col' := monotone_sorted col
  set x' := permVec p τ x
  have hx' : x' ∈ D.N col' := D.N_permVec hx τ
  have hinv' : ∀ ρ, ClassEvenG col' ρ → permVec p ρ x' = x' := by
    intro ρ hρ
    have h1 := hinv _ (classEvenG_conj τ hρ)
    have h2 : ρ * τ = τ * (τ⁻¹ * ρ * τ) := by group
    show permVec p ρ (permVec p τ x) = permVec p τ x
    rw [permVec_mul, h2, ← permVec_mul, h1]
  have hsum := sum_isoProj_of_invariant p hmono hinv'
  have hc : (((classPerms col').card : ℂ)⁻¹ * ((2 : ℂ) ^ Fintype.card C *
      ((classPerms col').filter (ClassEvenG col')).card)) ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (card_classPerms_ne_zero col')) (mul_ne_zero (pow_ne_zero _
      two_ne_zero) ?_)
    have h1 : (1 : Perm (Fin n)) ∈ (classPerms col').filter (ClassEvenG col') :=
      Finset.mem_filter.mpr ⟨one_mem_classPerms col', ⟨fun _ => rfl, fun c => by
        rw [Perm.subtypePerm_one, Perm.sign_one]⟩⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨1, h1⟩).ne'
  have hx'span : x' ∈ Submodule.span ℂ (placedSet p gens n col') := by
    have : x' = (((classPerms col').card : ℂ)⁻¹ * ((2 : ℂ) ^ Fintype.card C *
        ((classPerms col').filter (ClassEvenG col')).card))⁻¹ •
        ∑ ε : C → ZMod 2, isoProj p ε col' x' := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ε _ => ?_)
    refine mem_span_placedSet_of_iso D gens hs ε hmono (hgens ε n col' hmono) ⟨?_, D.N_isoProj hx'⟩
    exact isoProj_mem (D.N_supported hx')
  have hxx : x = permVecE p τ⁻¹ x' := by
    rw [permVecE_perm]
    show x = permVec p τ⁻¹ (permVec p τ x)
    rw [permVec_mul, inv_mul_cancel, permVec_one]
  rw [hxx]
  exact permVecE_mem_span_placedSet τ⁻¹ (fun i => rfl) le_rfl hx'span

end SymPlGH.Algebra.SuperPoly
