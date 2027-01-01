module

public import SymPlGH.Algebra.SuperPoly.NeutralGeneration

/-!
# The finite spanning family of neutral states

See Section 15.

From finitely many parts of neutral states generating the algebra of neutral states, every isotypic
neutral tensor on a monotone class sequence is embedded into the span of the sorted embeddings of the
products `g₁^{k₁} ⋯ g_t^{k_t}` (`expF`) of a fixed finite list of neutral states `gens` of positive
length, with exponents at most the length of the sequence (`exists_spanning_generators`). The parts are
combinations of class parity signs of states (`Factor.signF`), products of parts are sorted products of
such states, and products of even states in any order are scalar multiples of the products in the order
of `gens` (`exists_rel_of_perm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C] {W : Type} [Fintype W] [DecidableEq W]
  {cls : W → C} {p : W → ZMod 2} {ε : C → ZMod 2}

variable (cls p) in
/-- The sign `(-1)^{Σ_c τ_c π_c}` of the class parities `π` of a tuple, for `τ : C → ZMod 2`. -/
def signVec {n : ℕ} (τ : C → ZMod 2) (x : (Fin n → W) → ℂ) : (Fin n → W) → ℂ :=
  fun v => bitSign (∑ c, τ c * parZ cls p v c) * x v

variable (cls p) in
/-- The class parity sign of a factor. -/
def Factor.signF (τ : C → ZMod 2) (F : Factor C W) : Factor C W := ⟨F.len, F.col, signVec cls p τ F.vec⟩

/-- Applying two sign twists in succession is the sign twist by their sum. -/
theorem signVec_signVec {n : ℕ} (τ τ' : C → ZMod 2) (x : (Fin n → W) → ℂ) :
    signVec cls p τ' (signVec cls p τ x) = signVec cls p (τ + τ') x := by
  funext v
  simp only [signVec, Pi.add_apply, add_mul, Finset.sum_add_distrib, bitSign_add]
  ring

/-- The class parity sign is the sign twist by the indicator of `T`. -/
theorem classParitySign_eq_signVec {n : ℕ} (T : Finset C) (x : (Fin n → W) → ℂ) :
    classParitySign cls p T x = signVec cls p (fun c => if c ∈ T then 1 else 0) x := by
  funext v
  simp only [classParitySign, signVec, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
    Finset.univ_inter]

/-- The sign twist commutes with tensor products. -/
theorem signVec_tensorVec {n m : ℕ} (τ : C → ZMod 2) (x : (Fin n → W) → ℂ) (y : (Fin m → W) → ℂ) :
    signVec cls p τ (tensorVec x y) = tensorVec (signVec cls p τ x) (signVec cls p τ y) := by
  funext u
  set v : Fin n → W := fun i => u (Fin.castAdd m i)
  set w : Fin m → W := fun j => u (Fin.natAdd n j)
  have hu : u = Fin.append v w := by
    funext a; refine Fin.addCases (fun i => ?_) (fun j => ?_) a <;> simp [v, w]
  have hpar : ∀ c, parZ cls p u c = parZ cls p v c + parZ cls p w c := by
    intro c; rw [hu, parZ_append]
  simp only [signVec, tensorVec, hpar, mul_add, Finset.sum_add_distrib, bitSign_add]
  ring

/-- The sign twist of a tensor product of factors is the tensor product of the sign twists. -/
theorem Factor.signF_tensor (τ : C → ZMod 2) (F G : Factor C W) :
    (F.tensor G).signF cls p τ = (F.signF cls p τ).tensor (G.signF cls p τ) := by
  simp only [Factor.signF, Factor.tensor, signVec_tensorVec]

/-- The sign twist fixes the unit factor. -/
theorem Factor.signF_unit (τ : C → ZMod 2) : (Factor.unit C W).signF cls p τ = Factor.unit C W := by
  simp only [Factor.signF, Factor.unit, Factor.mk.injEq, heq_eq_eq, true_and]
  funext v
  have : parZ cls p v = 0 := by funext c; simp [parZ]
  simp [signVec, this]

/-- The sign twist of a nested product of factors is the nested product of the sign twists. -/
theorem Factor.signF_nestedF (τ : C → ZMod 2) (L : List (Factor C W)) :
    (nestedF C W L).signF cls p τ = nestedF C W (L.map (Factor.signF cls p τ)) := by
  induction L with
  | nil => exact Factor.signF_unit τ
  | cons F L ih => rw [nestedF, Factor.signF_tensor, ih, List.map_cons, nestedF]

/-- A part of fixed class parities is a combination of class parity signs. -/
theorem parProj_eq_sum_signVec {n : ℕ} (π : C → ZMod 2) (x : (Fin n → W) → ℂ) :
    ∃ a : (C → ZMod 2) → ℂ, parProj cls p π x = ∑ τ, a τ • signVec cls p τ x := by
  classical
  rw [parProj_eq_sum]
  simp only [classParitySign_eq_signVec, Finset.smul_sum, smul_smul]
  refine ⟨fun τ => ∑ T ∈ (Finset.univ : Finset C).powerset,
    if (fun c => if c ∈ T then (1 : ZMod 2) else 0) = τ then
      ((2 : ℂ) ^ Fintype.card C)⁻¹ * bitSign (∑ c ∈ T, π c) else 0, ?_⟩
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-! ### Products of parts -/

variable (cls p ε) in
/-- The sorted embedding of a factor. -/
def sE (G : Factor C W) : FreeSuper (tupleVars cls p ε) := sortEmbed cls p ε G.col G.vec

variable (cls p ε) in
/-- The span of the sorted embeddings of products of lists of factors from a set. -/
def prodSpan (Q : Set (Factor C W)) : Submodule ℂ (FreeSuper (tupleVars cls p ε)) :=
  Submodule.span ℂ {a | ∃ L : List (Factor C W), (∀ G ∈ L, G ∈ Q) ∧ a = sE cls p ε (nestedF C W L)}

/-- The sorted embedding of the unit factor is one. -/
theorem sE_unit : sE cls p ε (Factor.unit C W) = 1 := by
  have hmono : Monotone (Fin.elim0 : Fin 0 → C) := fun i => i.elim0
  simp only [sE, Factor.unit]
  rw [sortEmbed_of_monotone hmono, embed_zero, one_smul]

/-- The sorted embedding is additive over finite sums. -/
theorem sortEmbed_sum {n : ℕ} (col : Fin n → C) {ι : Type} (s : Finset ι)
    (f : ι → (Fin n → W) → ℂ) :
    sortEmbed cls p ε col (∑ i ∈ s, f i) = ∑ i ∈ s, sortEmbed cls p ε col (f i) := by
  simp [sortEmbed, map_sum]

/-- The product of a part of a factor with the sorted embedding of a product lies in the span of the sorted
embeddings of products of class parity signs. -/
theorem part_mul_sE_mem {Q : Set (Factor C W)} (hQ : ∀ G ∈ Q, ∀ τ, G.signF cls p τ ∈ Q)
    {F : Factor C W} (hF : F.Supp cls) (hFQ : ∀ τ, F.signF cls p τ ∈ Q) {L : List (Factor C W)}
    (hL : ∀ G ∈ L, G ∈ Q) (hLs : ∀ G ∈ L, G.Supp cls) (π : C → ZMod 2) :
    F.part cls p ε π * sE cls p ε (nestedF C W L) ∈ prodSpan cls p ε Q := by
  set Y := nestedF C W L
  have hY : Y.Supp cls := nestedF_supp hLs
  rw [sE, ← Y.sum_part, Finset.mul_sum]
  refine Submodule.sum_mem _ fun π' _ => ?_
  have hprod := sortEmbed_tensor (ε := ε) F.col Y.col (parProj cls p π F.vec) (parProj cls p π' Y.vec)
    π π' (parProj_support π hF) (parProj_support π' hY)
  have hb := bitSign_mul_self (crossExp ε (countZ F.col) π (countZ Y.col) π')
  have hpart : F.part cls p ε π * Y.part cls p ε π' =
      bitSign (crossExp ε (countZ F.col) π (countZ Y.col) π') •
        sortEmbed cls p ε (Fin.append F.col Y.col)
          (tensorVec (parProj cls p π F.vec) (parProj cls p π' Y.vec)) := by
    rw [hprod, smul_smul, hb, one_smul]; rfl
  rw [hpart]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨a, ha⟩ := parProj_eq_sum_signVec (cls := cls) (p := p) π F.vec
  obtain ⟨b, hb'⟩ := parProj_eq_sum_signVec (cls := cls) (p := p) π' Y.vec
  rw [ha, hb']
  have hbil : tensorVec (∑ τ, a τ • signVec cls p τ F.vec) (∑ τ', b τ' • signVec cls p τ' Y.vec) =
      ∑ τ, ∑ τ', (a τ * b τ') • tensorVec (signVec cls p τ F.vec) (signVec cls p τ' Y.vec) := by
    funext u
    simp only [tensorVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun τ' _ => by ring
  rw [hbil, sortEmbed_sum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [sortEmbed_sum]
  refine Submodule.sum_mem _ fun τ' _ => ?_
  rw [show sortEmbed cls p ε (Fin.append F.col Y.col) ((a τ * b τ') •
      tensorVec (signVec cls p τ F.vec) (signVec cls p τ' Y.vec)) = (a τ * b τ') •
      sE cls p ε ((F.signF cls p τ).tensor (Y.signF cls p τ')) by
    simp only [sE, sortEmbed, Factor.signF, Factor.tensor, map_smul]
    rfl]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨F.signF cls p τ :: L.map (Factor.signF cls p τ'),
    ?_, ?_⟩)
  · intro G hG
    rcases List.mem_cons.mp hG with rfl | hG
    · exact hFQ τ
    · obtain ⟨G', hG', rfl⟩ := List.mem_map.mp hG
      exact hQ G' (hL G' hG') τ'
  · rw [nestedF, ← Factor.signF_nestedF]

/-- Products of parts of factors from a family closed under sign twists stay in the generated set. -/
theorem part_mul_mem {Q : Set (Factor C W)} (hQ : ∀ G ∈ Q, ∀ τ, G.signF cls p τ ∈ Q)
    (hQs : ∀ G ∈ Q, G.Supp cls) {F : Factor C W} (hF : F.Supp cls) (hFQ : ∀ τ, F.signF cls p τ ∈ Q)
    (π : C → ZMod 2) {v : FreeSuper (tupleVars cls p ε)} (hv : v ∈ prodSpan cls p ε Q) :
    F.part cls p ε π * v ∈ prodSpan cls p ε Q := by
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨L, hL, rfl⟩ := ha
    exact part_mul_sE_mem hQ hF hFQ hL (fun G hG => hQs G (hL G hG)) π
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- **Products of parts of factors lie in the span of the sorted embeddings of products.** -/
theorem prod_parts_mem {Q : Set (Factor C W)} (hQ : ∀ G ∈ Q, ∀ τ, G.signF cls p τ ∈ Q)
    (hQs : ∀ G ∈ Q, G.Supp cls) :
    ∀ (l : List (Factor C W × (C → ZMod 2))), (∀ e ∈ l, ∀ τ, e.1.signF cls p τ ∈ Q) →
      (∀ e ∈ l, e.1.Supp cls) →
      (l.map fun e => e.1.part cls p ε e.2).prod ∈ prodSpan cls p ε Q
  | [], _, _ => by
    rw [List.map_nil, List.prod_nil, ← sE_unit (cls := cls) (p := p) (ε := ε)]
    exact Submodule.subset_span ⟨[], by simp, rfl⟩
  | e :: l, h1, h2 => by
    rw [List.map_cons, List.prod_cons]
    exact part_mul_mem hQ hQs (h2 e (List.mem_cons_self ..)) (h1 e (List.mem_cons_self ..)) e.2
      (prod_parts_mem hQ hQs l (fun e' he' => h1 e' (List.mem_cons_of_mem _ he'))
        (fun e' he' => h2 e' (List.mem_cons_of_mem _ he')))

/-! ### Exponent products -/

variable (C W) in
/-- The `k`-th power of a factor, nested to the right and closed by the unit. -/
def repF (g : Factor C W) : ℕ → Factor C W
  | 0 => Factor.unit C W
  | k + 1 => g.tensor (repF g k)

variable (C W) in
/-- **The exponent product** `g₁^{k₁} ⋯ g_t^{k_t}` of a list of factors. -/
def expF : List (Factor C W) → List ℕ → Factor C W
  | g :: gs, k :: ks => (repF C W g k).tensor (expF gs ks)
  | [], _ => Factor.unit C W
  | _ :: _, [] => Factor.unit C W

/-- The `k`-fold repetition of a factor is the nested product of `k` copies. -/
theorem repF_eq_nestedF (g : Factor C W) (k : ℕ) : repF C W g k = nestedF C W (List.replicate k g) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repF, ih, List.replicate_succ, nestedF]

/-- The class counts of an exponentiated product of generators. -/
theorem countZ_expF (gens : List (Factor C W)) (c : Factor C W → ℕ) :
    countZ (expF C W gens (gens.map c)).col =
      countZ (nestedF C W (gens.flatMap fun g => List.replicate (c g) g)).col := by
  induction gens with
  | nil => rfl
  | cons g gs ih =>
    have e1 : expF C W (g :: gs) ((g :: gs).map c) =
        (repF C W g (c g)).tensor (expF C W gs (gs.map c)) := rfl
    have e2 : (g :: gs).flatMap (fun g => List.replicate (c g) g) =
        List.replicate (c g) g ++ gs.flatMap (fun g => List.replicate (c g) g) := rfl
    rw [e1, e2, Factor.countZ_tensor, repF_eq_nestedF, ih, countZ_nestedF, countZ_nestedF,
      countZ_nestedF, List.map_append, List.sum_append]

/-- For supported generators, the exponentiated product with exponents `c` is related, with factor
    `1`, to the nested product in which each generator `g` is repeated `c g` times. -/
theorem rel_expF {gens : List (Factor C W)} (hs : ∀ g ∈ gens, g.Supp cls) (c : Factor C W → ℕ) :
    (expF C W gens (gens.map c)).Rel cls p ε
      (nestedF C W (gens.flatMap fun g => List.replicate (c g) g)) 1 := by
  induction gens with
  | nil => exact Factor.Rel.refl _
  | cons g gs ih =>
    have hg := hs g (List.mem_cons_self ..)
    have hgs : ∀ g' ∈ gs, g'.Supp cls := fun g' h => hs g' (List.mem_cons_of_mem _ h)
    have hrep : ∀ G ∈ List.replicate (c g) g, G.Supp cls := fun G h => by
      rw [List.eq_of_mem_replicate h]; exact hg
    have hflat : ∀ G ∈ gs.flatMap (fun g => List.replicate (c g) g), G.Supp cls := by
      intro G hG
      obtain ⟨g', hg', hG'⟩ := List.mem_flatMap.mp hG
      rw [List.eq_of_mem_replicate hG']; exact hgs g' hg'
    have hexpS : (expF C W gs (gs.map c)).Supp cls := by
      clear ih
      induction gs with
      | nil => exact Factor.supp_unit
      | cons g' gs' ih' =>
        have hg' := hgs g' (List.mem_cons_self ..)
        refine Factor.supp_tensor ?_ (ih' (fun g'' h => hs g'' ?_) (fun g'' h => hgs g'' ?_) ?_)
        · rw [repF_eq_nestedF]; exact nestedF_supp fun G h => by rw [List.eq_of_mem_replicate h]; exact hg'
        · rcases List.mem_cons.mp h with h | h
          · exact h ▸ List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        · exact List.mem_cons_of_mem _ h
        · intro G hG
          obtain ⟨g'', hg'', hG'⟩ := List.mem_flatMap.mp hG
          rw [List.eq_of_mem_replicate hG']; exact hgs g'' (List.mem_cons_of_mem _ hg'')
    have e1 : expF C W (g :: gs) ((g :: gs).map c) =
        (repF C W g (c g)).tensor (expF C W gs (gs.map c)) := rfl
    have e2 : (g :: gs).flatMap (fun g => List.replicate (c g) g) =
        List.replicate (c g) g ++ gs.flatMap (fun g => List.replicate (c g) g) := rfl
    rw [e1, e2, repF_eq_nestedF]
    have h1 := Factor.Rel.tensor (p := p) (ε := ε) (nestedF_supp hrep) (nestedF_supp hrep) hexpS
      (nestedF_supp hflat) rfl (countZ_expF gs c) (Factor.Rel.refl _) (ih hgs)
    have h2 := rel_nestedF_append (p := p) (ε := ε) hrep hflat
    have := h1.trans h2
    rwa [one_mul, one_mul] at this

/-! ### The spanning family -/

namespace NeutralData

variable (D : NeutralData cls p)

/-- The standard factor set is closed under sign twists. -/
theorem signF_mem {F : Factor C W} (hF : F ∈ D.St) (τ : C → ZMod 2) : F.signF cls p τ ∈ D.St := by
  classical
  obtain ⟨n, col, x⟩ := F
  have h := D.parity_mem hF (Finset.univ.filter fun c => τ c = 1)
  rw [classParitySign_eq_signVec] at h
  have hτ : (fun c => if c ∈ Finset.univ.filter (fun c => τ c = 1) then (1 : ZMod 2) else 0) = τ := by
    funext c
    rcases zmod2_cases (τ c) with h' | h' <;> simp [h']
  rw [hτ] at h
  exact h

/-- Two successive sign twists of a factor form the sign twist by the sum. -/
theorem signF_signF (F : Factor C W) (τ τ' : C → ZMod 2) :
    (F.signF cls p τ).signF cls p τ' = F.signF cls p (τ + τ') := by
  simp only [Factor.signF, signVec_signVec]

variable (ε) in
/-- **For one choice of signs, finitely many neutral states of positive length, closed under the class
parity signs, span the embeddings of the isotypic neutral tensors by sorted products.** -/
theorem exists_prodSpan : ∃ Q : Finset (Factor C W), (∀ G ∈ Q, G ∈ D.St ∧ 0 < G.len) ∧
    ∀ (n : ℕ) (col : Fin n → C), Monotone col → ∀ y ∈ D.isoN ε col,
      embed cls p ε n y ∈ prodSpan cls p ε (Q : Set (Factor C W)) := by
  classical
  obtain ⟨s, hs, hadj⟩ := D.exists_finite_generators ε
  have hsrc : ∀ a ∈ s, ∃ (F : Factor C W) (π : C → ZMod 2), F ∈ D.St ∧ 0 < F.len ∧
      a = F.part cls p ε π := by
    intro a ha
    obtain ⟨n, col, x, π, hn, hmono, hx, rfl⟩ := hs ha
    exact ⟨⟨n, col, x⟩, π, hx, hn, by simp [Factor.part, sortEmbed_of_monotone hmono]⟩
  have : Inhabited (Factor C W) := ⟨Factor.unit C W⟩
  choose! src prt hsrc using hsrc
  set Q : Finset (Factor C W) := (s ×ˢ (Finset.univ : Finset (C → ZMod 2))).image
    fun aτ => (src aτ.1).signF cls p aτ.2
  have hQ : ∀ G ∈ (Q : Set (Factor C W)), ∀ τ, G.signF cls p τ ∈ (Q : Set (Factor C W)) := by
    intro G hG τ
    simp only [Q, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_univ, and_true] at hG ⊢
    obtain ⟨⟨a, τ'⟩, ha, rfl⟩ := hG
    exact ⟨(a, τ' + τ), ha, (signF_signF _ τ' τ).symm⟩
  have hQmem : ∀ G ∈ Q, G ∈ D.St ∧ 0 < G.len := by
    intro G hG
    simp only [Q, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hG
    obtain ⟨⟨a, τ⟩, ha, rfl⟩ := hG
    exact ⟨D.signF_mem (hsrc a ha).1 τ, (hsrc a ha).2.1⟩
  refine ⟨Q, hQmem, fun n col hmono y hy => ?_⟩
  have hyB : embed cls p ε n y ∈ D.algebra ε := Submodule.subset_span ⟨n, col, hmono, y, hy, rfl⟩
  rw [← hadj] at hyB
  have hspan : (Algebra.adjoin ℂ (s : Set (FreeSuper (tupleVars cls p ε)))).toSubmodule ≤
      prodSpan cls p ε (Q : Set (Factor C W)) := by
    rw [Algebra.adjoin_eq_span]
    refine Submodule.span_le.mpr fun m hm => ?_
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hm
    have : l.prod = ((l.map fun a => (src a, prt a)).map fun e => e.1.part cls p ε e.2).prod := by
      rw [List.map_map]
      congr 1
      refine (List.map_id l).symm.trans (List.map_congr_left fun a ha => ?_)
      exact (hsrc a (hl a ha)).2.2
    rw [this]
    refine prod_parts_mem hQ (fun G hG => D.supp G (hQmem G hG).1) _ ?_ ?_
    · intro e he τ
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      simp only [Q, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
        Finset.mem_univ, and_true]
      exact ⟨(a, τ), hl a ha, rfl⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact D.supp _ (hsrc a (hl a ha)).1
  exact hspan hyB

end NeutralData

/-- The `k`-fold repetition of a factor has `k` times its length. -/
theorem len_repF (g : Factor C W) (k : ℕ) : (repF C W g k).len = k * g.len := by
  induction k with
  | zero => simp [repF, Factor.unit]
  | succ k ih => simp only [repF, Factor.tensor, ih]; ring

/-- A product of powers of supported factors is supported. -/
theorem expF_supp_list : ∀ (gens : List (Factor C W)) (ks : List ℕ), (∀ g ∈ gens, g.Supp cls) →
    (expF C W gens ks).Supp cls
  | [], _, _ => Factor.supp_unit
  | _ :: _, [], _ => Factor.supp_unit
  | g :: gs, k :: ks, hs => by
    refine Factor.supp_tensor ?_ (expF_supp_list gs ks fun g' h => hs g' (List.mem_cons_of_mem _ h))
    rw [repF_eq_nestedF]
    exact nestedF_supp fun G h => by rw [List.eq_of_mem_replicate h]; exact hs g (List.mem_cons_self ..)

/-- The length of an exponentiated product is at least each exponent times the length of the
    corresponding generator. -/
theorem le_len_expF : ∀ (gens : List (Factor C W)) (ks : Fin gens.length → ℕ) (j : Fin gens.length),
    ks j * (gens.get j).len ≤ (expF C W gens (List.ofFn ks)).len
  | [], _, j => j.elim0
  | g :: gs, ks, j => by
    rw [List.ofFn_succ]
    show ks j * ((g :: gs).get j).len ≤ (repF C W g (ks 0)).len +
      (expF C W gs (List.ofFn fun i => ks i.succ)).len
    rw [len_repF]
    refine Fin.cases ?_ (fun j' => ?_) j
    · show ks 0 * g.len ≤ ks 0 * g.len + _
      exact Nat.le_add_right _ _
    · have := le_len_expF gs (fun i => ks i.succ) j'
      exact le_add_left this

/-- The class counts of a colouring are invariant under permutation. -/
theorem classCountN_perm {n : ℕ} (σ : Perm (Fin n)) (col : Fin n → C) :
    classCountN (fun i => col (σ⁻¹ i)) = classCountN col := by
  funext c
  unfold classCountN
  exact Equiv.sum_comp σ⁻¹ (fun i => if col i = c then 1 else 0)

/-- The sorted embedding of a supported factor lies in the corresponding graded piece of the free
    algebra. -/
theorem sE_mem_freeGrading {G : Factor C W} (hG : G.Supp cls) :
    sE cls p ε G ∈ freeGrading (tupleVars cls p ε) (classCountN G.col) := by
  have h := embed_mem_freeGrading (cls := cls) (p := p) (ε := ε)
    (NeutralData.supported_permVec_any (p := p) hG (lexSort G.col))
  rwa [classCountN_perm] at h

/-- The list of values of `f` on the entries of `l` is `l.map f`. -/
theorem ofFn_get_comp {α β : Type} (l : List α) (f : α → β) :
    List.ofFn (fun j : Fin l.length => f (l.get j)) = l.map f := by
  apply List.ext_get <;> simp

namespace NeutralData

variable (D : NeutralData cls p)

/-- **The finite spanning family of the proof of Lemma 15.24**: one finite list of neutral states of
positive length such that, for every choice of signs, the embedding of every isotypic neutral tensor on a
monotone class sequence of length `n` is a combination of the sorted embeddings of the exponent products
of the list with exponents at most `n`. -/
theorem exists_spanning_generators : ∃ gens : List (Factor C W), (∀ g ∈ gens, g ∈ D.St ∧ 0 < g.len) ∧
    ∀ (ε : C → ZMod 2) (n : ℕ) (col : Fin n → C), Monotone col → ∀ y ∈ D.isoN ε col,
      embed cls p ε n y ∈ Submodule.span ℂ {a | ∃ ks : Fin gens.length → ℕ, (∀ j, ks j ≤ n) ∧
        a = sE cls p ε (expF C W gens (List.ofFn ks))} := by
  classical
  choose Q hQ hQspan using fun ε => D.exists_prodSpan ε
  set gensF : Finset (Factor C W) := Finset.univ.biUnion Q
  refine ⟨gensF.toList, fun g hg => ?_, fun ε n col hmono y hy => ?_⟩
  · rw [Finset.mem_toList, Finset.mem_biUnion] at hg
    obtain ⟨ε, _, hg⟩ := hg
    exact hQ ε g hg
  set gens := gensF.toList
  have hgsupp : ∀ g ∈ gens, g.Supp cls := fun g hg => by
    rw [Finset.mem_toList, Finset.mem_biUnion] at hg
    obtain ⟨ε', _, hg⟩ := hg
    exact D.supp g (hQ ε' g hg).1
  have hgpos : ∀ g ∈ gens, 0 < g.len := fun g hg => by
    rw [Finset.mem_toList, Finset.mem_biUnion] at hg
    obtain ⟨ε', _, hg⟩ := hg
    exact (hQ ε' g hg).2
  -- every product of a list of states of `Q ε` is a multiple of an exponent product of `gens`
  have hstep : prodSpan cls p ε (Q ε : Set (Factor C W)) ≤ Submodule.span ℂ
      {a | ∃ ks : Fin gens.length → ℕ, a = sE cls p ε (expF C W gens (List.ofFn ks))} := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨L, hL, rfl⟩
    set c : Factor C W → ℕ := fun g => L.count g
    have hperm : L.Perm (gens.flatMap fun g => List.replicate (c g) g) := by
      rw [List.perm_iff_count]
      intro a
      rw [List.count_flatMap]
      simp only [Function.comp_def, List.count_replicate, beq_iff_eq]
      rw [Finset.sum_map_toList, Finset.sum_ite_eq']
      split_ifs with ha
      · rfl
      · refine List.count_eq_zero_of_not_mem fun haL => ha ?_
        exact Finset.mem_biUnion.mpr ⟨ε, Finset.mem_univ _, hL a haL⟩
    obtain ⟨c₀, hc₀⟩ := exists_rel_of_perm (ε := ε) hperm fun G hG =>
      ⟨D.supp G (hQ ε G (hL G hG)).1, D.even G (hQ ε G (hL G hG)).1⟩
    have h1 := hc₀.sortEmbed_eq
    have h2 := (rel_expF (p := p) (ε := ε) hgsupp c).sortEmbed_eq
    rw [one_smul] at h2
    refine Submodule.mem_span.mpr fun P hP => ?_
    have : sE cls p ε (nestedF C W L) = c₀ • sE cls p ε (expF C W gens (List.ofFn fun j => c (gens.get j))) := by
      rw [ofFn_get_comp]
      exact h1.trans (by rw [← h2]; rfl)
    rw [this]
    exact P.smul_mem _ (hP ⟨fun j => c (gens.get j), rfl⟩)
  have hy1 := hstep (hQspan ε n col hmono y hy)
  -- keep the exponent products of the right class multidegree
  have hmem := embed_mem_freeGrading (cls := cls) (p := p) (ε := ε) hy.1.1
  have hfix : mproj cls p ε (classCountN col) (embed cls p ε n y) = embed cls p ε n y := by
    rw [mproj_of_mem cls p ε hmem]; simp
  rw [← hfix]
  have hmap := Submodule.mem_map_of_mem (f := mproj cls p ε (classCountN col)) hy1
  rw [Submodule.map_span] at hmap
  refine (Submodule.span_le.mpr ?_) hmap
  rintro _ ⟨a, ⟨ks, rfl⟩, rfl⟩
  have hGs := expF_supp_list gens (List.ofFn ks) hgsupp
  rw [SetLike.mem_coe, mproj_of_mem cls p ε (sE_mem_freeGrading (ε := ε) hGs)]
  split_ifs with hk
  · refine Submodule.subset_span ⟨ks, fun j => ?_, rfl⟩
    have hlen : (expF C W gens (List.ofFn ks)).len = n := by
      rw [← sum_classCountN (expF C W gens (List.ofFn ks)).col, hk, sum_classCountN]
    have h1 := le_len_expF gens ks j
    have h2 := hgpos (gens.get j) (List.get_mem _ _)
    rw [hlen] at h1
    nlinarith
  · exact Submodule.zero_mem _

end NeutralData

end SymPlGH.Algebra.SuperPoly
