module

public import SymPlGH.Hardness.Sorted.CyclesQP

/-!
# (Lemma 27.9): the conjugate mirror

See Section 27: for `Q⁺` the same construction gives the
conjugate mirror of `φ_g`, by uniqueness of the normalized polynomial
roots, and the gluing of `Q` with its conjugate mirror gives the norm
`‖Q‖² = ‖P‖²`.

* `walshFn_mirror`, `mirrorFn_walshFn`: the Walsh transform of the
  conjugate mirror is the conjugate of the reversed transform;
* `Net.Factorization.L_eq`: a normalized factorization is unique;
* `Net.Factorization.mirror`, `prodFn_mirror`: the one-constraint
  factorization of the conjugate mirror, and its product form, the
  conjugate mirror of the product form (`φ_g⁺ = conj ∘ rev φ_g`);
* `NormalFn.mirror`: the conjugate mirror of a normalized constraint is
  normalized;
* `glueNet`, `eval_glue`: the gluing of two constraints leg `k` to leg
  `n - 1 - k`, with value `∑_α B α · B'(α ∘ rev)` at parameters one;
* `norm_eq_prodFn`: from a factorization of the gluing of `A` with its
  conjugate mirror, `∑ |A|² = ∑ |P|²` for the product form `P` (Lemma 27.14).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.Core MvPolynomial
open scoped ComplexConjugate Classical

variable {e : ℕ} {G : Type}

/-- The conjugate mirror of a tensor. -/
def mirrorT (Q : Tensor e) : Tensor e := fun l => conj (Q l.reverse)

/-- The list of a reversed tuple is the reversed list. -/
theorem ofFn_comp_rev' {α : Type} {n : ℕ} (x : Fin n → α) :
    List.ofFn (fun k => x (Fin.rev k)) = (List.ofFn x).reverse := by
  apply List.ext_getElem
  · simp
  · intro m h1 h2
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp [Fin.rev]
    omega

/-- **The Walsh transform of the conjugate mirror.** -/
theorem walshFn_mirror {n : ℕ} (Q : Tensor e) (α : Fin n → Cube e) :
    walshFn n (mirrorT Q) α = conj (walshFn n Q fun k => α (Fin.rev k)) := by
  simp only [walshFn, walshL_ofFn, walsh, mirrorT, map_sum, map_mul, map_prod]
  rw [← (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Cube e))).sum_comp]
  refine Fintype.sum_congr _ _ fun y => ?_
  simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_def, Fin.revPerm_symm,
    Fin.revPerm_apply]
  congr 1
  · rw [← ofFn_comp_rev']
    simp
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
    simp [Fin.revPerm_apply, Fin.rev_rev, PlaneClass.booleanCharacter_conj]

/-- The Walsh transform of the mirror is the conjugate reversed Walsh transform. -/
theorem mirrorFn_walshFn' {n : ℕ} (Q : Tensor e) :
    (fun β : Fin n → Cube e => conj (walshFn n Q fun k => β (Fin.rev k))) = walshFn n (mirrorT Q) := by
  funext β
  rw [walshFn_mirror]

/-! ### Uniqueness of the normalized factorization -/

section Unique

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] {N : Net Lk Cn V}
  {group : Fin e → G}

/-- Keep the parameters of one group, set the others to zero. -/
def keepGroup (g : G) (v : Lk × G) : MvPolynomial (Lk × G) ℂ := if v.2 = g then X v else C 0

/-- Keeping group `g` fixes a polynomial in the variables of `g` only. -/
theorem aeval_keepGroup_self (g : G) (p : MvPolynomial (Lk × G) ℂ)
    (hp : ∀ a h, h ≠ g → degreeOf (a, h) p = 0) : aeval (keepGroup g) p = p := by
  have h1 : aeval (keepGroup g) p = aeval X p := by
    rw [aeval_def, aeval_def]
    refine eval₂Hom_congr' rfl (fun v hv _ => ?_) rfl
    have hv' := (mem_vars_iff_degreeOf_ne_zero).mp hv
    have : v.2 = g := by
      by_contra hne
      exact hv' (hp v.1 v.2 hne)
    simp [keepGroup, this]
  rw [h1, aeval_X_left_apply]

/-- Keeping group `g` sends a polynomial without variables of `g` to its constant. -/
theorem aeval_keepGroup_other (g : G) (p : MvPolynomial (Lk × G) ℂ)
    (hp : ∀ a h, h = g → degreeOf (a, h) p = 0) : aeval (keepGroup g) p = C (constantCoeff p) := by
  rw [aeval_eq_C_of_free (keepGroup g) 0 p fun v hv => ?_, eval_zero]
  have : v.2 ≠ g := fun h => hv (hp v.1 v.2 h)
  simp [keepGroup, this]

/-- Keeping group `g` in the network polynomial gives the power `L_g ^ m_g` of its factor. -/
theorem Net.Factorization.aeval_keepGroup {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F : N.Factorization group A) (g : Net.Grp group) :
    aeval (keepGroup g.1) (N.Z group A) = F.L g ^ mult group g.1 := by
  rw [F.eq, map_prod, Finset.prod_eq_single g]
  · rw [map_pow, aeval_keepGroup_self g.1 _ fun a h hh => F.free g a h hh]
  · intro h _ hhg
    rw [map_pow, aeval_keepGroup_other g.1 _ fun a k hk => F.free h a k (by
      rw [hk]; exact fun e' => hhg (Subtype.ext e'.symm)), F.one, map_one, one_pow]
  · simp

/-- **Normalized roots are unique** (Section 27): two
factorizations of the same network polynomial have the same factors. -/
theorem Net.Factorization.L_eq {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ}
    (F F' : N.Factorization group A) : F.L = F'.L := by
  funext g
  have h := (F.aeval_keepGroup g).symm.trans (F'.aeval_keepGroup g)
  refine eq_of_pow_eq_of_constantCoeff (mult_pos g) h (by rw [F.one, F'.one]) ?_
  rw [F.one]
  exact one_ne_zero

end Unique

/-! ### The factorization of the conjugate mirror -/

section MirrorFactor

variable {group : Fin e → G} {n : ℕ}

/-- Reversal of the legs on the parameters. -/
def revVar (n : ℕ) : Fin n × G → Fin n × G := Prod.map Fin.rev id

/-- Reversing the leg index twice is the identity. -/
theorem revVar_revVar (v : Fin n × G) : revVar n (revVar n v) = v := by
  obtain ⟨a, b⟩ := v
  simp [revVar]

/-- Reversing the leg index is injective. -/
theorem revVar_injective : Function.Injective (revVar (G := G) n) :=
  Function.LeftInverse.injective revVar_revVar

/-- Reversal of the legs and conjugation of the coefficients. -/
def mirrorHom (n : ℕ) : MvPolynomial (Fin n × G) ℂ →+* MvPolynomial (Fin n × G) ℂ :=
  (map (starRingEnd ℂ)).comp (rename (revVar n)).toRingHom

/-- The mirror homomorphism conjugates coefficients and reverses legs. -/
theorem mirrorHom_apply (p : MvPolynomial (Fin n × G) ℂ) :
    mirrorHom n p = map (starRingEnd ℂ) (rename (revVar n) p) := rfl

/-- Reversing legs in an exponent vector reads it at the reversed leg. -/
theorem mapDomain_revVar_apply (d : Fin n × G →₀ ℕ) (k : Fin n) (h : G) :
    d.mapDomain (revVar n) (k, h) = d (Fin.rev k, h) := by
  have : ((k, h) : Fin n × G) = revVar n (Fin.rev k, h) := by simp [revVar]
  rw [this, Finsupp.mapDomain_apply_of_injective revVar_injective]

/-- The degree of the mirror in a variable is the degree in the reversed variable. -/
theorem degreeOf_mirrorHom (p : MvPolynomial (Fin n × G) ℂ) (k : Fin n) (h : G) :
    degreeOf (k, h) (mirrorHom n p) = degreeOf (Fin.rev k, h) p := by
  rw [mirrorHom_apply, degreeOf_def, degrees_map_of_injective _ (starRingEnd ℂ).injective,
    ← degreeOf_def]
  have : ((k, h) : Fin n × G) = revVar n (Fin.rev k, h) := by simp [revVar]
  rw [this, degreeOf_rename_of_injective revVar_injective]

/-- Reversing legs in the degree of a labelling is the degree of the reversed labelling. -/
theorem deg_mapDomain_revVar (η : Fin n → Cube e) :
    (deg group η).mapDomain (revVar n) = deg group fun k => η (Fin.rev k) := by
  ext ⟨k, h⟩
  rw [mapDomain_revVar_apply, deg_apply, deg_apply]

/-- In the one-constraint network, a reversed labelling is admissible exactly when the labelling
    is. -/
theorem varOK_oneNet_rev_iff (η : Fin n → Cube e) :
    (oneNet n).VarOK (fun k => η (Fin.rev k)) ↔ (oneNet n).VarOK η := by
  simp only [Net.VarOK]
  refine forall_congr' fun v => forall_congr' fun i => ?_
  obtain ⟨⟩ := v
  simp only [oneNet_endCount, one_mul]
  rw [Fintype.sum_equiv Fin.revPerm (fun a => if η (Fin.rev a) i then 1 else 0)
    (fun a => if η a i then 1 else 0) (fun a => by simp [Fin.revPerm_apply])]

/-- The conjugate mirror of a function of `n` labels. -/
def mirrorFn (A : (Fin n → Cube e) → ℂ) : (Fin n → Cube e) → ℂ :=
  fun β => conj (A fun k => β (Fin.rev k))

/-- The weight with the mirrored constraint is the conjugate weight of the reversed labelling. -/
theorem wt_oneNet_mirror (A : (Fin n → Cube e) → ℂ) (η : Fin n → Cube e) :
    (oneNet n).wt (fun _ => mirrorFn A) η =
      conj ((oneNet n).wt (fun _ => A) fun k => η (Fin.rev k)) := by
  by_cases h : (oneNet n).VarOK η
  · have h' := (varOK_oneNet_rev_iff η).mpr h
    simp only [Net.wt, h, h', ↓reduceIte, Fintype.prod_unique]
    rfl
  · have h' : ¬ (oneNet n).VarOK (fun k => η (Fin.rev k)) := fun h' =>
      h ((varOK_oneNet_rev_iff η).mp h')
    simp only [Net.wt, h, h', ↓reduceIte, map_zero]

/-- The one-constraint polynomial of the conjugate mirror. -/
theorem oneNet_Z_mirror (A : (Fin n → Cube e) → ℂ) :
    (oneNet n).Z group (fun _ => mirrorFn A) =
      mirrorHom n ((oneNet n).Z group (fun _ => A)) := by
  unfold Net.Z
  rw [map_sum]
  simp only [mirrorHom_apply, rename_monomial, map_monomial, deg_mapDomain_revVar]
  refine Finset.sum_nbij' (fun η k => η (Fin.rev k)) (fun η k => η (Fin.rev k))
    (fun _ _ => by convert Finset.mem_univ _) (fun _ _ => by convert Finset.mem_univ _)
    (fun η _ => by simp [Fin.rev_rev]) (fun η _ => by simp [Fin.rev_rev]) fun η _ => ?_
  simp only [Fin.rev_rev]
  rw [wt_oneNet_mirror]

/-- **The factorization of the conjugate mirror** (Lemma 27.9). -/
def Net.Factorization.mirror {A : (Fin n → Cube e) → ℂ}
    (F₁ : (oneNet n).Factorization group (fun _ => A)) :
    (oneNet n).Factorization group (fun _ => mirrorFn A) where
  L g := mirrorHom n (F₁.L g)
  eq := by
    rw [oneNet_Z_mirror, F₁.eq, map_prod]
    simp only [map_pow]
  one g := by
    rw [mirrorHom_apply, constantCoeff_map, constantCoeff_rename, F₁.one, map_one]
  affine g a := by
    rw [degreeOf_mirrorHom]
    exact F₁.affine g _
  free g a h hh := by
    rw [degreeOf_mirrorHom]
    exact F₁.free g _ h hh

/-- Reversing legs in the exponent vector of a reversed set gives that of the set. -/
theorem eS_map_rev (g : G) (T : Finset (Fin n)) :
    (eS g (T.map Fin.revPerm.toEmbedding)).mapDomain (revVar n) = eS g T := by
  ext ⟨k, h⟩
  rw [mapDomain_revVar_apply, eS_apply, eS_apply]
  simp [Fin.revPerm_apply]

/-- The root polynomial of the mirror is the conjugate root polynomial of the reversed set. -/
theorem phi_mirror {A : (Fin n → Cube e) → ℂ} (F₁ : (oneNet n).Factorization group (fun _ => A))
    (g : Net.Grp group) (T : Finset (Fin n)) :
    phi (A := mirrorFn A) F₁.mirror g T = conj (phi F₁ g (T.map Fin.revPerm.toEmbedding)) := by
  simp only [phi, Net.Factorization.mirror, mirrorHom_apply, coeff_map]
  rw [← eS_map_rev g.1 T, coeff_rename_mapDomain _ revVar_injective]

/-- **The product form of the conjugate mirror** is the conjugate mirror
of the product form. -/
theorem prodFn_mirror {A : (Fin n → Cube e) → ℂ}
    (F₁ : (oneNet n).Factorization group (fun _ => A)) (β : Fin n → Cube e) :
    prodFn (A := mirrorFn A) F₁.mirror β = conj (prodFn F₁ fun k => β (Fin.rev k)) := by
  simp only [prodFn, map_prod, phi_mirror]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  ext k
  simp [Fin.revPerm_apply]

end MirrorFactor

/-! ### The norm from the gluing with the conjugate mirror -/

section Glue

variable {group : Fin e → G} {n : ℕ}

/-- The sum of the labels is invariant under reversal. -/
theorem fsum_rev (α : Fin n → Cube e) : fsum (fun k => α (Fin.rev k)) = fsum α := by
  funext i
  rw [Net.fsum_apply, Net.fsum_apply]
  congr 2
  refine Finset.card_bij' (fun k _ => Fin.rev k) (fun k _ => Fin.rev k) ?_ ?_ ?_ ?_
  · intro k hk
    simpa using hk
  · intro k hk
    simpa [Fin.rev_rev] using hk
  · intro k _
    exact Fin.rev_rev k
  · intro k _
    exact Fin.rev_rev k

/-- Reversing a doubly updated labelling updates the reversed labelling at the reversed legs. -/
theorem update_update_rev (α : Fin n → Cube e) (p q : Fin n) (a b : Cube e) :
    (fun k => Function.update (Function.update α p a) q b (Fin.rev k)) =
      Function.update (Function.update (fun k => α (Fin.rev k)) (Fin.rev p) a) (Fin.rev q) b := by
  funext k
  have e1 : (Fin.rev k = q) ↔ (k = Fin.rev q) :=
    ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  have e2 : (Fin.rev k = p) ↔ (k = Fin.rev p) :=
    ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp only [Function.update_apply, e1, e2]

/-- **The conjugate mirror of a normalized constraint is normalized.** -/
theorem NormalFn.mirror {A : (Fin n → Cube e) → ℂ} (hA : NormalFn group n A) :
    NormalFn group n (mirrorFn A) := by
  refine ⟨fun α hα => ?_, ?_, fun p q hpq α hα => ?_⟩
  · rw [mirrorFn, ne_eq, map_eq_zero, ← ne_eq, hA.even _ fun k => hα _, fsum_rev]
  · simp [mirrorFn, hA.one]
  · obtain ⟨κ, w, hκ, hw, hval⟩ := hA.two (Fin.rev p) (Fin.rev q)
      (fun h => hpq (Fin.rev_injective h)) (fun k => α (Fin.rev k)) fun k => hα _
    refine ⟨conj κ, fun g β => conj (w g β), by simpa using hκ, fun i β => by simpa using hw i β,
      fun a b => ?_⟩
    rw [mirrorFn, update_update_rev, hval, fsum_rev]
    simp only [Fin.rev_rev]
    split_ifs <;> simp [map_prod]

/-- **The gluing network** of a constraint with its conjugate mirror:
the leg `k` of the first constraint and the leg `n - 1 - k` of the second
meet at the variable `k`. -/
def glueNet (n : ℕ) : Net (Fin n ⊕ Fin n) Bool (Fin n) where
  ar _ := n
  leg c k := cond c (.inr k) (.inl k)
  leg_inj c := by
    cases c
    · exact Sum.inl_injective
    · exact Sum.inr_injective
  src a := .inl (Sum.isRight a)
  tgt a := Sum.elim id Fin.rev a
  src_leg c k := by cases c <;> rfl
  leg_of_src a c h := by
    cases a with
    | inl k =>
      refine ⟨k, ?_⟩
      have : c = false := by simpa using h.symm
      subst this
      rfl
    | inr k =>
      refine ⟨k, ?_⟩
      have : c = true := by simpa using h.symm
      subst this
      rfl

/-- The two constraints of the gluing network. -/
def glueFn (B B' : (Fin n → Cube e) → ℂ) : (c : Bool) → (Fin ((glueNet n).ar c) → Cube e) → ℂ :=
  fun c => cond c B' B

/-- The network polynomial at all ones is the sum of the weights. -/
theorem eval_one_Z {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V] (N : Net Lk Cn V)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ) :
    eval (fun _ => 1) (N.Z group A) = ∑ η, N.wt A η := by
  unfold Net.Z
  rw [map_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [eval_monomial]
  simp

/-- A labelling of the glued network is admissible exactly when the two halves agree up to
    reversal. -/
theorem glueNet_varOK_iff (η : Fin n ⊕ Fin n → Cube e) :
    (glueNet n).VarOK η ↔ ∀ k, η (.inr (Fin.rev k)) = η (.inl k) := by
  have hcount : ∀ (v : Fin n) (i : Fin e), (∑ a, (glueNet n).endCount v a * (if η a i then 1 else 0)) =
      (if η (.inl v) i then 1 else 0) + (if η (.inr (Fin.rev v)) i then 1 else 0) := by
    intro v i
    rw [Fintype.sum_sum_type]
    simp only [Net.endCount, glueNet, Sum.elim_inl, Sum.elim_inr, id, reduceCtorEq, ↓reduceIte,
      zero_add]
    congr 1
    · rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · rw [Finset.sum_eq_single (Fin.rev v) (fun b _ hb => by
        have : Fin.rev b ≠ v := fun h => hb (by rw [← h, Fin.rev_rev])
        simp [this]) (by simp)]
      simp
  simp only [Net.VarOK, hcount]
  constructor
  · intro h k
    funext i
    have := h k i
    cases h1 : η (.inl k) i <;> cases h2 : η (.inr (Fin.rev k)) i <;> simp_all
  · intro h v i
    rw [h v]
    by_cases h1 : η (.inl v) i = true <;> simp [h1]

/-- **The value of the gluing network** at all link parameters one. -/
theorem eval_glue (B B' : (Fin n → Cube e) → ℂ) :
    eval (fun _ => 1) ((glueNet n).Z group (glueFn B B')) =
      ∑ α : Fin n → Cube e, B α * B' fun k => α (Fin.rev k) := by
  rw [eval_one_Z]
  have hwt : ∀ η : Fin n ⊕ Fin n → Cube e, (glueNet n).wt (glueFn B B') η =
      if (∀ k, η (.inr (Fin.rev k)) = η (.inl k)) then
        B (fun k => η (.inl k)) * B' (fun k => η (.inr k)) else 0 := by
    intro η
    simp only [Net.wt, glueNet_varOK_iff, Fintype.prod_bool]
    split_ifs
    · rw [mul_comm]
      rfl
    · rfl
  simp only [hwt]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_nbij' (fun η k => η (.inl k)) (fun α => Sum.elim α fun k => α (Fin.rev k))
    (fun _ _ => by convert Finset.mem_univ _) (fun α _ => ?_) (fun η hη => ?_) (fun α _ => ?_)
    (fun η hη => ?_)
  · rw [Finset.mem_filter]
    exact ⟨by convert Finset.mem_univ _, fun k => by simp [Fin.rev_rev]⟩
  · have h := (Finset.mem_filter.mp hη).2
    funext a
    cases a with
    | inl k => rfl
    | inr j =>
      have := h (Fin.rev j)
      rw [Fin.rev_rev] at this
      simp [this]
  · rfl
  · have h := (Finset.mem_filter.mp hη).2
    congr 1
    refine congrArg B' (funext fun k => ?_)
    have := h (Fin.rev k)
    rw [Fin.rev_rev] at this
    exact this

/-- **(Lemma 27.14), the norm.** If the gluing of a normalized constraint
with its conjugate mirror factorizes, its norm is the norm of its
product form. -/
theorem norm_eq_prodFn {A : (Fin n → Cube e) → ℂ} (hA : NormalFn group n A)
    (F₁ : (oneNet n).Factorization group (fun _ => A))
    (F : (glueNet n).Factorization group (glueFn A (mirrorFn A))) :
    ∑ α, A α * conj (A α) = ∑ α, prodFn F₁ α * conj (prodFn F₁ α) := by
  have hA2 : ∀ c, NormalFn group ((glueNet n).ar c) (glueFn A (mirrorFn A) c) := by
    intro c
    cases c
    · exact hA
    · exact hA.mirror
  let F₂ : ∀ c, (oneNet ((glueNet n).ar c)).Factorization group
      (fun _ => glueFn A (mirrorFn A) c) := fun c => by
    cases c
    · exact F₁
    · exact F₁.mirror
  have h := congrArg (eval fun _ => 1) (F.Z_eq_prodFn hA2 F₂)
  have hP : (fun c => prodFn (F₂ c)) = glueFn (prodFn F₁) (mirrorFn (prodFn F₁)) := by
    funext c
    cases c
    · rfl
    · funext β
      exact prodFn_mirror F₁ β
  rw [hP, eval_glue, eval_glue] at h
  simpa [mirrorFn, Fin.rev_rev] using h

/-- The Walsh transform commutes with the conjugate mirror. -/
theorem mirrorFn_walshFn (Q : Tensor e) : mirrorFn (walshFn n Q) = walshFn n (mirrorT Q) :=
  mirrorFn_walshFn' Q

end Glue

end SymPlGH.Hardness.Sorted.Cycles
