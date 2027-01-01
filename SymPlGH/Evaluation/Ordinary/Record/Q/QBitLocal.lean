module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RecordLabels
public import SymPlGH.Evaluation.Ordinary.Record.Q.QBitSplit

/-!
# The bit split of the labelled evaluation of a type Q record

For each of the constantly many exterior choices the region labels are propagated, at the blocks of type Q
(Lemma 17.27). The labelled evaluation of a closed expression at an exterior label is the value of the expression
with every atom at its local matrix (`value_eq_lvalB_local`). When every local matrix is a sum over the twist of
Kronecker products of a matrix part and a bit part, that value expands over the twist at every occurrence
(`value_eq_sum_occ`), splits at every choice into the value of the matrix parts times the value of the bit parts
(`valueT_kron`), collapses to one twist per closed path and factors over the paths (`lvalB_qsplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators Kronecker

variable {n : ℕ} {A : Type} {inp out : A → List (Fin n)}

/-- **The atom occurrences of an expression.** -/
def POcc : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Type
  | _, _, .atom _ => Unit
  | _, _, .id _ => Empty
  | _, _, .comp f g => POcc f ⊕ POcc g
  | _, _, .tensor f g => POcc f ⊕ POcc g

/-- The occurrences are finite. -/
@[instance_reducible]
def pOccFintype : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), Fintype (POcc e)
  | _, _, .atom _ => inferInstanceAs (Fintype Unit)
  | _, _, .id _ => inferInstanceAs (Fintype Empty)
  | _, _, .comp f g => @instFintypeSum _ _ (pOccFintype f) (pOccFintype g)
  | _, _, .tensor f g => @instFintypeSum _ _ (pOccFintype f) (pOccFintype g)

instance {u v : List (Fin n)} (e : PExpr A inp out u v) : Fintype (POcc e) := pOccFintype e

/-- The occurrences have decidable equality. -/
@[instance_reducible]
def pOccDecEq : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), DecidableEq (POcc e)
  | _, _, .atom _ => inferInstanceAs (DecidableEq Unit)
  | _, _, .id _ => inferInstanceAs (DecidableEq Empty)
  | _, _, .comp f g => @instDecidableEqSum _ _ (pOccDecEq f) (pOccDecEq g)
  | _, _, .tensor f g => @instDecidableEqSum _ _ (pOccDecEq f) (pOccDecEq g)

instance {u v : List (Fin n)} (e : PExpr A inp out u v) : DecidableEq (POcc e) := pOccDecEq e

variable {K : Type} [CommRing K]

/-- **The value with a twist at every occurrence**: the atom at an occurrence is its matrix at the twist of the
occurrence. -/
def PExpr.valueT (dim : Fin n → ℕ) (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), (POcc e → Fin 2) → Matrix (WordIdx dim v) (WordIdx dim u) K
  | _, _, .atom a, τ => M a (τ ())
  | _, _, .id _, _ => 1
  | _, _, .comp f g, τ => PExpr.valueT dim M g (τ ∘ Sum.inr) * PExpr.valueT dim M f (τ ∘ Sum.inl)
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, τ =>
      (PExpr.valueT dim M f (τ ∘ Sum.inl) ⊗ₖ PExpr.valueT dim M g (τ ∘ Sum.inr)).submatrix (appendEquiv dim v v')
        (appendEquiv dim u u')

/-- **Expanding a sum at every atom** (multilinearity): when every atom is the sum of its matrices at the two
twists, the value is the sum over the twists at all occurrences. -/
theorem value_eq_sum_occ (dim : Fin n → ℕ) (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v),
      PExpr.value dim (fun a => ∑ τ, M a τ) e = ∑ τ : POcc e → Fin 2, PExpr.valueT dim M e τ
  | _, _, .atom a => by
    simp only [PExpr.value, PExpr.valueT]
    exact (Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)).symm _ _ fun _ => rfl)
  | _, _, .id _ => by
    change _ = ∑ _τ : Empty → Fin 2, _
    simp [PExpr.value, PExpr.valueT]
  | _, _, .comp f g => by
    change PExpr.value dim _ g * PExpr.value dim _ f =
      ∑ τ : POcc f ⊕ POcc g → Fin 2, PExpr.valueT dim M g (τ ∘ Sum.inr) * PExpr.valueT dim M f (τ ∘ Sum.inl)
    rw [value_eq_sum_occ dim M f, value_eq_sum_occ dim M g, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    calc _ = ∑ p : (POcc f → Fin 2) × (POcc g → Fin 2), PExpr.valueT dim M g p.2 * PExpr.valueT dim M f p.1 := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
      _ = _ := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm _ _ fun ⟨p₁, p₂⟩ => rfl
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g => by
    change (PExpr.value dim _ f ⊗ₖ PExpr.value dim _ g).submatrix (appendEquiv dim v v') (appendEquiv dim u u') =
      ∑ τ : POcc f ⊕ POcc g → Fin 2, (PExpr.valueT dim M f (τ ∘ Sum.inl) ⊗ₖ
        PExpr.valueT dim M g (τ ∘ Sum.inr)).submatrix (appendEquiv dim v v') (appendEquiv dim u u')
    rw [value_eq_sum_occ dim M f, value_eq_sum_occ dim M g]
    calc _ = ∑ p : (POcc f → Fin 2) × (POcc g → Fin 2),
          (PExpr.valueT dim M f p.1 ⊗ₖ PExpr.valueT dim M g p.2).submatrix (appendEquiv dim v v')
            (appendEquiv dim u u') := by
            ext i j
            simp only [submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum,
              Fintype.sum_prod_type]
      _ = _ := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm _ _ fun ⟨p₁, p₂⟩ => rfl

variable {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))

/-- **The bit split at a twist of every occurrence**: when the atom at each twist is the Kronecker product of its
matrix part and its bit part, so is the value at a twist of every occurrence. -/
theorem valueT_kron (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (M₀ : ∀ a, Fin 2 → Matrix (WordIdx dim₀ (out a)) (WordIdx dim₀ (inp a)) K)
    (Bt : ∀ a, Fin 2 → Matrix (WordIdx μ (out a)) (WordIdx μ (inp a)) K)
    (hmat : ∀ a τ, M a τ = krW sp (M₀ a τ) (Bt a τ)) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (τ : POcc e → Fin 2),
      PExpr.valueT dim M e τ = krW sp (PExpr.valueT dim₀ M₀ e τ) (PExpr.valueT μ Bt e τ)
  | _, _, .atom a, τ => by simp only [PExpr.valueT, hmat]
  | _, _, .id w, _ => by simp only [PExpr.valueT, krW_one]
  | _, _, .comp f g, τ => by
    simp only [PExpr.valueT, valueT_kron M M₀ Bt hmat f, valueT_kron M M₀ Bt hmat g, krW_mul]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, τ => by
    ext i j
    simp only [PExpr.valueT, valueT_kron M M₀ Bt hmat f, valueT_kron M M₀ Bt hmat g, krW_apply, submatrix_apply,
      kroneckerMap_apply]
    have hi := splitW_append sp v v' i
    have hj := splitW_append sp u u' j
    simp only [Prod.mk.injEq] at hi hj
    rw [hi.1, hi.2, hj.1, hj.2]
    ring

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {P : Type} [Fintype P] [DecidableEq P]

section Retag

variable {Wc : Type}

/-- **An expression with a code at every occurrence**: the atom at an occurrence becomes the pair of the atom and the
code of the occurrence. -/
def PExpr.retag : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), (POcc e → Wc) →
    PExpr (A × Wc) (fun aw => inp aw.1) (fun aw => out aw.1) u v
  | _, _, .atom a, f => .atom (a, f ())
  | _, _, .id w, _ => .id w
  | _, _, .comp f g, h => .comp (PExpr.retag f (h ∘ Sum.inl)) (PExpr.retag g (h ∘ Sum.inr))
  | _, _, .tensor f g, h => .tensor (PExpr.retag f (h ∘ Sum.inl)) (PExpr.retag g (h ∘ Sum.inr))

/-- **Weights at the codes of the occurrences** (Lemma 17.27, Clifford summands): when the atom with code `w` is the
sum over the twist of its matrix at the twist weighted by `g w`, the value of the coded expression is the sum over the
twists at all occurrences of the product of the weights times the value at those twists. -/
theorem value_retag (dim : Fin n → ℕ) (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K)
    (g : Wc → Fin 2 → K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (f : POcc e → Wc),
      PExpr.value dim (fun aw => ∑ τ, g aw.2 τ • M aw.1 τ) (PExpr.retag e f) =
        ∑ τ : POcc e → Fin 2, (∏ o, g (f o) (τ o)) • PExpr.valueT dim M e τ
  | _, _, .atom a, f => by
    change ∑ τ, g (f ()) τ • M a τ = ∑ τ : Unit → Fin 2, (∏ o : Unit, g (f o) (τ o)) • M a (τ ())
    exact Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)).symm _ _ fun _ => by simp
  | _, _, .id w, f => by
    change (1 : Matrix (WordIdx dim w) (WordIdx dim w) K) =
      ∑ τ : Empty → Fin 2, (∏ o : Empty, g (f o) (τ o)) • (1 : Matrix (WordIdx dim w) (WordIdx dim w) K)
    simp
  | _, _, .comp f g', h => by
    revert h
    show ∀ h : POcc f ⊕ POcc g' → Wc,
      PExpr.value dim (fun aw => ∑ τ, g aw.2 τ • M aw.1 τ) (PExpr.retag g' (h ∘ Sum.inr)) *
          PExpr.value dim (fun aw => ∑ τ, g aw.2 τ • M aw.1 τ) (PExpr.retag f (h ∘ Sum.inl)) =
        ∑ τ : POcc f ⊕ POcc g' → Fin 2, (∏ o, g (h o) (τ o)) •
          (PExpr.valueT dim M g' (τ ∘ Sum.inr) * PExpr.valueT dim M f (τ ∘ Sum.inl))
    intro h
    rw [value_retag dim M g f, value_retag dim M g g', Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    rw [← (Equiv.sumArrowEquivProdArrow (POcc f) (POcc g') (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Fintype.prod_sum_type, mul_comm]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
      Function.comp_def]
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g', h => by
    revert h
    show ∀ h : POcc f ⊕ POcc g' → Wc,
      (PExpr.value dim (fun aw => ∑ τ, g aw.2 τ • M aw.1 τ) (PExpr.retag f (h ∘ Sum.inl)) ⊗ₖ
        PExpr.value dim (fun aw => ∑ τ, g aw.2 τ • M aw.1 τ) (PExpr.retag g' (h ∘ Sum.inr))).submatrix
          (appendEquiv dim v v') (appendEquiv dim u u') =
      ∑ τ : POcc f ⊕ POcc g' → Fin 2, (∏ o, g (h o) (τ o)) • (PExpr.valueT dim M f (τ ∘ Sum.inl) ⊗ₖ
        PExpr.valueT dim M g' (τ ∘ Sum.inr)).submatrix (appendEquiv dim v v') (appendEquiv dim u u')
    intro h
    rw [value_retag dim M g f, value_retag dim M g g']
    ext i j
    simp only [submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul_sum]
    rw [← (Equiv.sumArrowEquivProdArrow (POcc f) (POcc g') (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
      Function.comp_def]
    ring

end Retag

section Weighted

variable {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x)) {Wc P : Type}
  [Fintype P] [DecidableEq P]

end Weighted

section PWires

/-- **The wires of an expression**: one coordinate of the middle word of every composition. -/
def PWires (dim : Fin n → ℕ) : ∀ {u v : List (Fin n)}, PExpr A inp out u v → Type
  | _, _, .atom _ => Unit
  | _, _, .id _ => Unit
  | _, _, .comp (v := v) f g => PWires dim f × WordIdx dim v × PWires dim g
  | _, _, .tensor f g => PWires dim f × PWires dim g

/-- The wires are finite. -/
@[instance_reducible]
def pWiresFintype (dim : Fin n → ℕ) : ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), Fintype (PWires dim e)
  | _, _, .atom _ => inferInstanceAs (Fintype Unit)
  | _, _, .id _ => inferInstanceAs (Fintype Unit)
  | _, _, .comp f g => @instFintypeProd _ _ (pWiresFintype dim f) (@instFintypeProd _ _ _ (pWiresFintype dim g))
  | _, _, .tensor f g => @instFintypeProd _ _ (pWiresFintype dim f) (pWiresFintype dim g)

instance (dim : Fin n → ℕ) {u v : List (Fin n)} (e : PExpr A inp out u v) : Fintype (PWires dim e) :=
  pWiresFintype dim e

/-- **The weight of a wire assignment at a twist of every occurrence.** -/
def PExpr.wireWtT (dim : Fin n → ℕ) (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v), (POcc e → Fin 2) → PWires dim e → WordIdx dim v →
      WordIdx dim u → K
  | _, _, .atom a, τ, _, o, i => M a (τ ()) o i
  | _, _, .id _, _, _, o, i => if o = i then 1 else 0
  | _, _, .comp f g, τ, x, o, i =>
      PExpr.wireWtT dim M g (τ ∘ Sum.inr) x.2.2 o x.2.1 * PExpr.wireWtT dim M f (τ ∘ Sum.inl) x.1 x.2.1 i
  | _, _, .tensor (u := u) (v := v) (u' := u') (v' := v') f g, τ, x, o, i =>
      PExpr.wireWtT dim M f (τ ∘ Sum.inl) x.1 (appendEquiv dim v v' o).1 (appendEquiv dim u u' i).1 *
        PExpr.wireWtT dim M g (τ ∘ Sum.inr) x.2 (appendEquiv dim v v' o).2 (appendEquiv dim u u' i).2

/-- **The value at a twist is the sum of the weights of the wire assignments.** -/
theorem valueT_eq_sum_wireWtT (dim : Fin n → ℕ)
    (M : ∀ a, Fin 2 → Matrix (WordIdx dim (out a)) (WordIdx dim (inp a)) K) :
    ∀ {u v : List (Fin n)} (e : PExpr A inp out u v) (τ : POcc e → Fin 2) (o : WordIdx dim v) (i : WordIdx dim u),
      PExpr.valueT dim M e τ o i = ∑ x : PWires dim e, PExpr.wireWtT dim M e τ x o i
  | _, _, .atom a, τ, o, i => by
    change _ = ∑ _x : Unit, _
    simp [PExpr.valueT, PExpr.wireWtT]
  | _, _, .id _, _, o, i => by
    change _ = ∑ _x : Unit, _
    simp [PExpr.valueT, PExpr.wireWtT, Matrix.one_apply]
  | _, _, .comp (v := v) f g, τ, o, i => by
    rw [PExpr.valueT, Matrix.mul_apply]
    simp only [valueT_eq_sum_wireWtT dim M f, valueT_eq_sum_wireWtT dim M g, Finset.sum_mul, Finset.mul_sum]
    change _ = ∑ x : PWires dim f × WordIdx dim v × PWires dim g, _
    simp only [Fintype.sum_prod_type, PExpr.wireWtT]
    rw [Finset.sum_comm]
  | _, _, .tensor f g, τ, o, i => by
    simp only [PExpr.valueT, submatrix_apply, kroneckerMap_apply, valueT_eq_sum_wireWtT dim M f,
      valueT_eq_sum_wireWtT dim M g, Finset.sum_mul_sum]
    change _ = ∑ x : PWires dim f × PWires dim g, _
    rw [Fintype.sum_prod_type]
    rfl

variable {P : Type} [Fintype P] [DecidableEq P]

end PWires

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
