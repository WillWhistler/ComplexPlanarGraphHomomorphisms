module

public import SymPlGH.Paper.Section14PlusRotDenC
public import SymPlGH.Paper.Section14PlusPartialDenInterchange

/-!
# The summed term at the unit with its words (proof of Lemma 14.36, with Lemma 14.43)

For the data of the summed terms with lifts, `PTData.denS ρ e c` is the summed term at the unit of an expression `e`
at the lift `ρ` and the codes `c`, with the words of `e` (a matrix with its words, `DenMat`). Expressions with equal
words as lists (not as types) are compared through it. The rules, the codes of a node written `nodeCodes a c₁ c₂`:

* `denS_castSource`, `denS_castTarget`: a retyped word does not change it;
* `denS_comp_congr`, `denS_tensor_congr`: a composite and a tensor product depend on their arms through it, the first
  arm of a tensor product at the left lift past the output word of the second;
* `den_comp_assoc`, `denS_tensor_assoc`: the associativity of composites and of tensor products, the codes kept in
  their order;
* `den_comp_id_right`, `den_comp_id_left`, `denS_tensor_nil_right`, `denS_tensor_nil_left`: the unit laws;
* `denS_free_congr`: parts with no prescribed code, equal words and equal values agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

/-! ## Reindexing along an equality of words -/

section Cast

variable {n : ℕ} (dim : Fin n → ℕ)

/-- The index of an equal word, by the cast. -/
theorem wordIdx_cons_cast (a : Fin n) {w₁ w₂ : List (Fin n)} (h : w₁ = w₂) (ia : Fin (dim a)) (x : WordIdx dim w₁) :
    (cast (congrArg (WordIdx dim) (congrArg (a :: ·) h)) ((ia, x) : WordIdx dim (a :: w₁)) : WordIdx dim (a :: w₂)) =
      (ia, cast (congrArg (WordIdx dim) h) x) := by
  subst h
  rfl

/-- **The reassociation of the indices of a threefold word is the cast** along `(u ++ u') ++ u'' = u ++ (u' ++ u'')`. -/
theorem assocIdx_eq_cast : ∀ (u u' u'' : List (Fin n)) (x : WordIdx dim ((u ++ u') ++ u'')),
    assocIdx dim u u' u'' x = cast (congrArg (WordIdx dim) (List.append_assoc u u' u'')) x
  | [], u', u'', x => by
      rw [cast_eq]
      simp [assocIdx, appendEquiv]
  | a :: u, u', u'', (ia, x) => by
      have e := assocIdx_eq_cast u u' u'' x
      rw [wordIdx_cons_cast dim a (List.append_assoc u u' u'') ia x, ← e]
      simp [assocIdx, appendEquiv]

/-- **Reading the indices of `u ++ []` as those of `u` is the cast.** -/
theorem appendNilEquiv_eq_cast : ∀ (u : List (Fin n)) (x : WordIdx dim (u ++ [])),
    appendNilEquiv dim u x = cast (congrArg (WordIdx dim) (List.append_nil u)) x
  | [], x => by
      rw [cast_eq]
      rfl
  | a :: u, (ia, x) => by
      have e := appendNilEquiv_eq_cast u x
      rw [wordIdx_cons_cast dim a (List.append_nil u) ia x, ← e]
      simp [appendNilEquiv, appendEquiv]

/-- **Reading the indices of `[] ++ u` as those of `u` is the identity.** -/
theorem nilAppendEquiv_apply (u : List (Fin n)) (x : WordIdx dim ([] ++ u)) : nilAppendEquiv dim u x = x := rfl

variable {K Λ : Type}

/-- **A matrix reindexed by casts of its words is the same matrix** with its words. -/
theorem heq_submatrix_equiv_cast {u₁ u₂ v₁ v₂ : List (Fin n)} (hv : v₁ = v₂) (hu : u₁ = u₂)
    (ev : WordIdx dim v₁ ≃ WordIdx dim v₂) (eu : WordIdx dim u₁ ≃ WordIdx dim u₂)
    (hev : ∀ x, ev x = cast (congrArg (WordIdx dim) hv) x) (heu : ∀ x, eu x = cast (congrArg (WordIdx dim) hu) x)
    (M : Matrix (Λ × WordIdx dim v₂) (Λ × WordIdx dim u₂) K) :
    HEq (M.submatrix (Equiv.prodCongr (Equiv.refl Λ) ev) (Equiv.prodCongr (Equiv.refl Λ) eu)) M := by
  subst hv hu
  have h₁ : ⇑ev = id := funext fun x => (hev x).trans (cast_eq _ x)
  have h₂ : ⇑eu = id := funext fun x => (heu x).trans (cast_eq _ x)
  apply heq_of_eq
  ext p q
  simp [h₁, h₂]

end Cast

/-! ## The summed term at the unit with its words -/

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-- **The summed term at the unit with its words**: that of `e` at the lift `ρ` and the codes `c`. -/
def PTData.denS (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) : DenMat Dt :=
  ⟨u, v, Dt.den ρ e c⟩

/-- Matrices with their words agree when the words agree and the matrices agree up to the words. -/
theorem denMat_ext {u v u' v' : List (Fin n)}
    {m : Matrix (Dt.R.Reg × WordIdx Dt.dim v) (Dt.R.Reg × WordIdx Dt.dim u) Dt.L.K}
    {m' : Matrix (Dt.R.Reg × WordIdx Dt.dim v') (Dt.R.Reg × WordIdx Dt.dim u') Dt.L.K}
    (hu : u = u') (hv : v = v') (h : HEq m m') : (⟨u, v, m⟩ : DenMat Dt) = ⟨u', v', m'⟩ := by
  subst hu hv
  cases h
  rfl

/-- **Two expressions between the same words agree with their words** exactly when their summed terms agree. -/
theorem denS_eq_iff (ρ ρ' : Dt.H) {u v : List (Fin n)} (e e' : Expr S u v) (c c' : ℕ → Option (Fin d)) :
    Dt.denS ρ e c = Dt.denS ρ' e' c' ↔ Dt.den ρ e c = Dt.den ρ' e' c' := by
  constructor
  · intro h
    exact eq_of_heq (denMat_eq Dt h).2.2
  · intro h
    unfold PTData.denS
    rw [h]

/-- The words and the summed terms of an equality of summed terms with their words. -/
theorem denS_eq_parts {ρ ρ' : Dt.H} {u v u' v' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'}
    {c c' : ℕ → Option (Fin d)} (h : Dt.denS ρ e c = Dt.denS ρ' e' c') :
    u = u' ∧ v = v' ∧ HEq (Dt.den ρ e c) (Dt.den ρ' e' c') :=
  denMat_eq Dt h

/-- **A retyped source does not change the summed term with its words.** -/
theorem denS_castSource (ρ : Dt.H) {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    Dt.denS ρ (castSource h e) c = Dt.denS ρ e c := by
  subst h
  rfl

/-- **A retyped target does not change the summed term with its words.** -/
theorem denS_castTarget (ρ : Dt.H) {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    Dt.denS ρ (castTarget h e) c = Dt.denS ρ e c := by
  subst h
  rfl

/-! ## The rules of the summed term at the unit for the data -/

theorem PTData.den_comp (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    Dt.den ρ (Expr.comp f g) c = Dt.den ρ g (cArmR f c) * Dt.den ρ f (cArmL f c) :=
  partDen_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g c h0

theorem PTData.den_tensor (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (c : ℕ → Option (Fin d)) (h0 : c 0 = none) :
    Dt.den ρ (Expr.tensor f g) c =
      (denTensor (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ u' ρ)))
          (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ v' ρ)))
          (Dt.den (leftLift Dt.σ v' ρ) f (cArmL f c)) (Dt.den ρ g (cArmR f c))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim u u')) :=
  partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g c h0

theorem PTData.den_free (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) :
    Dt.den ρ e noCodes =
      conjugate (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u ρ)) (wordPassageAt Dt.σ Dt.P v (leftLift Dt.σ v ρ))
        (Expr.value Dt.dim Dt.mat e) :=
  partDen_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ e

theorem PTData.den_free_one (ρ : Dt.H) {v : List (Fin n)} {g : Expr S v v} (hg : Expr.value Dt.dim Dt.mat g = 1) :
    Dt.den ρ g noCodes = 1 :=
  partDen_free_one Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ hg

theorem PTData.den_id (ρ : Dt.H) (w : List (Fin n)) : Dt.den ρ (Expr.id (S := S) w) noCodes = 1 :=
  Dt.den_free_one ρ (g := Expr.id w) rfl

/-! ## Codes -/

/-- The codes of the first arm of a node are read only below its arity. -/
theorem nodeCodes_cutCodes (a : ℕ) (c₁ c₂ : ℕ → Option (Fin d)) :
    nodeCodes a (cutCodes a c₁) c₂ = nodeCodes a c₁ c₂ := by
  funext j
  rcases j with _ | j
  · rfl
  · show (if j < a then cutCodes a c₁ j else c₂ (j - a)) = if j < a then c₁ j else c₂ (j - a)
    split_ifs with h
    · simp [cutCodes, h]
    · rfl

theorem cutCodes_cutCodes (a : ℕ) (c : ℕ → Option (Fin d)) : cutCodes a (cutCodes a c) = cutCodes a c := by
  funext j
  by_cases h : j < a <;> simp [cutCodes, h]

/-- Codes vanishing from `a` on are not changed by the cut at `a`. -/
theorem cutCodes_of_ge {a : ℕ} {c : ℕ → Option (Fin d)} (h : ∀ j, a ≤ j → c j = none) : cutCodes a c = c := by
  funext j
  by_cases hj : j < a
  · simp [cutCodes, hj]
  · simp [cutCodes, hj, h j (by omega)]

/-! ## Congruence -/

/-- **A composite depends on its arms through their summed terms with their words**, the first arm at its codes cut
off at its arity. -/
theorem denS_comp_congr (ρ : Dt.H) {u v w u' v' w' : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (f' : Expr S u' v') (g' : Expr S v' w') (cf cg cf' cg' : ℕ → Option (Fin d))
    (hf : Dt.denS ρ f (cutCodes (Expr.arity f) cf) = Dt.denS ρ f' (cutCodes (Expr.arity f') cf'))
    (hg : Dt.denS ρ g cg = Dt.denS ρ g' cg') :
    Dt.denS ρ (Expr.comp f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.denS ρ (Expr.comp f' g') (nodeCodes (Expr.arity f') cf' cg') := by
  obtain ⟨rfl, rfl, hf⟩ := denMat_eq Dt hf
  obtain ⟨-, rfl, hg⟩ := denMat_eq Dt hg
  unfold PTData.denS
  rw [Dt.den_comp ρ f g _ rfl, Dt.den_comp ρ f' g' _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cArmL_nodeCodes f' rfl, cArmR_nodeCodes f' rfl, eq_of_heq hf, eq_of_heq hg]

/-- **A tensor product depends on its arms through their summed terms with their words**: the second arm at the lift,
the first at the left lift past the output word of the second, at its codes cut off at its arity. -/
theorem denS_tensor_congr (ρ : Dt.H) {u v u₂ v₂ u' v' u₂' v₂' : List (Fin n)} (f : Expr S u v) (g : Expr S u₂ v₂)
    (f' : Expr S u' v') (g' : Expr S u₂' v₂') (cf cg cf' cg' : ℕ → Option (Fin d))
    (hf : Dt.denS (leftLift Dt.σ v₂ ρ) f (cutCodes (Expr.arity f) cf) =
      Dt.denS (leftLift Dt.σ v₂ ρ) f' (cutCodes (Expr.arity f') cf'))
    (hg : Dt.denS ρ g cg = Dt.denS ρ g' cg') :
    Dt.denS ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      Dt.denS ρ (Expr.tensor f' g') (nodeCodes (Expr.arity f') cf' cg') := by
  obtain ⟨rfl, rfl, hf⟩ := denMat_eq Dt hf
  obtain ⟨rfl, rfl, hg⟩ := denMat_eq Dt hg
  unfold PTData.denS
  rw [Dt.den_tensor ρ f g _ rfl, Dt.den_tensor ρ f' g' _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    cArmL_nodeCodes f' rfl, cArmR_nodeCodes f' rfl, eq_of_heq hf, eq_of_heq hg]

/-- **Parts with no prescribed code, equal words and equal values agree** with their words. -/
theorem denS_free_congr (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (hu : u = u')
    (hv : v = v') (h : HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')) :
    Dt.denS ρ e noCodes = Dt.denS ρ e' noCodes := by
  subst hu hv
  unfold PTData.denS
  rw [Dt.den_free, Dt.den_free, eq_of_heq h]

/-! ## Associativity -/

/-- **Associativity of composites**, the codes kept in their order. -/
theorem den_comp_assoc (ρ : Dt.H) {u v w x : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (h : Expr S w x)
    (cf cg ch : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.comp (Expr.comp f g) h) (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) cf cg) ch) =
      Dt.den ρ (Expr.comp f (Expr.comp g h)) (nodeCodes (Expr.arity f) cf (nodeCodes (Expr.arity g) cg ch)) := by
  rw [Dt.den_comp ρ _ h _ rfl, cArmL_nodeCodes (Expr.comp f g) rfl, cArmR_nodeCodes (Expr.comp f g) rfl,
    Dt.den_comp ρ f g _ (cutCodes_nodeCodes_zero _ _ _ _),
    cArmL_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    cArmR_cutCodes_nodeCodes f (a := Expr.arity f) (N := Expr.arity (Expr.comp f g)) (Expr.arity g) rfl rfl,
    Dt.den_comp ρ f (Expr.comp g h) _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl,
    Dt.den_comp ρ g h _ rfl, cArmL_nodeCodes g rfl, cArmR_nodeCodes g rfl, Matrix.mul_assoc]

/-- **Associativity of tensor products** with their words, the codes kept in their order. -/
theorem denS_tensor_assoc (ρ : Dt.H) {u v u' v' u'' v'' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    (h : Expr S u'' v'') (cf cg ch : ℕ → Option (Fin d)) :
    Dt.denS ρ (Expr.tensor (Expr.tensor f g) h)
        (nodeCodes (Expr.arity (Expr.tensor f g)) (nodeCodes (Expr.arity f) cf cg) ch) =
      Dt.denS ρ (Expr.tensor f (Expr.tensor g h)) (nodeCodes (Expr.arity f) cf (nodeCodes (Expr.arity g) cg ch)) := by
  refine denMat_ext Dt (List.append_assoc u u' u'') (List.append_assoc v v' v'') ?_
  have e := partDen_tensor_assoc Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g h cf cg ch
  change HEq (partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ _ _)
    (partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ _ _)
  rw [e]
  exact heq_submatrix_equiv_cast Dt.dim (List.append_assoc v v' v'') (List.append_assoc u u' u'') _ _
    (assocIdx_eq_cast Dt.dim v v' v'') (assocIdx_eq_cast Dt.dim u u' u'') _

/-! ## Units -/

/-- **Composing after an identity** with no prescribed code. -/
theorem den_comp_id_right (ρ : Dt.H) {u v : List (Fin n)} (f : Expr S u v) (cf : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.comp f (Expr.id v)) (nodeCodes (Expr.arity f) cf noCodes) =
      Dt.den ρ f (cutCodes (Expr.arity f) cf) := by
  rw [Dt.den_comp ρ f _ _ rfl, cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, Dt.den_id, Matrix.one_mul]

/-- **Composing before an identity** with no prescribed code. -/
theorem den_comp_id_left (ρ : Dt.H) {u w : List (Fin n)} (g : Expr S u w) (cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.comp (Expr.id u) g) (nodeCodes 1 noCodes cg) = Dt.den ρ g cg := by
  rw [Dt.den_comp ρ _ g _ rfl, cArmL_nodeCodes (Expr.id u) (a := 1) rfl, cArmR_nodeCodes (Expr.id u) (a := 1) rfl,
    cutCodes_noCodes, Dt.den_id, Matrix.mul_one]

/-- **The tensor product with a part of value one on the empty word** on the right, with its words. -/
theorem denS_tensor_nil_right (ρ : Dt.H) {u v : List (Fin n)} (f : Expr S u v) (g : Expr S [] [])
    (hg : Expr.value Dt.dim Dt.mat g = 1) (cf : ℕ → Option (Fin d)) :
    Dt.denS ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf noCodes) = Dt.denS ρ f (cutCodes (Expr.arity f) cf) := by
  refine denMat_ext Dt (List.append_nil u) (List.append_nil v) ?_
  have e := partDen_tensor_one_right Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g hg (nodeCodes (Expr.arity f) cf noCodes) rfl
    (fun j => by rw [cArmR_nodeCodes f rfl]; rfl)
  rw [cArmL_nodeCodes f rfl] at e
  change HEq (partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ _ _)
    (partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr ρ _ _)
  rw [e]
  exact heq_submatrix_equiv_cast Dt.dim (List.append_nil v) (List.append_nil u) _ _
    (appendNilEquiv_eq_cast Dt.dim v) (appendNilEquiv_eq_cast Dt.dim u) _

/-- **The tensor product with a part of value one on the empty word** on the left. -/
theorem den_tensor_nil_left (ρ : Dt.H) {u v : List (Fin n)} (f : Expr S [] []) (g : Expr S u v)
    (hf : Expr.value Dt.dim Dt.mat f = 1) (cg : ℕ → Option (Fin d)) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) noCodes cg) = Dt.den ρ g cg := by
  have e := partDen_tensor_one_left Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g hf (nodeCodes (Expr.arity f) noCodes cg) rfl
    (fun j => by rw [cArmL_nodeCodes f rfl, cutCodes_noCodes]; rfl)
  rw [cArmR_nodeCodes f rfl] at e
  refine e.trans ?_
  ext p q
  rfl

theorem denS_tensor_nil_left (ρ : Dt.H) {u v : List (Fin n)} (f : Expr S [] []) (g : Expr S u v)
    (hf : Expr.value Dt.dim Dt.mat f = 1) (cg : ℕ → Option (Fin d)) :
    Dt.denS ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) noCodes cg) = Dt.denS ρ g cg := by
  unfold PTData.denS
  rw [den_tensor_nil_left Dt ρ f g hf cg]
  rfl

end SymPlGH.Paper.Section14Record
