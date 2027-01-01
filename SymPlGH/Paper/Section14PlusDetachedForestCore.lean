module

public import SymPlGH.Paper.Section14PlusDenEq

/-!
# Several further subtrees of an equality tensor, at the unit (proof of Lemma 14.36, with Lemma 14.43)

The computation behind the case of several further subtrees of a detached tree, for abstract parts: the equality
tensor of three legs with the cup of the colour between its two further legs, followed by the bent maps of the
further subtrees and of the first, has the summed term at the unit of the equality tensor followed by the tree maps
side by side between the dual colour and the loop and the free part of the bent map (`forest_core`). The tree maps
move past the cup on their right and past the crossings of the subtree on their right, which act trivially on the
register; the free parts are compared through their values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} {Dt : PTData S d}

/-! ## Free parts -/

namespace DenEq

variable (ρ : Dt.H)

/-- Associativity of a tensor product of free parts. -/
theorem assoc_free {u v u' v' u'' v'' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (h : Expr S u'' v'') :
    DenEq Dt ρ (Expr.tensor (Expr.tensor f g) h) noCodes (Expr.tensor f (Expr.tensor g h)) noCodes := by
  have := assoc ρ f g h noCodes noCodes noCodes
  simpa only [nodeCodes_noCodes'] using this

/-- Replacing the arms of a tensor product of free parts. -/
theorem tensor_free {u v u₂ v₂ u' v' u₂' v₂' : List (Fin n)} {f : Expr S u v} {g : Expr S u₂ v₂}
    {f' : Expr S u' v'} {g' : Expr S u₂' v₂'}
    (hf : DenEq Dt (@leftLift n Dt.H Dt.grp Dt.σ v₂ ρ) f noCodes f' noCodes) (hg : DenEq Dt ρ g noCodes g' noCodes) :
    DenEq Dt ρ (Expr.tensor f g) noCodes (Expr.tensor f' g') noCodes := by
  have := tensor hf hg (cutAt_noCodes _) (cutAt_noCodes _)
  simpa only [nodeCodes_noCodes'] using this

end DenEq

/-- **Acting trivially on the register**: the summed term at the unit is the identity of `R` beside the value. -/
def RegTrivial (Dt : PTData S d) (ρ : Dt.H) {u v : List (Fin n)} (e : Expr S u v) : Prop :=
  Dt.den ρ e noCodes = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat e

theorem regTrivial_of_value_one (ρ : Dt.H) {w : List (Fin n)} {e : Expr S w w}
    (he : Expr.value Dt.dim Dt.mat e = 1) : RegTrivial Dt ρ e := by
  unfold RegTrivial
  rw [den_free_one ρ he, he, Matrix.one_kronecker_one]

theorem regTrivial_comp (ρ : Dt.H) {u v w : List (Fin n)} {f : Expr S u v} {g : Expr S v w}
    (hf : RegTrivial Dt ρ f) (hg : RegTrivial Dt ρ g) : RegTrivial Dt ρ (Expr.comp f g) := by
  unfold RegTrivial at *
  rw [← nodeCodes_noCodes' (Expr.arity f), den_comp_nodeCodes ρ f g (cutAt_noCodes _), hf, hg,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem denTensor_one_kron {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    {Y V Y' V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y']
    [Fintype V'] [DecidableEq V'] (P : RefPassage Λ Y 𝕜) (A : Matrix V Y 𝕜) (B : Matrix V' Y' 𝕜) :
    denTensor P P ((1 : Matrix Λ Λ 𝕜) ⊗ₖ A) ((1 : Matrix Λ Λ 𝕜) ⊗ₖ B) = (1 : Matrix Λ Λ 𝕜) ⊗ₖ (A ⊗ₖ B) := by
  ext ⟨p, v, v'⟩ ⟨q, y, y'⟩
  rw [denTensor_apply]
  have h : ∀ y₁ s, ∑ s₂, (((1 : Matrix Λ Λ 𝕜) ⊗ₖ A) * P.cinv) (p, v) (y₁, s₂) *
      ((1 : Matrix Λ Λ 𝕜) ⊗ₖ B) (s₂, v') (s, y') * P.c (y₁, s) (q, y) =
      (((1 : Matrix Λ Λ 𝕜) ⊗ₖ A) * P.cinv) (p, v) (y₁, s) * P.c (y₁, s) (q, y) * B v' y' := by
    intro y₁ s
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true, one_mul]
    ring
  simp only [h]
  have h2 : ∑ y₁, ∑ s, (((1 : Matrix Λ Λ 𝕜) ⊗ₖ A) * P.cinv) (p, v) (y₁, s) * P.c (y₁, s) (q, y) * B v' y' =
      ((((1 : Matrix Λ Λ 𝕜) ⊗ₖ A) * P.cinv) * P.c) (p, v) (q, y) * B v' y' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
  rw [h2, Matrix.mul_assoc, P.cinv_c, Matrix.mul_one]
  simp only [Matrix.kroneckerMap_apply]
  ring

theorem regTrivial_tensor (ρ : Dt.H) {u v u' v' : List (Fin n)} {f : Expr S u v} {g : Expr S u' v'}
    (hf : RegTrivial Dt (@leftLift n Dt.H Dt.grp Dt.σ v' ρ) f) (hg : RegTrivial Dt ρ g)
    (hperm : @wordPerm n Dt.H Dt.grp Dt.σ u' = @wordPerm n Dt.H Dt.grp Dt.σ v') :
    RegTrivial Dt ρ (Expr.tensor f g) := by
  unfold RegTrivial at *
  rw [← nodeCodes_noCodes' (Expr.arity f), den_tensor_nodeCodes ρ f g (cutAt_noCodes _), hf, hg]
  have hl : @leftLift n Dt.H Dt.grp Dt.σ u' ρ = @leftLift n Dt.H Dt.grp Dt.σ v' ρ := by
    simp only [leftLift, hperm]
  rw [hl, denTensor_one_kron]
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [Expr.value, Matrix.kroneckerMap_apply]

/-! ## Composites -/

theorem cutAt_comp {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w) {cf cg : ℕ → Option (Fin d)}
    (hg : CutAt (Expr.arity g) cg) : CutAt (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) cf cg) :=
  cutAt_nodeCodes f g hg

theorem cutAt_tensor {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {cf cg : ℕ → Option (Fin d)}
    (hg : CutAt (Expr.arity g) cg) : CutAt (Expr.arity (Expr.tensor f g)) (nodeCodes (Expr.arity f) cf cg) :=
  cutAt_nodeCodes f g hg

namespace DenEq

variable (ρ : Dt.H)

theorem castSource' {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v) (c : ℕ → Option (Fin d)) :
    DenEq Dt ρ (SymPlGH.Record.Direct.castSource h e) c e c := by
  subst h
  exact refl'

/-- Associativity of composition. -/
theorem comp_assoc {u v w x : List (Fin n)} (f : Expr S u v) (g : Expr S v w) (h : Expr S w x)
    (cf cg ch : ℕ → Option (Fin d)) (hcf : CutAt (Expr.arity f) cf) (hcg : CutAt (Expr.arity g) cg) :
    DenEq Dt ρ (Expr.comp (Expr.comp f g) h) (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) cf cg) ch)
      (Expr.comp f (Expr.comp g h)) (nodeCodes (Expr.arity f) cf (nodeCodes (Expr.arity g) cg ch)) := by
  refine of_eq ?_
  rw [den_comp_nodeCodes ρ (Expr.comp f g) h (cutAt_comp f g hcg), den_comp_nodeCodes ρ f g hcf,
    den_comp_nodeCodes ρ f _ hcf, den_comp_nodeCodes ρ g h hcg, Matrix.mul_assoc]

/-- Free parts with equal values. -/
theorem free_of_value {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (hu : u = u') (hv : v = v')
    (h : HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')) : DenEq Dt ρ e noCodes e' noCodes := by
  subst hu hv
  refine of_eq ?_
  unfold PTData.den
  let _ := Dt.grp
  rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl,
    partDen_free_congr Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ
      (eq_of_heq h)]

/-- **An arm and its identities split off**: `1 ⊗ (f ; g) ⊗ 1` as `(1 ⊗ f ⊗ 1) ; (1 ⊗ g ⊗ 1)`. -/
theorem split_whisker {l r x₀ m w : List (Fin n)} (f : Expr S x₀ m) (g : Expr S m w) (cf cg : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.id l) (Expr.tensor (Expr.comp f g) (Expr.id r)))
      (nodeCodes (Expr.arity (Expr.id (S := S) l)) noCodes
        (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) cf cg) noCodes))
      (Expr.comp (Expr.tensor (Expr.id l) (Expr.tensor f (Expr.id r))) (Expr.tensor (Expr.id l) (Expr.tensor g (Expr.id r))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) l) (Expr.tensor f (Expr.id r))))
        (nodeCodes (Expr.arity (Expr.id (S := S) l)) noCodes (nodeCodes (Expr.arity f) cf noCodes))
        (nodeCodes (Expr.arity (Expr.id (S := S) l)) noCodes (nodeCodes (Expr.arity g) cg noCodes))) := by
  have h2 := comp_id ρ (u := r) f g cf cg
  have h1 := tensor (f := Expr.id (S := S) l) (f' := Expr.id (S := S) l) (cf := noCodes) (cf' := noCodes) refl' h2
    (cutAt_noCodes _) (cutAt_noCodes _)
  exact h1.trans (id_comp ρ _ _ _ _)

end DenEq

/-! ## The two middle computations -/

namespace DenEq

variable (ρ : Dt.H)

/-- **The cup of the colour, then the tree maps beside identities**, is the first tree map beside the dual colour
next to the cup next to the second tree map beside the loop. -/
theorem dside_mid {a' a yr yt : List (Fin n)} (φr : Expr S a yr) (φt : Expr S a yt) (cup : Expr S [] (a ++ a'))
    (cr ct : ℕ → Option (Fin d)) (hcr : CutAt (Expr.arity φr) cr) :
    DenEq Dt ρ
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id a') (Expr.id a)) (Expr.tensor cup (Expr.tensor (Expr.id a) (Expr.id a))))
        (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor (Expr.tensor (Expr.id a) (Expr.id a')) (Expr.tensor φt (Expr.id a)))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.tensor (Expr.id (S := S) a') (Expr.id a))
          (Expr.tensor cup (Expr.tensor (Expr.id a) (Expr.id a))))) noCodes
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
          (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a) (Expr.id a'))) noCodes
            (nodeCodes (Expr.arity φt) ct noCodes))))
      (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor cup (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity cup) noCodes (nodeCodes (Expr.arity φt) ct noCodes))) := by
  have h3 := (comp_comp_free ρ (Expr.tensor (Expr.id (S := S) a') (Expr.id a)) (Expr.tensor (Expr.id a') φr)
    (Expr.tensor cup (Expr.tensor (Expr.id a) (Expr.id a))) (Expr.tensor (Expr.tensor (Expr.id a) (Expr.id a')) (Expr.tensor φt (Expr.id a)))
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) noCodes
    (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a) (Expr.id a'))) noCodes
      (nodeCodes (Expr.arity φt) ct noCodes))).symm
  rw [nodeCodes_noCodes'] at h3
  have hl := comp_one_left (Dt := Dt) (@leftLift n Dt.H Dt.grp Dt.σ ((a ++ a') ++ (yt ++ a)) ρ)
    (Expr.tensor (Expr.id (S := S) a') (Expr.id a)) (Expr.tensor (Expr.id a') φr)
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) (value_tensor_ids a' a)
  have h3' := (comp_comp_free ρ cup (Expr.tensor (Expr.id (S := S) a) (Expr.id a')) (Expr.tensor (Expr.id a) (Expr.id a))
    (Expr.tensor φt (Expr.id a)) noCodes noCodes (nodeCodes (Expr.arity φt) ct noCodes)).symm
  rw [nodeCodes_noCodes'] at h3'
  have ha := comp_one_right (Dt := Dt) (@leftLift n Dt.H Dt.grp Dt.σ (yt ++ a) ρ) cup
    (Expr.tensor (Expr.id (S := S) a) (Expr.id a')) noCodes (cutAt_noCodes _) (value_tensor_ids a a')
  rw [nodeCodes_noCodes'] at ha
  have hb := comp_one_left (Dt := Dt) ρ (Expr.tensor (Expr.id (S := S) a) (Expr.id a)) (Expr.tensor φt (Expr.id a))
    (nodeCodes (Expr.arity φt) ct noCodes) (value_tensor_ids a a)
  have hr := h3'.trans (tensor ha hb (cutAt_noCodes _) (cutAt_noCodes _))
  exact h3.trans (tensor hl hr (cutAt_comp _ _ (cutAt_tensor _ _ hcr)) (cutAt_tensor _ _ hcr))

/-- **The tree maps side by side between the dual colour and the loop, then the cup of the colour between their
strings**, is the same first tree map beside the dual colour next to the cup next to the second tree map beside the
loop: the cup, trivial on the register, moves before the first tree map. -/
theorem tside_mid {a' a yr yt : List (Fin n)} (φr : Expr S a yr) (φt : Expr S a yt) (cup : Expr S [] (a ++ a'))
    (IYr : Expr S yr yr) (IYt : Expr S yt yt) (hvYr : Expr.value Dt.dim Dt.mat IYr = 1)
    (hvYt : Expr.value Dt.dim Dt.mat IYt = 1) (cr ct : ℕ → Option (Fin d)) (hcr : CutAt (Expr.arity φr) cr)
    (hσ : @wordPerm n Dt.H Dt.grp Dt.σ (yt ++ a) = @wordPerm n Dt.H Dt.grp Dt.σ ((a ++ a') ++ (yt ++ a)))
    (hcup : RegTrivial Dt (@leftLift n Dt.H Dt.grp Dt.σ (yt ++ a) ρ) cup) :
    DenEq Dt ρ
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor φt (Expr.id a)))
        (Expr.tensor (Expr.tensor (Expr.id a') IYr) (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id a)))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.tensor (Expr.id (S := S) a') φr) (Expr.tensor φt (Expr.id a))))
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
          (nodeCodes (Expr.arity φt) ct noCodes)) noCodes)
      (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor cup (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity cup) noCodes (nodeCodes (Expr.arity φt) ct noCodes))) := by
  have hvI : Expr.value Dt.dim Dt.mat (Expr.tensor IYt (Expr.id (S := S) a)) = 1 := by
    simp only [Expr.value, hvYt, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hvI' : Expr.value Dt.dim Dt.mat (Expr.tensor (Expr.id (S := S) a') IYr) = 1 := by
    simp only [Expr.value, hvYr, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hy' : RegTrivial Dt ρ (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id (S := S) a))) :=
    regTrivial_tensor ρ hcup (regTrivial_of_value_one ρ hvI) rfl
  have hIC := (interchange_regTrivial ρ (Expr.tensor (Expr.id (S := S) a') φr) (Expr.tensor (Expr.id a') IYr)
    (Expr.tensor φt (Expr.id a)) (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id a)))
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) noCodes (nodeCodes (Expr.arity φt) ct noCodes) noCodes
    (cutAt_tensor _ _ hcr) (cutAt_noCodes _) (cutAt_nodeCodes φt _ (cutAt_noCodes _)) hσ _ hy').symm
  rw [nodeCodes_noCodes'] at hIC
  have hl := comp_one_right (Dt := Dt) (@leftLift n Dt.H Dt.grp Dt.σ ((a ++ a') ++ (yt ++ a)) ρ)
    (Expr.tensor (Expr.id (S := S) a') φr) (Expr.tensor (Expr.id a') IYr)
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) (cutAt_tensor _ _ hcr) hvI'
  have hW := (whisker ρ cup (Expr.tensor φt (Expr.id (S := S) a)) noCodes (nodeCodes (Expr.arity φt) ct noCodes)
    (cutAt_nodeCodes φt _ (cutAt_noCodes _)))
  rw [nodeCodes_noCodes'] at hW
  have hn := (tensor_nil_left (Dt := Dt) ρ (Expr.id []) (Expr.tensor φt (Expr.id (S := S) a))
    (nodeCodes (Expr.arity φt) ct noCodes) rfl).symm
  have hf : DenEq Dt ρ (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id (S := S) a))) noCodes
      (Expr.tensor cup (Expr.id (yt ++ a))) noCodes :=
    tensor_free ρ refl' (one_one ρ _ _ rfl hvI rfl)
  have hr := (comp hn hf (cutAt_nodeCodes φt _ (cutAt_noCodes _))
    (cutAt_tensor _ _ (cutAt_nodeCodes φt _ (cutAt_noCodes _)))).trans hW.symm
  exact hIC.trans (tensor hl hr (cutAt_comp _ _ (cutAt_noCodes _)) (cutAt_tensor _ _ hcr))

/-! ## Rebracketings -/

theorem rebr_cupL {a' a : List (Fin n)} (cup : Expr S [] (a ++ a')) :
    DenEq Dt ρ (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor (Expr.id a) (Expr.tensor (u := []) cup (Expr.id a))) (Expr.id a)))
      noCodes (Expr.tensor (Expr.tensor (Expr.id a') (Expr.id a)) (Expr.tensor (u := []) cup (Expr.tensor (Expr.id a) (Expr.id a))))
      noCodes := by
  have t1 := assoc_free (Dt := Dt) ρ (Expr.id (S := S) a) (Expr.tensor (u := []) cup (Expr.id a)) (Expr.id a)
  have t2 := tensor_free (Dt := Dt) ρ (f := Expr.id (S := S) a) refl' (assoc_free ρ cup (Expr.id a) (Expr.id a))
  have t3 := tensor_free (Dt := Dt) ρ (f := Expr.id (S := S) a') refl' (t1.trans t2)
  exact t3.trans (assoc_free ρ (Expr.id (S := S) a') (Expr.id a)
    (Expr.tensor (u := []) cup (Expr.tensor (Expr.id a) (Expr.id a)))).symm

theorem rebr_cupY {a' a yr yt : List (Fin n)} (cup : Expr S [] (a ++ a')) (IYr : Expr S yr yr) (IYt : Expr S yt yt) :
    DenEq Dt ρ (Expr.tensor (Expr.tensor (Expr.id a') IYr) (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id a))))
      noCodes (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor IYr (Expr.tensor (u := []) cup IYt)) (Expr.id a)))
      noCodes := by
  have t1 := assoc_free (Dt := Dt) ρ IYr (Expr.tensor (u := []) cup IYt) (Expr.id (S := S) a)
  have t2 := tensor_free (Dt := Dt) ρ (f := IYr) refl' (assoc_free ρ cup IYt (Expr.id (S := S) a))
  have t3 := tensor_free (Dt := Dt) ρ (f := Expr.id (S := S) a') refl' (t1.trans t2)
  exact (t3.trans (assoc_free ρ (Expr.id (S := S) a') IYr
    (Expr.tensor (u := []) cup (Expr.tensor IYt (Expr.id a)))).symm).symm

theorem rebr_phi {a' a yr yt : List (Fin n)} (φr : Expr S a yr) (φt : Expr S a yt) (cr ct : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor φr φt) (Expr.id a)))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes
        (nodeCodes (Expr.arity (Expr.tensor φr φt)) (nodeCodes (Expr.arity φr) cr ct) noCodes))
      (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor φt (Expr.id a)))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity φt) ct noCodes)) := by
  have t1 := assoc (Dt := Dt) ρ φr φt (Expr.id (S := S) a) cr ct noCodes
  have t2 := tensor (f := Expr.id (S := S) a') (f' := Expr.id (S := S) a') (cf := noCodes) (cf' := noCodes) refl' t1
    (cutAt_noCodes _) (cutAt_noCodes _)
  exact t2.trans (assoc ρ (Expr.id (S := S) a') φr (Expr.tensor φt (Expr.id a)) noCodes cr
    (nodeCodes (Expr.arity φt) ct noCodes)).symm

theorem rebr_pp {a' a yr yt : List (Fin n)} (φr : Expr S a yr) (φt : Expr S a yt) (cr ct : ℕ → Option (Fin d))
    (hcr : CutAt (Expr.arity φr) cr) :
    DenEq Dt ρ (Expr.tensor (Expr.tensor (Expr.id a') (Expr.tensor φr (Expr.id a)))
        (Expr.tensor (Expr.id a') (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))))
        (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes))
        (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)))
      (Expr.tensor (Expr.tensor (Expr.id a') φr) (Expr.tensor (Expr.tensor (Expr.id a) (Expr.id a')) (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a) (Expr.id a'))) noCodes
          (nodeCodes (Expr.arity φt) ct noCodes))) := by
  have s1 := (assoc (Dt := Dt) (@leftLift n Dt.H Dt.grp Dt.σ (a' ++ (yt ++ a)) ρ) (Expr.id (S := S) a') φr
    (Expr.id a) noCodes cr noCodes).symm
  have s2 := tensor (f' := Expr.tensor (Expr.tensor (Expr.id (S := S) a') φr) (Expr.id a)) s1
    (refl' (e := Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a)))
      (c := nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)))
    (cutAt_tensor _ _ (cutAt_nodeCodes φr _ (cutAt_noCodes _)))
    (cutAt_tensor _ _ (cutAt_noCodes _))
  have s3 := assoc ρ (Expr.tensor (Expr.id (S := S) a') φr) (Expr.id a)
    (Expr.tensor (Expr.id a') (Expr.tensor φt (Expr.id a)))
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) noCodes
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes))
  have s4 := (assoc (Dt := Dt) ρ (Expr.id (S := S) a) (Expr.id a') (Expr.tensor φt (Expr.id a)) noCodes noCodes
    (nodeCodes (Expr.arity φt) ct noCodes)).symm
  rw [nodeCodes_noCodes' (Expr.arity (Expr.id (S := S) a))] at s4
  have s5 := tensor (f := Expr.tensor (Expr.id (S := S) a') φr) (f' := Expr.tensor (Expr.id (S := S) a') φr)
    (cf := nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
    (cf' := nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr) refl' s4
    (cutAt_tensor _ _ hcr) (cutAt_tensor _ _ hcr)
  exact (s2.trans s3).trans s5

/-- Replacing the arms of a composite of free parts. -/
theorem comp_free {u v w u' v' w' : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u' v'}
    {g' : Expr S v' w'} (hf : DenEq Dt ρ f noCodes f' noCodes) (hg : DenEq Dt ρ g noCodes g' noCodes) :
    DenEq Dt ρ (Expr.comp f g) noCodes (Expr.comp f' g') noCodes := by
  have := comp hf hg (cutAt_noCodes _) (cutAt_noCodes _)
  simpa only [nodeCodes_noCodes'] using this

end DenEq

open DenEq in
/-- **The computation of several further subtrees, at the unit** (Lemma 14.43, 'Trees'): the equality tensor with the
cup of the colour between its further legs, beside the dual colour and the loop, followed by the bent maps of the
further subtrees and of the first (`eg`, through `hE`), has the summed term at the unit of the equality tensor followed
by the tree maps side by side and the free part `tail` of the bent map of the forest, where the free parts have equal
values (`hval`). -/
theorem forest_core (ρ : Dt.H) {x₀ a' a yr yt zr zt w wD : List (Fin n)}
    (dup : Expr S x₀ (a ++ a)) (φr : Expr S a yr) (φt : Expr S a yt) (cup : Expr S [] (a ++ a'))
    (IYr : Expr S yr yr) (IYt : Expr S yt yt) (Qr : Expr S (a' ++ (yr ++ a)) zr) (Qt : Expr S (a' ++ (yt ++ a)) zt)
    (J : Expr S [] []) (tail : Expr S (a' ++ ((yr ++ yt) ++ a)) w)
    (eg : Expr S (a' ++ ((a ++ ((a ++ a') ++ a)) ++ a)) wD)
    (cd cr ct cg : ℕ → Option (Fin d)) (hcr : CutAt (Expr.arity φr) cr)
    (hvYr : Expr.value Dt.dim Dt.mat IYr = 1) (hvYt : Expr.value Dt.dim Dt.mat IYt = 1)
    (hvJ : Expr.value Dt.dim Dt.mat J = 1)
    (hσ : @wordPerm n Dt.H Dt.grp Dt.σ (yt ++ a) = @wordPerm n Dt.H Dt.grp Dt.σ ((a ++ a') ++ (yt ++ a)))
    (hcup : ∀ μ, RegTrivial Dt μ cup) (hQt : ∀ μ, RegTrivial Dt μ Qt)
    (hQtp : @wordPerm n Dt.H Dt.grp Dt.σ (a' ++ (yt ++ a)) = @wordPerm n Dt.H Dt.grp Dt.σ zt)
    (hw : zr ++ zt = w)
    (hval : HEq (Expr.value Dt.dim Dt.mat (Expr.comp
        (Expr.tensor (Expr.id a') (Expr.tensor (Expr.tensor IYr (Expr.tensor (u := []) cup IYt)) (Expr.id a)))
        (SymPlGH.Record.Direct.castSource (by simp) (Expr.tensor Qr Qt))))
      (Expr.value Dt.dim Dt.mat tail))
    (hE : DenEq Dt ρ eg cg
      (Expr.tensor (Expr.comp (Expr.tensor (Expr.id a') (Expr.tensor φr (Expr.id a))) Qr)
        (Expr.tensor (Expr.comp (Expr.tensor (Expr.id a') (Expr.tensor φt (Expr.id a))) Qt) J))
      (nodeCodes (Expr.arity (Expr.comp (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))) Qr))
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))))
          (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes)) noCodes)
        (nodeCodes (Expr.arity (Expr.comp (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))) Qt))
          (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))))
            (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)) noCodes)
          noCodes))) :
    DenEq Dt ρ
      (Expr.comp (Expr.tensor (Expr.id a') (Expr.tensor (Expr.comp dup
        (Expr.tensor (Expr.id a) (Expr.tensor (u := []) cup (Expr.id a)))) (Expr.id a))) eg)
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor (Expr.comp dup
          (Expr.tensor (Expr.id a) (Expr.tensor (u := []) cup (Expr.id a)))) (Expr.id a))))
        (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes
          (nodeCodes (Expr.arity (Expr.comp dup (Expr.tensor (Expr.id a) (Expr.tensor (u := []) cup (Expr.id a)))))
            (nodeCodes (Expr.arity dup) cd noCodes) noCodes)) cg)
      (Expr.comp (Expr.tensor (Expr.id a') (Expr.tensor (Expr.comp dup (Expr.tensor φr φt)) (Expr.id a))) tail)
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a')
          (Expr.tensor (Expr.comp dup (Expr.tensor φr φt)) (Expr.id a))))
        (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes
          (nodeCodes (Expr.arity (Expr.comp dup (Expr.tensor φr φt)))
            (nodeCodes (Expr.arity dup) cd (nodeCodes (Expr.arity φr) cr ct)) noCodes)) noCodes) := by
  -- the top maps split into the equality tensor and the rest
  have hLD := split_whisker (Dt := Dt) ρ (l := a') (r := a) dup
    (Expr.tensor (Expr.id a) (Expr.tensor (u := []) cup (Expr.id a))) cd noCodes
  rw [nodeCodes_noCodes' (Expr.arity (Expr.tensor (Expr.id (S := S) a) (Expr.tensor (u := []) cup (Expr.id a)))),
    nodeCodes_noCodes' (Expr.arity (Expr.id (S := S) a'))] at hLD
  have hTT := split_whisker (Dt := Dt) ρ (l := a') (r := a) dup (Expr.tensor φr φt) cd
    (nodeCodes (Expr.arity φr) cr ct)
  have hcLd : CutAt (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor dup (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity dup) cd noCodes)) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _))
  have hcPr : CutAt (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes)) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _))
  have hcPt : CutAt (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _))
  have hcP' : CutAt (Expr.arity (Expr.tensor (Expr.tensor (Expr.id (S := S) a') φr)
      (Expr.tensor (Expr.tensor (Expr.id a) (Expr.id a')) (Expr.tensor φt (Expr.id a)))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a) (Expr.id a'))) noCodes
          (nodeCodes (Expr.arity φt) ct noCodes))) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_nodeCodes φt _ (cutAt_noCodes _)))
  have hcM : CutAt (Expr.arity (Expr.tensor (Expr.tensor (Expr.id (S := S) a') φr)
      (Expr.tensor (u := []) cup (Expr.tensor φt (Expr.id a)))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity cup) noCodes (nodeCodes (Expr.arity φt) ct noCodes))) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_nodeCodes φt _ (cutAt_noCodes _)))
  have hcΦ'' : CutAt (Expr.arity (Expr.tensor (Expr.tensor (Expr.id (S := S) a') φr) (Expr.tensor φt (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') φr)) (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes cr)
        (nodeCodes (Expr.arity φt) ct noCodes)) :=
    cutAt_tensor _ _ (cutAt_nodeCodes φt _ (cutAt_noCodes _))
  have hcΦ : CutAt (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor (Expr.tensor φr φt) (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes
        (nodeCodes (Expr.arity (Expr.tensor φr φt)) (nodeCodes (Expr.arity φr) cr ct) noCodes)) :=
    cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _))
  -- the disc side
  have d1 := comp hLD (refl' (e := eg) (c := cg)) (cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _)))
    (cutAt_comp _ _ (cutAt_noCodes _))
  have d2 := d1.trans (comp_assoc ρ _ _ eg _ noCodes cg hcLd (cutAt_noCodes _))
  have e1 := tensor (f := Expr.comp (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))) Qr)
    (f' := Expr.comp (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))) Qr)
    (cf := nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes)) noCodes)
    (cf' := nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))))
      (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes)) noCodes)
    refl' (tensor_nil_right ρ (Expr.comp (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))) Qt) J
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))))
        (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)) noCodes)
      (cutAt_comp _ _ (cutAt_noCodes _)) hvJ)
    (cutAt_comp _ _ (cutAt_noCodes _)) (cutAt_comp _ _ (cutAt_noCodes _))
  have e3 := interchange_regTrivial ρ (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φr (Expr.id a))) Qr
    (Expr.tensor (Expr.id (S := S) a') (Expr.tensor φt (Expr.id a))) Qt
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φr) cr noCodes)) noCodes
    (nodeCodes (Expr.arity (Expr.id (S := S) a')) noCodes (nodeCodes (Expr.arity φt) ct noCodes)) noCodes
    hcPr (cutAt_noCodes _) hcPt hQtp _ (hQt ρ)
  rw [nodeCodes_noCodes' (Expr.arity Qr)] at e3
  have h2 : (a' ++ (yr ++ a)) ++ (a' ++ (yt ++ a)) = (a' ++ yr) ++ ((a ++ a') ++ (yt ++ a)) := by simp
  have e4 := comp (rebr_pp (Dt := Dt) ρ (a' := a') (a := a) φr φt cr ct hcr)
    (castSource' ρ h2 (Expr.tensor Qr Qt) noCodes).symm (cutAt_tensor _ _ hcPt) hcP'
  have d3 := comp (rebr_cupL (Dt := Dt) ρ (a' := a') (a := a) cup) (hE.trans (e1.trans (e3.trans e4)))
    (cutAt_noCodes _) (cutAt_noCodes _)
  have d4 := d3.trans (comp_assoc ρ _ _ _ noCodes _ noCodes (cutAt_noCodes _) hcP').symm
  have d5 := d4.trans (comp (dside_mid (Dt := Dt) ρ φr φt cup cr ct hcr) refl' (cutAt_comp _ _ hcP') hcM)
  have d6 := d5.trans (comp (tside_mid (Dt := Dt) ρ φr φt cup IYr IYt hvYr hvYt cr ct hcr hσ (hcup _)).symm
    refl' hcM (cutAt_comp _ _ (cutAt_noCodes _)))
  have d7 := d6.trans (comp_assoc ρ _ _ _ _ noCodes noCodes hcΦ'' (cutAt_noCodes _))
  rw [nodeCodes_noCodes'] at d7
  have h3 : a' ++ ((yr ++ yt) ++ a) = (a' ++ yr) ++ (yt ++ a) := by simp
  have hfree := (comp_free ρ (rebr_cupY (Dt := Dt) ρ (a' := a') (a := a) cup IYr IYt)
    ((castSource' ρ h2 (Expr.tensor Qr Qt) noCodes).trans (castSource' ρ _ (Expr.tensor Qr Qt) noCodes).symm)).trans
    ((free_of_value ρ _ tail rfl hw hval).trans (castSource' ρ h3 tail noCodes).symm)
  have d8 := d7.trans (comp refl' hfree hcΦ'' hcΦ'')
  -- the tree side
  have t1 := comp hTT (refl' (e := tail) (c := noCodes)) (cutAt_tensor _ _ (cutAt_tensor _ _ (cutAt_noCodes _)))
    (cutAt_comp _ _ hcΦ)
  have t2 := t1.trans (comp_assoc ρ _ _ tail _ _ noCodes hcLd hcΦ)
  have hph := rebr_phi (Dt := Dt) ρ (a' := a') (a := a) φr φt cr ct
  have hph2 := comp hph (castSource' ρ h3 tail noCodes).symm hcΦ hcΦ''
  have h4 : (a' ++ a) ++ (a ++ a) = a' ++ ((a ++ a) ++ a) := by simp
  have t3 := t2.trans (comp refl' (hph2.trans (castSource' ρ h4 _ _).symm) hcLd hcLd)
  exact (d2.trans (comp refl' (d8.trans (castSource' ρ h4 _ _).symm) hcLd hcLd)).trans t3.symm

end SymPlGH.Paper.Section14Record
