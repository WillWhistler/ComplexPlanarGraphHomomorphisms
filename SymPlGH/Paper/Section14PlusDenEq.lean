module

public import SymPlGH.Paper.Section14PlusPartialDenInterchange
public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws

/-!
# Equal summed terms at the unit across equal words (proof of Lemma 14.36, with Lemma 14.43)

Two expressions with prescribed codes whose words are equal (as lists, possibly not by definition) and whose summed
terms at the unit agree (`DenEq`) can replace each other inside composites and tensor products (`DenEq.comp`,
`DenEq.tensor`); the interchange laws of the summed term at the unit are read in this form, together with the
associativity of the tensor product (`DenEq.assoc`) and the units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-- **Equal summed terms at the unit across equal words.** -/
def DenEq (ρ : Dt.H) {u v u' v' : List (Fin n)} (e : Expr S u v) (c : ℕ → Option (Fin d)) (e' : Expr S u' v')
    (c' : ℕ → Option (Fin d)) : Prop :=
  u = u' ∧ v = v' ∧ HEq (Dt.den ρ e c) (Dt.den ρ e' c')

/-- Codes vanishing from `a` on. -/
def CutAt (a : ℕ) (c : ℕ → Option (Fin d)) : Prop := ∀ j, a ≤ j → c j = none

variable {Dt}

namespace DenEq

variable {ρ : Dt.H} {u v u' v' u'' v'' : List (Fin n)} {e : Expr S u v} {e' : Expr S u' v'} {e'' : Expr S u'' v''}
  {c c' c'' : ℕ → Option (Fin d)}

theorem refl' : DenEq Dt ρ e c e c := ⟨rfl, rfl, HEq.rfl⟩

theorem symm (h : DenEq Dt ρ e c e' c') : DenEq Dt ρ e' c' e c := ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem trans (h₁ : DenEq Dt ρ e c e' c') (h₂ : DenEq Dt ρ e' c' e'' c'') : DenEq Dt ρ e c e'' c'' :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

theorem of_eq {f f' : Expr S u v} (h : Dt.den ρ f c = Dt.den ρ f' c') : DenEq Dt ρ f c f' c' :=
  ⟨rfl, rfl, heq_of_eq h⟩

theorem of_heq (hu : u = u') (hv : v = v') (h : HEq e e') : DenEq Dt ρ e c e' c := by
  subst hu hv
  cases eq_of_heq h
  exact refl'

theorem congr_codes {f : Expr S u v} (h : c = c') : DenEq Dt ρ f c f c' := by
  subst h; exact refl'

end DenEq

theorem cutCodes_of_cutAt {a : ℕ} {c : ℕ → Option (Fin d)} (h : CutAt a c) : cutCodes a c = c := by
  funext j
  unfold cutCodes
  split_ifs with hj
  · rfl
  · exact (h j (by omega)).symm

theorem cutAt_noCodes (a : ℕ) : CutAt a (noCodes : ℕ → Option (Fin d)) := fun _ _ => rfl

theorem cutAt_mono {a b : ℕ} {c : ℕ → Option (Fin d)} (h : CutAt a c) (hab : a ≤ b) : CutAt b c :=
  fun j hj => h j (le_trans hab hj)

theorem cutAt_nodeCodes {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') {cf cg : ℕ → Option (Fin d)}
    (hg : CutAt (Expr.arity g) cg) :
    CutAt (1 + Expr.arity f + Expr.arity g) (nodeCodes (Expr.arity f) cf cg) := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j =>
    simp only [nodeCodes, show ¬ j < Expr.arity f by omega, ↓reduceIte]
    exact hg _ (by omega)

/-- **The summed term at the unit of a composite** with the codes of a node. -/
theorem den_comp_nodeCodes (ρ : Dt.H) {u v w : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    {cf cg : ℕ → Option (Fin d)} (hf : CutAt (Expr.arity f) cf) :
    Dt.den ρ (Expr.comp f g) (nodeCodes (Expr.arity f) cf cg) = Dt.den ρ g cg * Dt.den ρ f cf := by
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, cutCodes_of_cutAt hf]

/-- **The summed term at the unit of a tensor product** with the codes of a node. -/
theorem den_tensor_nodeCodes (ρ : Dt.H) {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v')
    {cf cg : ℕ → Option (Fin d)} (hf : CutAt (Expr.arity f) cf) :
    Dt.den ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) =
      letI := Dt.grp
      (denTensor (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ u' ρ)))
          (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ v' ρ)))
          (Dt.den (leftLift Dt.σ v' ρ) f cf) (Dt.den ρ g cg)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim u u')) := by
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ f g _ rfl,
    cArmL_nodeCodes f rfl, cArmR_nodeCodes f rfl, cutCodes_of_cutAt hf]

namespace DenEq

variable {ρ : Dt.H}

/-- **Replacing the arms of a composite.** -/
theorem comp {u v w u' v' w' : List (Fin n)} {f : Expr S u v} {g : Expr S v w} {f' : Expr S u' v'}
    {g' : Expr S v' w'} {cf cg cf' cg' : ℕ → Option (Fin d)} (hf : DenEq Dt ρ f cf f' cf')
    (hg : DenEq Dt ρ g cg g' cg') (hcf : CutAt (Expr.arity f) cf) (hcf' : CutAt (Expr.arity f') cf') :
    DenEq Dt ρ (Expr.comp f g) (nodeCodes (Expr.arity f) cf cg) (Expr.comp f' g')
      (nodeCodes (Expr.arity f') cf' cg') := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, hg⟩ := hg
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  rw [den_comp_nodeCodes ρ f g hcf, den_comp_nodeCodes ρ f' g' hcf', eq_of_heq hf, eq_of_heq hg]

/-- **Replacing the arms of a tensor product**, the first at the left lift past the output of the second. -/
theorem tensor {u v u₂ v₂ u' v' u₂' v₂' : List (Fin n)} {f : Expr S u v} {g : Expr S u₂ v₂} {f' : Expr S u' v'}
    {g' : Expr S u₂' v₂'} {cf cg cf' cg' : ℕ → Option (Fin d)}
    (hf : DenEq Dt (@leftLift n Dt.H Dt.grp Dt.σ v₂ ρ) f cf f' cf')
    (hg : DenEq Dt ρ g cg g' cg') (hcf : CutAt (Expr.arity f) cf) (hcf' : CutAt (Expr.arity f') cf') :
    DenEq Dt ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg) (Expr.tensor f' g')
      (nodeCodes (Expr.arity f') cf' cg') := by
  obtain ⟨rfl, rfl, hg⟩ := hg
  obtain ⟨rfl, rfl, hf⟩ := hf
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  rw [den_tensor_nodeCodes ρ f g hcf, den_tensor_nodeCodes ρ f' g' hcf', eq_of_heq hf, eq_of_heq hg]

end DenEq

/-- Products of matrices agreeing across equal words. -/
theorem heq_mul_words {Λ 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [CommRing 𝕜] {dim : Fin n → ℕ}
    {u v w u' v' w' : List (Fin n)} (hu : u = u') (hv : v = v') (hw : w = w')
    {A : Matrix (Λ × WordIdx dim w) (Λ × WordIdx dim v) 𝕜} {B : Matrix (Λ × WordIdx dim v) (Λ × WordIdx dim u) 𝕜}
    {A' : Matrix (Λ × WordIdx dim w') (Λ × WordIdx dim v') 𝕜}
    {B' : Matrix (Λ × WordIdx dim v') (Λ × WordIdx dim u') 𝕜} (hA : HEq A A') (hB : HEq B B') :
    HEq (A * B) (A' * B') := by
  subst hu hv hw
  rw [eq_of_heq hA, eq_of_heq hB]

/-! ## Reindexing by the associativity of words -/

theorem heq_pair {A T₁ T₂ : Type} (h : T₁ = T₂) {y : T₁} {x : T₂} (hyx : HEq y x) (a : A) :
    HEq ((a, y) : A × T₁) ((a, x) : A × T₂) := by
  subst h
  cases hyx
  rfl

theorem assocIdx_cons {dim : Fin n → ℕ} (a : Fin n) (u u' u'' : List (Fin n)) (ia : Fin (dim a))
    (x : WordIdx dim ((u ++ u') ++ u'')) :
    assocIdx dim (a :: u) u' u'' (ia, x) = (ia, assocIdx dim u u' u'' x) := by
  simp [assocIdx, appendEquiv]

theorem assocIdx_heq {dim : Fin n → ℕ} : ∀ (u u' u'' : List (Fin n)) (x : WordIdx dim ((u ++ u') ++ u'')),
    HEq (assocIdx dim u u' u'' x) x
  | [], u', u'', x => by
      simp [assocIdx, appendEquiv]
  | a :: u, u', u'', (ia, x) => by
      rw [assocIdx_cons]
      exact heq_pair (by rw [List.append_assoc]) (assocIdx_heq u u' u'' x) ia

/-- A matrix reindexed by casts of its words is the same matrix across the equal words. -/
theorem submatrix_heq_of_heq {Λ 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ} {v₀ v₁ u₀ u₁ : List (Fin n)}
    (hv : v₀ = v₁) (hu : u₀ = u₁) (eV : WordIdx dim v₀ ≃ WordIdx dim v₁) (eU : WordIdx dim u₀ ≃ WordIdx dim u₁)
    (hV : ∀ x, HEq (eV x) x) (hU : ∀ x, HEq (eU x) x)
    (N : Matrix (Λ × WordIdx dim v₁) (Λ × WordIdx dim u₁) 𝕜) :
    HEq (N.submatrix (Equiv.prodCongr (Equiv.refl Λ) eV) (Equiv.prodCongr (Equiv.refl Λ) eU)) N := by
  subst hv hu
  have hV' : ∀ x, eV x = x := fun x => eq_of_heq (hV x)
  have hU' : ∀ x, eU x = x := fun x => eq_of_heq (hU x)
  refine heq_of_eq ?_
  ext ⟨p, a⟩ ⟨q, b⟩
  simp [hV', hU']

theorem submatrix_assocIdx_heq {Λ 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] {dim : Fin n → ℕ}
    {u v u' v' u'' v'' : List (Fin n)}
    (N : Matrix (Λ × WordIdx dim (v ++ (v' ++ v''))) (Λ × WordIdx dim (u ++ (u' ++ u''))) 𝕜) :
    HEq (N.submatrix (Equiv.prodCongr (Equiv.refl Λ) (assocIdx dim v v' v''))
      (Equiv.prodCongr (Equiv.refl Λ) (assocIdx dim u u' u''))) N :=
  submatrix_heq_of_heq (List.append_assoc _ _ _) (List.append_assoc _ _ _) _ _ (assocIdx_heq v v' v'')
    (assocIdx_heq u u' u'') N

/-! ## The interchange laws in this form -/

namespace DenEq

variable (ρ : Dt.H)

/-- **(W)** The tensor product as its second arm beside an identity, then its first arm beside an identity. -/
theorem whisker {u v u' v' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (cf cg : ℕ → Option (Fin d))
    (hg : CutAt (Expr.arity g) cg) :
    DenEq Dt ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf cg)
      (Expr.comp (Expr.tensor (Expr.id u) g) (Expr.tensor f (Expr.id v')))
      (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) u) g)) (nodeCodes 1 noCodes cg)
        (nodeCodes (Expr.arity f) cf noCodes)) := by
  refine of_eq ?_
  unfold PTData.den
  let _ := Dt.grp
  have h := partDen_tensor_eq_whisker Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g cf cg
  rwa [cutCodes_of_cutAt hg] at h

/-- **(1)** Interchange beside an identity on the left. -/
theorem id_comp {u u' v w : List (Fin n)} (f : Expr S u' v) (g : Expr S v w) (cf cg : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.id u) (Expr.comp f g)) (nodeCodes 1 noCodes (nodeCodes (Expr.arity f) cf cg))
      (Expr.comp (Expr.tensor (Expr.id u) f) (Expr.tensor (Expr.id u) g))
        (nodeCodes (Expr.arity (Expr.tensor (Expr.id (S := S) u) f)) (nodeCodes 1 noCodes cf)
          (nodeCodes 1 noCodes cg)) := by
  refine of_eq ?_
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_tensor_id_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g cf cg

/-- **(2)** Interchange beside an identity on the right. -/
theorem comp_id {u u' v w : List (Fin n)} (f : Expr S u' v) (g : Expr S v w) (cf cg : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.comp f g) (Expr.id u)) (nodeCodes (Expr.arity (Expr.comp f g))
        (nodeCodes (Expr.arity f) cf cg) noCodes)
      (Expr.comp (Expr.tensor f (Expr.id u)) (Expr.tensor g (Expr.id u)))
        (nodeCodes (Expr.arity (Expr.tensor f (Expr.id (S := S) u))) (nodeCodes (Expr.arity f) cf noCodes)
          (nodeCodes (Expr.arity g) cg noCodes)) := by
  refine of_eq ?_
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_tensor_comp_id Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g cf cg

/-- **(3)** Interchange of two composites whose first map carries no prescribed code. -/
theorem comp_comp_free {u v w u' v' w' : List (Fin n)} (f : Expr S u v) (g : Expr S v w)
    (f' : Expr S u' v') (g' : Expr S v' w') (cg cf' cg' : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.comp f g) (Expr.comp f' g'))
        (nodeCodes (Expr.arity (Expr.comp f g)) (nodeCodes (Expr.arity f) noCodes cg)
          (nodeCodes (Expr.arity f') cf' cg'))
      (Expr.comp (Expr.tensor f f') (Expr.tensor g g'))
        (nodeCodes (Expr.arity (Expr.tensor f f')) (nodeCodes (Expr.arity f) noCodes cf')
          (nodeCodes (Expr.arity g) cg cg')) := by
  refine of_eq ?_
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_tensor_comp_comp_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g f' g' cg cf' cg'

/-- **(5)** Associativity of the tensor product. -/
theorem assoc {u v u' v' u'' v'' : List (Fin n)} (f : Expr S u v) (g : Expr S u' v') (h : Expr S u'' v'')
    (cf cg ch : ℕ → Option (Fin d)) :
    DenEq Dt ρ (Expr.tensor (Expr.tensor f g) h) (nodeCodes (Expr.arity (Expr.tensor f g))
        (nodeCodes (Expr.arity f) cf cg) ch)
      (Expr.tensor f (Expr.tensor g h)) (nodeCodes (Expr.arity f) cf (nodeCodes (Expr.arity g) cg ch)) := by
  refine ⟨List.append_assoc _ _ _, List.append_assoc _ _ _, ?_⟩
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_assoc Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g h cf cg ch]
  exact submatrix_assocIdx_heq _

end DenEq

/-! ## Units -/

theorem den_free_one (ρ : Dt.H) {w : List (Fin n)} {e : Expr S w w} (he : Expr.value Dt.dim Dt.mat e = 1) :
    Dt.den ρ e noCodes = 1 := by
  unfold PTData.den
  let _ := Dt.grp
  exact partDen_free_one Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ he

theorem value_tensor_ids (w w' : List (Fin n)) :
    Expr.value Dt.dim Dt.mat (Expr.tensor (Expr.id (S := S) w) (Expr.id w')) = 1 := by
  simp only [Expr.value, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem nodeCodes_noCodes' (a : ℕ) : nodeCodes a (noCodes : ℕ → Option (Fin d)) noCodes = noCodes := by
  funext J
  cases J with
  | zero => rfl
  | succ j => simp only [nodeCodes]; split_ifs <;> rfl

theorem appendNilEquiv_heq {dim : Fin n → ℕ} : ∀ (u : List (Fin n)) (x : WordIdx dim (u ++ [])),
    HEq (appendNilEquiv dim u x) x
  | [], x => by cases x; rfl
  | a :: u, (ia, x) => by
      have h : appendNilEquiv dim (a :: u) (ia, x) = (ia, appendNilEquiv dim u x) := by
        simp [appendNilEquiv, appendEquiv]
      rw [h]
      exact heq_pair (by rw [List.append_nil]) (appendNilEquiv_heq u x) ia

namespace DenEq

variable (ρ : Dt.H)

/-- Composing after an expression of value one with no code. -/
theorem comp_one_right {u v : List (Fin n)} (f : Expr S u v) (e : Expr S v v) (cf : ℕ → Option (Fin d))
    (hf : CutAt (Expr.arity f) cf) (he : Expr.value Dt.dim Dt.mat e = 1) :
    DenEq Dt ρ (Expr.comp f e) (nodeCodes (Expr.arity f) cf noCodes) f cf :=
  of_eq (by rw [den_comp_nodeCodes ρ f e hf, den_free_one ρ he, Matrix.one_mul])

/-- Composing before an expression of value one with no code. -/
theorem comp_one_left {u w : List (Fin n)} (e : Expr S u u) (g : Expr S u w) (cg : ℕ → Option (Fin d))
    (he : Expr.value Dt.dim Dt.mat e = 1) :
    DenEq Dt ρ (Expr.comp e g) (nodeCodes (Expr.arity e) noCodes cg) g cg :=
  of_eq (by rw [den_comp_nodeCodes ρ e g (cutAt_noCodes _), den_free_one ρ he, Matrix.mul_one])

/-- Two expressions of value one with no code. -/
theorem one_one {u u' : List (Fin n)} (e : Expr S u u) (e' : Expr S u' u') (hu : u = u')
    (he : Expr.value Dt.dim Dt.mat e = 1) (he' : Expr.value Dt.dim Dt.mat e' = 1) :
    DenEq Dt ρ e noCodes e' noCodes := by
  subst hu
  exact of_eq (by rw [den_free_one ρ he, den_free_one ρ he'])

/-- A tensor product with an expression of value one on the empty word on the right. -/
theorem tensor_nil_right {u v : List (Fin n)} (f : Expr S u v) (g : Expr S [] []) (cf : ℕ → Option (Fin d))
    (hf : CutAt (Expr.arity f) cf) (hg : Expr.value Dt.dim Dt.mat g = 1) :
    DenEq Dt ρ (Expr.tensor f g) (nodeCodes (Expr.arity f) cf noCodes) f cf := by
  refine ⟨List.append_nil _, List.append_nil _, ?_⟩
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_one_right Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ f g hg _ rfl (fun j => by rw [cArmR_nodeCodes f rfl]; rfl),
    cArmL_nodeCodes f rfl, cutCodes_of_cutAt hf]
  exact submatrix_heq_of_heq (List.append_nil _) (List.append_nil _) _ _ (appendNilEquiv_heq _)
    (appendNilEquiv_heq _) _

/-- A tensor product with an expression of value one on the empty word on the left. -/
theorem tensor_nil_left {u v : List (Fin n)} (g : Expr S [] []) (f : Expr S u v) (cf : ℕ → Option (Fin d))
    (hg : Expr.value Dt.dim Dt.mat g = 1) :
    DenEq Dt ρ (Expr.tensor g f) (nodeCodes (Expr.arity g) noCodes cf) f cf := by
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  unfold PTData.den
  let _ := Dt.grp
  rw [partDen_tensor_one_left Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ g f hg _ rfl (fun j => by rw [cArmL_nodeCodes g rfl, cutCodes_noCodes]; rfl),
    cArmR_nodeCodes g rfl]
  ext ⟨p, a⟩ ⟨q, b⟩
  rfl

end DenEq

/-! ## A part acting trivially on the register moves before a first arm -/

section Den

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  {Y V W U V' Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype V'] [DecidableEq V'] [Fintype Y'] [DecidableEq Y']

theorem denFacK_mul_denFacM_one_kron (T : Matrix (V × Λ) (Y × Λ) 𝕜) (M : Matrix V' Y' 𝕜) :
    denFacK (W := V') T * denFacM (Y := Y) ((1 : Matrix Λ Λ 𝕜) ⊗ₖ M) =
      denFacM (Y := V) ((1 : Matrix Λ Λ 𝕜) ⊗ₖ M) * denFacK (W := Y') T := by
  ext ⟨⟨a, s⟩, w⟩ ⟨⟨b, t⟩, w'⟩
  simp [Matrix.mul_apply, denFacK, denFacM, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply,
    mul_comm]

/-- **The interchange of composites with a second map trivial on the register**, at the unit. -/
theorem denTensor_mul_one_kron (PF PB : RefPassage Λ Y 𝕜) (Q : RefPassage Λ V 𝕜) (PW : RefPassage Λ W 𝕜)
    (z₁ : Matrix (Λ × V) (Λ × Y) 𝕜) (z₂ : Matrix (Λ × W) (Λ × V) 𝕜) (x₁ : Matrix (Λ × U) (Λ × Y') 𝕜)
    (M : Matrix V' U 𝕜) :
    denTensor PF PB (z₂ * z₁) (((1 : Matrix Λ Λ 𝕜) ⊗ₖ M) * x₁) =
      denTensor Q Q z₂ ((1 : Matrix Λ Λ 𝕜) ⊗ₖ M) * denTensor PF PB z₁ x₁ := by
  rw [denTensor_eq_mul_denLeft Q PW z₂ _ (denFacK_mul_denFacM_one_kron _ M),
    ← denLeft_mul_denTensor_one PF PB z₁ x₁, ← denLeft_mul_denTensor_one PF PB (z₂ * z₁),
    ← denTensor_one_mul PF PB PB, ← Matrix.mul_assoc, denLeft_mul_denTensor_one PB PB,
    denTensor_eq_mul_denLeft PB PW _ _ (denFacK_mul_denFacM_one_kron _ M), ← denLeft_mul]
  simp only [Matrix.mul_assoc]

end Den

namespace DenEq

variable (ρ : Dt.H)

/-- **The interchange of two composites whose last second map acts trivially on the register** and keeps the
permutation of its words. -/
theorem interchange_regTrivial {ux vx wx uy vy wy : List (Fin n)} (x : Expr S ux vx) (x' : Expr S vx wx)
    (y : Expr S uy vy) (y' : Expr S vy wy) (cx cx' cy cy' : ℕ → Option (Fin d)) (hcx : CutAt (Expr.arity x) cx)
    (hcx' : CutAt (Expr.arity x') cx') (hcy : CutAt (Expr.arity y) cy)
    (hperm : @wordPerm n Dt.H Dt.grp Dt.σ vy = @wordPerm n Dt.H Dt.grp Dt.σ wy)
    (M : Matrix (WordIdx Dt.dim wy) (WordIdx Dt.dim vy) Dt.L.K)
    (hy' : Dt.den ρ y' cy' = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ M) :
    DenEq Dt ρ (Expr.tensor (Expr.comp x x') (Expr.comp y y'))
        (nodeCodes (Expr.arity (Expr.comp x x')) (nodeCodes (Expr.arity x) cx cx') (nodeCodes (Expr.arity y) cy cy'))
      (Expr.comp (Expr.tensor x y) (Expr.tensor x' y'))
        (nodeCodes (Expr.arity (Expr.tensor x y)) (nodeCodes (Expr.arity x) cx cy)
          (nodeCodes (Expr.arity x') cx' cy')) := by
  refine of_eq ?_
  have hl : @leftLift n Dt.H Dt.grp Dt.σ vy ρ = @leftLift n Dt.H Dt.grp Dt.σ wy ρ := by
    simp only [leftLift, hperm]
  rw [den_tensor_nodeCodes ρ (Expr.comp x x') (Expr.comp y y') (cutAt_nodeCodes x x' hcx'), den_comp_nodeCodes _ x x' hcx,
    den_comp_nodeCodes ρ y y' hcy, den_comp_nodeCodes ρ (Expr.tensor x y) (Expr.tensor x' y') (cutAt_nodeCodes x y hcy),
    den_tensor_nodeCodes ρ x' y' hcx', den_tensor_nodeCodes ρ x y hcx, hy', hl, Matrix.submatrix_mul_equiv]
  congr 1
  let _ := Dt.grp
  exact denTensor_mul_one_kron _ _ _ (wordPassageAt Dt.σ Dt.P wx ρ) _ _ _ M

end DenEq

end SymPlGH.Paper.Section14Record
