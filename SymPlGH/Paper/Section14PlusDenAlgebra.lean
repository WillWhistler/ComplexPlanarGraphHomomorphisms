module

public import SymPlGH.Paper.Section14PlusPartialDenInterchange
public import SymPlGH.Paper.Section14PlusPartialSim
public import SymPlGH.Paper.Section14PlusDenEq
public import SymPlGH.Paper.Section14PlusRotDenRegroupLaws

/-!
# Expressions with prescribed codes at every lift, and their summed terms at the unit (proof of Lemma 14.36, with Lemma 14.43)

An expression with codes at every lift (`CodedE`) is an expression with a family of prescribed codes, one at each lift,
none past the arity. Composites and tensor products of them take the codes of a node with two arms, the first arm of a
tensor product at the left lift past the output of the second. Two of them are **alike** (`CodedE.Alike`) when they
have the same words and the same summed terms at the unit at every lift. Alikeness is an equivalence and a congruence
for composites and tensor products, and the interchange laws of the summed term at the unit become laws of alikeness:

* `alike_tensor_id_comp`, `alike_tensor_comp_id`: the interchange beside an identity, (1) and (2);
* `alike_whisker`: whiskering (W); `alike_free_left`: a first arm with no code (6a);
* `alike_regTrivial_right`: a second arm with no code acting trivially on the register and keeping the permutation
  of its words (6b);
* `alike_tensor_assoc`, `alike_comp_assoc`: associativity; `alike_free`: two parts with no code and equal values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators Kronecker

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d)

/-! ## Indices of reassociated words -/

theorem appendEquiv_symm_nil (u' : List (Fin n)) (dim : Fin n → ℕ) (i : WordIdx dim u') :
    (appendEquiv dim [] u').symm ((), i) = i := rfl

theorem pair_heq (dim : Fin n → ℕ) {a : Fin n} (x : Fin (dim a)) {L L' : List (Fin n)} (hL : L = L')
    {j : WordIdx dim L} {i : WordIdx dim L'} (h : HEq j i) :
    HEq ((x, j) : Fin (dim a) × WordIdx dim L) ((x, i) : Fin (dim a) × WordIdx dim L') := by
  subst hL
  cases eq_of_heq h
  rfl

/-- The index of a reassociated word is the same index. -/
theorem assocIdx_heq_coded (dim : Fin n → ℕ) (u' u'' : List (Fin n)) :
    ∀ (u : List (Fin n)) (i : WordIdx dim ((u ++ u') ++ u'')), HEq (assocIdx dim u u' u'' i) i
  | [], i => by
      apply heq_of_eq
      exact (appendEquiv dim u' u'').symm_apply_apply i
  | a :: u, (x, i) => by
      have ih := assocIdx_heq_coded dim u' u'' u i
      have h : assocIdx dim (a :: u) u' u'' (x, i) = (x, assocIdx dim u u' u'' i) := rfl
      rw [h]
      exact pair_heq dim x (List.append_assoc u u' u'').symm ih

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜] in
/-- A matrix read through index equivalences that keep every index is the same matrix. -/
theorem submatrix_heq_of_heq_coded (dim : Fin n → ℕ) (L₁ L₂ K₁ K₂ : List (Fin n)) (hL : L₁ = L₂) (hK : K₁ = K₂)
    (ev : WordIdx dim L₁ ≃ WordIdx dim L₂) (eu : WordIdx dim K₁ ≃ WordIdx dim K₂) (hev : ∀ a, HEq (ev a) a)
    (heu : ∀ a, HEq (eu a) a) (M : Matrix (Λ × WordIdx dim L₂) (Λ × WordIdx dim K₂) 𝕜) :
    HEq (M.submatrix (Equiv.prodCongr (Equiv.refl _) ev) (Equiv.prodCongr (Equiv.refl _) eu)) M := by
  subst hL hK
  have h1 : ev = Equiv.refl _ := Equiv.ext fun a => eq_of_heq (hev a)
  have h2 : eu = Equiv.refl _ := Equiv.ext fun a => eq_of_heq (heu a)
  subst h1 h2
  apply heq_of_eq
  ext p q
  rfl

/-! ## Codes of nodes -/

/-! ## Expressions with codes at every lift -/

/-- **An expression with prescribed codes at every lift**, none past its arity. -/
structure CodedE (u v : List (Fin n)) where
  e : Expr S u v
  c : Dt.H → ℕ → Option (Fin d)
  cut : ∀ ρ j, Expr.arity e ≤ j → c ρ j = none

variable {Dt}

namespace CodedE

/-- The summed term at the unit at a lift. -/
def den {u v : List (Fin n)} (x : CodedE Dt u v) (ρ : Dt.H) :
    Matrix (Dt.R.Reg × WordIdx Dt.dim v) (Dt.R.Reg × WordIdx Dt.dim u) Dt.L.K :=
  Dt.den ρ x.e (x.c ρ)

/-- A part with no prescribed code. -/
def free {u v : List (Fin n)} (e : Expr S u v) : CodedE Dt u v := ⟨e, fun _ => noCodes, fun _ _ _ => rfl⟩

/-- The identity of a word. -/
def idW (w : List (Fin n)) : CodedE Dt w w := free (Expr.id w)

/-- The composite, with the codes of a node with two arms. -/
def comp {u v w : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt v w) : CodedE Dt u w :=
  ⟨Expr.comp x.e y.e, fun ρ => nodeCodes (Expr.arity x.e) (x.c ρ) (y.c ρ), fun ρ j hj => by
    cases j with
    | zero => rfl
    | succ j =>
      have ha : Expr.arity (Expr.comp x.e y.e) = 1 + Expr.arity x.e + Expr.arity y.e := rfl
      simp only [nodeCodes]
      rw [if_neg (show ¬ j < Expr.arity x.e by omega)]
      exact y.cut ρ _ (by omega)⟩

/-- The tensor product, the first arm at the left lift past the output of the second. -/
def tensor {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v') : CodedE Dt (u ++ u') (v ++ v') :=
  ⟨Expr.tensor x.e y.e, fun ρ => nodeCodes (Expr.arity x.e) (x.c (leftLift Dt.σ v' ρ)) (y.c ρ), fun ρ j hj => by
    cases j with
    | zero => rfl
    | succ j =>
      have ha : Expr.arity (Expr.tensor x.e y.e) = 1 + Expr.arity x.e + Expr.arity y.e := rfl
      simp only [nodeCodes]
      rw [if_neg (show ¬ j < Expr.arity x.e by omega)]
      exact y.cut ρ _ (by omega)⟩

/-- Retyping along equalities of words. -/
def cast {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (x : CodedE Dt u v) : CodedE Dt u' v' :=
  hu ▸ hv ▸ x

/-- **Alike**: the same words and the same summed terms at the unit at every lift. -/
def Alike {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v') : Prop :=
  u = u' ∧ v = v' ∧ ∀ ρ, HEq (x.den ρ) (y.den ρ)

theorem Alike.refl {u v : List (Fin n)} (x : CodedE Dt u v) : x.Alike x := ⟨rfl, rfl, fun _ => HEq.rfl⟩

theorem Alike.symm {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'} (h : x.Alike y) :
    y.Alike x := ⟨h.1.symm, h.2.1.symm, fun ρ => (h.2.2 ρ).symm⟩

theorem Alike.trans {u v u' v' u'' v'' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    {z : CodedE Dt u'' v''} (h : x.Alike y) (h' : y.Alike z) : x.Alike z :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun ρ => (h.2.2 ρ).trans (h'.2.2 ρ)⟩

theorem alike_of_den {u v : List (Fin n)} {x y : CodedE Dt u v} (h : ∀ ρ, x.den ρ = y.den ρ) : x.Alike y :=
  ⟨rfl, rfl, fun ρ => heq_of_eq (h ρ)⟩

theorem den_eq_of_alike {u v : List (Fin n)} {x y : CodedE Dt u v} (h : x.Alike y) (ρ : Dt.H) :
    x.den ρ = y.den ρ := eq_of_heq (h.2.2 ρ)

theorem alike_cast {u v u' v' : List (Fin n)} (hu : u = u') (hv : v = v') (x : CodedE Dt u v) :
    (x.cast hu hv).Alike x := by
  subst hu hv
  exact Alike.refl x

/-! ### The summed terms of composites and tensor products -/

theorem den_comp {u v w : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt v w) (ρ : Dt.H) :
    (x.comp y).den ρ = y.den ρ * x.den ρ := by
  unfold den comp PTData.den
  dsimp only
  rw [partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ x.e y.e _ rfl,
    cArmL_nodeCodes x.e rfl, cArmR_nodeCodes x.e rfl, cutCodes_of_ge (x.cut ρ)]

theorem den_tensor {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v') (ρ : Dt.H) :
    (x.tensor y).den ρ =
      (denTensor (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ u' ρ)))
          (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ v' ρ)))
          (x.den (leftLift Dt.σ v' ρ)) (y.den ρ)).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim u u')) := by
  unfold den tensor PTData.den
  dsimp only
  rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ x.e y.e _ rfl,
    cArmL_nodeCodes x.e rfl, cArmR_nodeCodes x.e rfl, cutCodes_of_ge (x.cut _)]

theorem den_free {u v : List (Fin n)} (e : Expr S u v) (ρ : Dt.H) :
    (free (Dt := Dt) e).den ρ =
      conjugate (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u ρ)) (wordPassageAt Dt.σ Dt.P v (leftLift Dt.σ v ρ))
        (Expr.value Dt.dim Dt.mat e) :=
  partDen_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ e

theorem den_idW (w : List (Fin n)) (ρ : Dt.H) : (idW (Dt := Dt) w).den ρ = 1 :=
  partDen_id_noCodes Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ w

/-! ### Congruence -/

theorem Alike.comp {u v w u' v' w' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt v w} {x' : CodedE Dt u' v'}
    {y' : CodedE Dt v' w'} (hx : x.Alike x') (hy : y.Alike y') : (x.comp y).Alike (x'.comp y') := by
  obtain ⟨rfl, rfl, hx⟩ := hx
  obtain ⟨-, rfl, hy⟩ := hy
  refine alike_of_den fun ρ => ?_
  rw [den_comp, den_comp, eq_of_heq (hx ρ), eq_of_heq (hy ρ)]

theorem Alike.tensor {u v u' v' u₁ v₁ u₁' v₁' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    {x' : CodedE Dt u₁ v₁} {y' : CodedE Dt u₁' v₁'} (hx : x.Alike x') (hy : y.Alike y') :
    (x.tensor y).Alike (x'.tensor y') := by
  obtain ⟨rfl, rfl, hx⟩ := hx
  obtain ⟨rfl, rfl, hy⟩ := hy
  refine alike_of_den fun ρ => ?_
  rw [den_tensor, den_tensor, eq_of_heq (hx _), eq_of_heq (hy ρ)]

/-! ### Parts with no prescribed code -/

theorem alike_free {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') (hu : u = u') (hv : v = v')
    (h : HEq (Expr.value Dt.dim Dt.mat e) (Expr.value Dt.dim Dt.mat e')) :
    (free (Dt := Dt) e).Alike (free (Dt := Dt) e') := by
  subst hu hv
  refine alike_of_den fun ρ => ?_
  rw [den_free, den_free, eq_of_heq h]

theorem comp_free {u v w : List (Fin n)} (e : Expr S u v) (e' : Expr S v w) :
    (free (Dt := Dt) e).comp (free e') = free (Expr.comp e e') := by
  simp only [comp, free, nodeCodes_noCodes']

theorem tensor_free {u v u' v' : List (Fin n)} (e : Expr S u v) (e' : Expr S u' v') :
    (free (Dt := Dt) e).tensor (free e') = free (Expr.tensor e e') := by
  simp only [tensor, free, nodeCodes_noCodes']

theorem alike_comp_idW_left {u v : List (Fin n)} (x : CodedE Dt u v) : ((idW u).comp x).Alike x :=
  alike_of_den fun ρ => by rw [den_comp, den_idW, Matrix.mul_one]

theorem alike_comp_idW_right {u v : List (Fin n)} (x : CodedE Dt u v) : (x.comp (idW v)).Alike x :=
  alike_of_den fun ρ => by rw [den_comp, den_idW, Matrix.one_mul]

theorem alike_comp_assoc {u v w z : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt v w) (t : CodedE Dt w z) :
    ((x.comp y).comp t).Alike (x.comp (y.comp t)) :=
  alike_of_den fun ρ => by rw [den_comp, den_comp, den_comp, den_comp, Matrix.mul_assoc]

/-! ### The interchange laws -/

local notation "𝐃" => partDen Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr

/-- **(1)** The interchange beside an identity on the left. -/
theorem alike_tensor_id_comp {u u' v w : List (Fin n)} (x : CodedE Dt u' v) (y : CodedE Dt v w) :
    ((idW u).tensor (x.comp y)).Alike (((idW u).tensor x).comp ((idW u).tensor y)) :=
  alike_of_den fun ρ => partDen_tensor_id_comp Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ x.e y.e (x.c ρ) (y.c ρ)

/-- **(2)** The interchange beside an identity on the right. -/
theorem alike_tensor_comp_id {u u' v w : List (Fin n)} (x : CodedE Dt u' v) (y : CodedE Dt v w) :
    ((x.comp y).tensor (idW u)).Alike ((x.tensor (idW u)).comp (y.tensor (idW u))) :=
  alike_of_den fun ρ => partDen_tensor_comp_id Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
    Dt.complete Dt.readers_complete ρ x.e y.e (x.c (leftLift Dt.σ u ρ)) (y.c (leftLift Dt.σ u ρ))

/-- **(W)** Whiskering: the second arm first, beside the identity of the first input word. -/
theorem alike_whisker {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v') :
    (x.tensor y).Alike (((idW u).tensor y).comp (x.tensor (idW v'))) :=
  alike_of_den fun ρ => by
    have h := partDen_tensor_eq_whisker Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
      Dt.complete Dt.readers_complete ρ x.e y.e (x.c (leftLift Dt.σ v' ρ)) (y.c ρ)
    rw [cutCodes_of_ge (y.cut ρ)] at h
    exact h

/-- **(6a)** A first arm with no prescribed code moves first. -/
theorem alike_free_left {u v u' v' : List (Fin n)} (f : Expr S u v) (y : CodedE Dt u' v') :
    ((free f).tensor y).Alike (((free f).tensor (idW u')).comp ((idW v).tensor y)) :=
  alike_of_den fun ρ => by
    have h := partDen_tensor_free_left Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
      Dt.complete Dt.readers_complete ρ f y.e (y.c ρ)
    simp only [den, comp, tensor, free, idW, PTData.den, nodeCodes_noCodes']
    exact h

variable {Y V Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] [Fintype Y'] [DecidableEq Y'] in
/-- A map acting trivially on the register commutes with every map carried beside it. -/
theorem denFacK_comm_regTrivial {V' : Type} [Fintype V'] [DecidableEq V']
    (T : Matrix (V × Dt.R.Reg) (Y × Dt.R.Reg) Dt.L.K) (A : Matrix V' Y' Dt.L.K) :
    denFacK (W := V') T * denFacM (Y := Y) ((1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ A) =
      denFacM (Y := V) ((1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ A) * denFacK (W := Y') T := by
  ext ⟨⟨v, s⟩, w⟩ ⟨⟨y, s'⟩, w'⟩
  simp only [Matrix.mul_apply, denFacK, denFacM, Matrix.of_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  ring

/-- **(6b)** A second arm with no prescribed code, acting trivially on the register and keeping the permutation of its
words, moves after the first. -/
theorem alike_regTrivial_right {u v u' v' : List (Fin n)} (x : CodedE Dt u v) (g : Expr S u' v')
    (hperm : wordPerm Dt.σ u' = wordPerm Dt.σ v')
    (hreg : ∀ ρ, Dt.den ρ g (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat g) :
    (x.tensor (free g)).Alike ((x.tensor (idW u')).comp ((idW v).tensor (free g))) :=
  alike_of_den fun ρ => by
    have hl : leftLift Dt.σ v' ρ = leftLift Dt.σ u' ρ := by simp [leftLift, hperm]
    have h := partDen_tensor_comm_left Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr
      Dt.complete Dt.readers_complete ρ x.e g (x.c (leftLift Dt.σ u' ρ)) noCodes hperm
      (by
        have hr := hreg ρ
        unfold PTData.den at hr
        rw [show (noCodes : ℕ → Option (Fin d)) = fun _ => none from rfl, hr]
        exact denFacK_comm_regTrivial _ _)
    simp only [nodeCodes_noCodes'] at h
    simp only [den, comp, tensor, free, idW, PTData.den, nodeCodes_noCodes', hl]
    exact h

/-- **(5)** Associativity of the tensor product. -/
theorem alike_tensor_assoc {u v u' v' u'' v'' : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt u' v')
    (z : CodedE Dt u'' v'') : ((x.tensor y).tensor z).Alike (x.tensor (y.tensor z)) := by
  refine ⟨List.append_assoc _ _ _, List.append_assoc _ _ _, fun ρ => ?_⟩
  have h := partDen_tensor_assoc Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete
    Dt.readers_complete ρ x.e y.e z.e (x.c (leftLift Dt.σ v' (leftLift Dt.σ v'' ρ))) (y.c (leftLift Dt.σ v'' ρ))
    (z.c ρ)
  have hx : x.c (leftLift Dt.σ (v' ++ v'') ρ) = x.c (leftLift Dt.σ v' (leftLift Dt.σ v'' ρ)) := by
    rw [leftLift_append]
  change 𝐃 ρ _ (nodeCodes _ (nodeCodes _ (x.c (leftLift Dt.σ v' (leftLift Dt.σ v'' ρ)))
    (y.c (leftLift Dt.σ v'' ρ))) (z.c ρ)) = _ at h
  unfold den tensor PTData.den
  dsimp only
  rw [h, hx]
  exact submatrix_heq_of_heq_coded Dt.dim _ _ _ _ (List.append_assoc _ _ _) (List.append_assoc _ _ _) _ _
    (assocIdx_heq_coded Dt.dim _ _ _) (assocIdx_heq_coded Dt.dim _ _ _) _

/-! ### Identities and whiskers -/

/-- The identity of a concatenation is the tensor product of the identities. -/
theorem alike_idW_tensor (a b : List (Fin n)) : ((idW (Dt := Dt) a).tensor (idW b)).Alike (idW (Dt := Dt) (a ++ b)) := by
  unfold idW
  rw [tensor_free]
  refine alike_free _ _ rfl rfl (heq_of_eq ?_)
  simp only [Expr.value, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Two identities beside a map on its left merge. -/
theorem alike_idW_left_merge {u v : List (Fin n)} (a b : List (Fin n)) (x : CodedE Dt u v) :
    ((idW a).tensor ((idW b).tensor x)).Alike ((idW (a ++ b)).tensor x) :=
  (alike_tensor_assoc _ _ _).symm.trans ((alike_idW_tensor a b).tensor (Alike.refl x))

/-- Two identities beside a map on its right merge. -/
theorem alike_idW_right_merge {u v : List (Fin n)} (b c : List (Fin n)) (x : CodedE Dt u v) :
    ((x.tensor (idW b)).tensor (idW c)).Alike (x.tensor (idW (b ++ c))) :=
  (alike_tensor_assoc _ _ _).trans ((Alike.refl x).tensor (alike_idW_tensor b c))

/-- **A map whiskered by identities on both sides.** -/
def wh {u v : List (Fin n)} (p q : List (Fin n)) (x : CodedE Dt u v) : CodedE Dt (p ++ (u ++ q)) (p ++ (v ++ q)) :=
  (idW p).tensor (x.tensor (idW q))

theorem Alike.wh {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {x' : CodedE Dt u' v'} (p q : List (Fin n))
    (h : x.Alike x') : (x.wh p q).Alike (x'.wh p q) :=
  (Alike.refl _).tensor (h.tensor (Alike.refl _))

theorem alike_wh_words {u v : List (Fin n)} (x : CodedE Dt u v) {p q p' q' : List (Fin n)} (hp : p = p') (hq : q = q') :
    (x.wh p q).Alike (x.wh p' q') := by
  subst hp hq
  exact Alike.refl _

/-- **Whiskers compose.** -/
theorem alike_wh_wh {u v : List (Fin n)} (x : CodedE Dt u v) (p q p' q' : List (Fin n)) :
    ((x.wh p' q').wh p q).Alike (x.wh (p ++ p') (q' ++ q)) := by
  unfold wh
  have h1 : (((idW p').tensor (x.tensor (idW q'))).tensor (idW q)).Alike
      ((idW p').tensor (x.tensor (idW (q' ++ q)))) :=
    (alike_tensor_assoc _ _ _).trans ((Alike.refl _).tensor (alike_idW_right_merge q' q x))
  exact ((Alike.refl (idW p)).tensor h1).trans (alike_idW_left_merge p p' _)

/-- **A whiskered composite is the composite of the whiskered maps.** -/
theorem alike_wh_comp {u v w : List (Fin n)} (x : CodedE Dt u v) (y : CodedE Dt v w) (p q : List (Fin n)) :
    ((x.comp y).wh p q).Alike ((x.wh p q).comp (y.wh p q)) := by
  unfold wh
  exact ((Alike.refl (idW p)).tensor (alike_tensor_comp_id x y)).trans (alike_tensor_id_comp _ _)

/-- **The interchange of a map with a part on its left and a part acting trivially on the register on its right**,
both with no prescribed code, the right part keeping the permutation of its words. -/
theorem alike_interchange {p p' q q' x x' : List (Fin n)} (m : CodedE Dt x x') (k₁ : Expr S p p') (k₂ : Expr S q q')
    (hperm : wordPerm Dt.σ q = wordPerm Dt.σ q')
    (hreg : ∀ ρ, Dt.den ρ k₂ (fun _ => none) = (1 : Matrix Dt.R.Reg Dt.R.Reg Dt.L.K) ⊗ₖ Expr.value Dt.dim Dt.mat k₂) :
    ((m.wh p q).comp ((free k₁).tensor ((idW x').tensor (free k₂)))).Alike
      (((free k₁).tensor ((idW x).tensor (free k₂))).comp (m.wh p' q')) := by
  unfold wh
  have hb : (((idW p).tensor (m.tensor (idW q))).comp ((free k₁).tensor ((idW x').tensor (free k₂)))).Alike
      ((free k₁).tensor (m.tensor (free k₂))) := by
    refine ((Alike.refl _).comp (alike_whisker (free k₁) ((idW x').tensor (free k₂)))).trans ?_
    refine (alike_comp_assoc _ _ _).symm.trans ?_
    refine ((alike_tensor_id_comp _ _).symm.comp (Alike.refl _)).trans ?_
    refine (((Alike.refl (idW p)).tensor (alike_regTrivial_right m k₂ hperm hreg).symm).comp (Alike.refl _)).trans ?_
    exact (alike_whisker (free k₁) (m.tensor (free k₂))).symm
  refine hb.trans ?_
  refine (alike_free_left k₁ (m.tensor (free k₂))).trans ?_
  refine ((Alike.refl _).comp ((Alike.refl (idW p')).tensor (alike_whisker m (free k₂)))).trans ?_
  refine ((Alike.refl _).comp (alike_tensor_id_comp _ _)).trans ?_
  refine (alike_comp_assoc _ _ _).symm.trans ?_
  exact (alike_free_left k₁ ((idW x).tensor (free k₂))).symm.comp (Alike.refl _)

end CodedE

end SymPlGH.Paper.Section14Record
