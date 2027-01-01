module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairShape
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreRoute

/-!
# The opened points of the code letter on the fibre over the pairs

See Lemmas 17.16 and 17.27.

The code letter has no fibre between the two labels of a pair, so on the fibre over the pairs its fibre is that at the
first label of the pair, and the opened points of the regular fibre at the first labels of the pairs are opened points
there (`pairCodeFibre`). The fermion of a code point is trivial, so a joined vector of an opened point and a vector of
a word is, at each exponent, the joined vector on the regular fibre (`pairCode_join`); the components of a vector along
the opened points are its components on the regular fibre exponent by exponent (`pair_code_comp`), and so are the
components of the fibre of a generated map (`pair_code_comp_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Unique

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {D : ℕ}

/-- **The components along the opened points of a sum of joined opened points are its vectors.** -/
theorem codeComp_sum_joined (C : CodeFibre Φ D) {X : Word (Option ι)} (a c : J₀) (y : Fin D → Φ.Idx X a c → ℂ)
    (i : Fin D) :
    codeComp C a c i (∑ j, Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
      (I₂ := fun m => Φ.Idx X m c) a (C.pv a j) (y j)) = y i := by
  funext k
  have hJ : (Φ.J codeLetter X a c)ᴴ *ᵥ (∑ j, Φ.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m)
      (I₂ := fun m => Φ.Idx X m c) a (C.pv a j) (y j)) =
      ∑ j, relTensorVec (I₁ := fun m => Φ.Idx codeLetter a m) (I₂ := fun m => Φ.Idx X m c) a (C.pv a j) (y j) := by
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_mulVec, (Φ.j_unitary codeLetter X a c).1, one_mulVec]
  simp only [codeComp, hJ, Finset.sum_apply, relTensorVec, dite_true]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, C.pv_orthonormal]
  simp

end Unique

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₀ : PlainPalette R.pairFibre line neutral evenSort reader)
  (Pr : PlainPalette R.toRegularFibre line neutral evenSort reader) {D : ℕ} (Cr : CodeFibre Pr.fibre D)

/-- The code letter has no fibre between the two labels of a pair. -/
theorem code_partner_isEmpty (Cr : CodeFibre Pr.fibre D) (a : J₀) : IsEmpty (R.Idx codeLetter (a, false) (a, true)) :=
  Cr.neutral (a, false) (a, true) (by simp)

/-- **The opened points of the code letter on the fibre over the pairs**: those of the regular fibre at the first
labels of the pairs. -/
def pairCodeFibre : CodeFibre P₀.fibre D where
  neutral a b hab := ⟨fun p => (Cr.neutral (a, false) (b, p.1) (by simp [hab])).false p.2⟩
  pv a i p := match p with
    | ⟨false, k⟩ => Cr.pv (a, false) i k
    | ⟨true, _⟩ => 0
  pv_orthonormal a i j := by
    erw [Fintype.sum_sigma, Fintype.sum_bool]
    have := code_partner_isEmpty R Pr Cr a
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    exact Cr.pv_orthonormal (a, false) i j
  pv_card a := by
    rw [show Fintype.card (P₀.fibre.Idx codeLetter a a) =
        Fintype.card (R.Idx codeLetter (a, false) (a, false)) + Fintype.card (R.Idx codeLetter (a, false) (a, true))
      from R.card_fermionIdx codeLetter a a]
    have := code_partner_isEmpty R Pr Cr a
    rw [Fintype.card_eq_zero (α := R.Idx codeLetter (a, false) (a, true)), add_zero]
    exact Cr.pv_card (a, false)

/-- **A joined vector of an opened point on the fibre over the pairs** is, at each exponent, the joined vector on the
regular fibre. -/
theorem pairCode_join {X : Word (Option ι)} (a c : J₀) (j : Fin D) (y : P₀.fibre.Idx X a c → ℂ) (u : Bool) :
    (fun o => (P₀.fibre.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => P₀.fibre.Idx codeLetter a m)
        (I₂ := fun m => P₀.fibre.Idx X m c) a ((pairCodeFibre R P₀ Pr Cr).pv a j) y) ⟨u, o⟩) =
      Pr.fibre.J codeLetter X (a, false) (c, u) *ᵥ relTensorVec (I₁ := fun m => Pr.fibre.Idx codeLetter (a, false) m)
        (I₂ := fun m => Pr.fibre.Idx X m (c, u)) (a, false) (Cr.pv (a, false) j) (fun o => y ⟨u, o⟩) := by
  erw [R.fermionJ_mulVec', Fintype.sum_bool]
  have h0 : (fun i => (pairCodeFibre R P₀ Pr Cr).pv a j ⟨true, i⟩) = 0 := by
    have := code_partner_isEmpty R Pr Cr a
    funext i
    exact isEmptyElim i
  erw [h0, RegularFermionFibre.relTensorVec_zero_left, mulVec_zero, zero_add]
  simp only [RegularFermionFibre.moveBy]
  erw [one_mulVec]
  rfl

/-- **The components along the opened points on the fibre over the pairs** are those on the regular fibre, exponent
by exponent. -/
theorem pair_code_comp {X : Word (Option ι)} (a c : J₀) (i : Fin D) (v : P₀.fibre.Idx (.tensor codeLetter X) a c → ℂ)
    (s : Bool) (k : R.Idx X (a, false) (c, s)) :
    codeComp (pairCodeFibre R P₀ Pr Cr) a c i v ⟨s, k⟩ = codeComp Cr (a, false) (c, s) i (fun o => v ⟨s, o⟩) k := by
  let y : Fin D → P₀.fibre.Idx X a c → ℂ := fun j p => codeComp Cr (a, false) (c, p.1) j (fun o => v ⟨p.1, o⟩) p.2
  have hv : v = ∑ j, P₀.fibre.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => P₀.fibre.Idx codeLetter a m)
      (I₂ := fun m => P₀.fibre.Idx X m c) a ((pairCodeFibre R P₀ Pr Cr).pv a j) (y j) := by
    funext ⟨u, o⟩
    erw [Finset.sum_apply]
    have e := congrFun (codeLeft_expand (C := Cr) (a, false) (c, u) (fun o => v ⟨u, o⟩)) o
    refine e.trans ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (congrFun (pairCode_join R P₀ Pr Cr a c j (y j) u) o).symm
  have e := codeComp_sum_joined (pairCodeFibre R P₀ Pr Cr) a c y i
  rw [← hv] at e
  rw [e]

/-- **The components of the fibre of a generated map along the opened points on the fibre over the pairs** are those
on the regular fibre, block by block in the exponent. -/
theorem pair_code_comp_of {X Y : Word (Option ι)} (rd : F.homSpan X (.tensor codeLetter Y)) (a c : J₀) (i : Fin D) :
    codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c i = R.liftPair (fun a c => codeCompOf Cr rd a c i) a c := by
  refine Matrix.ext_of_mulVec_single fun p => ?_
  funext ⟨s, k⟩
  erw [codeCompOf_mulVec, pair_code_comp]
  refine Eq.trans ?_ (R.liftPair_apply_mulVec _ a c _ s k).symm
  rw [codeCompOf_mulVec]
  congr 1
  exact R.fermionMap_mulVec rd a c _ s

/-- The fibre of a generated map on the fibre over the pairs, at an exponent. -/
theorem pairMap_apply {X Y : Word (Option ι)} (g : F.homSpan X Y) (a c : J₀) (w : P₀.fibre.Idx X a c → ℂ) (u : Bool)
    (o : R.Idx Y (a, false) (c, u)) :
    (P₀.fibre.map g a c *ᵥ w) ⟨u, o⟩ = (Pr.fibre.map g (a, false) (c, u) *ᵥ fun o => w ⟨u, o⟩) o :=
  congrFun (R.fermionMap_mulVec g a c w u) o

/-- **The opened points pass the move of the fermion**: at the second label of a pair they are the moved points of
the first. -/
def PointsMove : Prop :=
  ∀ (c : J₀) (i : Fin D), R.move codeLetter (c, false) (c, false) *ᵥ Cr.pv (c, false) i = Cr.pv (c, true) i

/-- The code letter has no fibre between distinct pair labels. -/
theorem pair_isEmpty_ne (Cr : CodeFibre Pr.fibre D) {X : Word (Option ι)} (hX : X = codeLetter) (c : J₀) {s u : Bool}
    (h : s ≠ u) :
    IsEmpty (R.Idx X (c, s) (c, u)) := by
  subst hX
  exact Cr.neutral (c, s) (c, u) (by simp [h])

/-- **The move of the first factor's fermion carries the opened points to the opened points.** -/
theorem moveBy_pv (hmv : PointsMove R Pr Cr) (c : J₀) (i : Fin D) (s u : Bool) (h : s = u) :
    (fun j => (R.moveBy codeLetter c (c, s) *ᵥ (pairCodeFibre R P₀ Pr Cr).pv c i) ⟨u, j⟩) =
      h ▸ Cr.pv (c, s) i := by
  subst h
  cases s with
  | false =>
    simp only [RegularFermionFibre.moveBy]
    erw [one_mulVec]
    rfl
  | true =>
    funext j
    simp only [RegularFermionFibre.moveBy]
    rw [RegularFermionFibre.moveBlock_mulVec_true]
    exact congrFun (hmv c i) j

/-- **A joined vector of a vector of a word and an opened point on the fibre over the pairs** is, at each exponent,
the joined vector on the regular fibre with the opened point at the moved label. -/
theorem pairCode_join_right (hmv : PointsMove R Pr Cr) {X : Word (Option ι)} (a c : J₀) (j : Fin D)
    (v : P₀.fibre.Idx X a c → ℂ) (u : Bool) :
    (fun o => (P₀.fibre.J X codeLetter a c *ᵥ relTensorVec (I₁ := fun m => P₀.fibre.Idx X a m)
        (I₂ := fun m => P₀.fibre.Idx codeLetter m c) c v ((pairCodeFibre R P₀ Pr Cr).pv c j)) ⟨u, o⟩) =
      Pr.fibre.J X codeLetter (a, false) (c, u) *ᵥ relTensorVec (I₁ := fun m => Pr.fibre.Idx X (a, false) m)
        (I₂ := fun m => Pr.fibre.Idx codeLetter m (c, u)) (c, u) (fun o => v ⟨u, o⟩) (Cr.pv (c, u) j) := by
  erw [R.fermionJ_mulVec']
  rw [Fintype.sum_eq_single u]
  · erw [moveBy_pv R P₀ Pr Cr hmv c j u u rfl]
  · intro s hs
    have : IsEmpty (R.Idx codeLetter (c, s) (c, u)) := pair_isEmpty_ne R Pr Cr rfl c hs
    have h0 : (fun k => (R.moveBy codeLetter c (c, s) *ᵥ (pairCodeFibre R P₀ Pr Cr).pv c j) ⟨u, k⟩) = 0 := by
      funext k
      exact isEmptyElim k
    erw [h0, RegularFermionFibre.relTensorVec_zero_right, mulVec_zero]

/-- Joining with the opened points of the code letter over pairs. -/
theorem pairCode_join_apply {X : Word (Option ι)} (a c : J₀) (j : Fin D) (y : P₀.fibre.Idx X a c → ℂ) (u : Bool)
    (o : R.Idx (.tensor codeLetter X) (a, false) (c, u)) :
    (P₀.fibre.J codeLetter X a c *ᵥ relTensorVec (I₁ := fun m => P₀.fibre.Idx codeLetter a m)
        (I₂ := fun m => P₀.fibre.Idx X m c) a ((pairCodeFibre R P₀ Pr Cr).pv a j) y) ⟨u, o⟩ =
      (Pr.fibre.J codeLetter X (a, false) (c, u) *ᵥ relTensorVec (I₁ := fun m => Pr.fibre.Idx codeLetter (a, false) m)
        (I₂ := fun m => Pr.fibre.Idx X m (c, u)) (a, false) (Cr.pv (a, false) j) (fun o => y ⟨u, o⟩)) o :=
  congrFun (pairCode_join R P₀ Pr Cr a c j y u) o

/-- The odd part of the opened points of the code letter vanishes. -/
theorem pairCode_pv_true_eq (c : J₀) (i : Fin D) :
    (fun k => (pairCodeFibre R P₀ Pr Cr).pv c i ⟨true, k⟩) = 0 := by
  have := code_partner_isEmpty R Pr Cr c
  funext k
  exact isEmptyElim k

/-- **The code maps literal at the opened points of the regular fibre are literal at those of the fibre over the
pairs** when the opened points pass the move. -/
theorem pair_ops_literal (hmv : PointsMove R Pr Cr) {O : CodeOps F} (hO : OpsLiteral Cr O) :
    OpsLiteral (pairCodeFibre R P₀ Pr Cr) O where
  crossKY y a c i v := by
    funext ⟨u, o⟩
    rw [pairMap_apply R P₀ Pr]
    erw [pairCode_join R P₀ Pr Cr a c i v u, hO.crossKY y (a, false) (c, u) i (fun o => v ⟨u, o⟩)]
    exact (congrFun (pairCode_join_right R P₀ Pr Cr hmv a c i v u) o).symm
  crossKK a i j := by
    funext ⟨u, o⟩
    rw [pairMap_apply R P₀ Pr, pairCode_join_apply R P₀ Pr Cr a a j _ u o]
    erw [pairCode_join R P₀ Pr Cr a a i _ u]
    cases u with
    | false => exact congrFun (hO.crossKK (a, false) i j) o
    | true =>
      erw [pairCode_pv_true_eq, RegularFermionFibre.relTensorVec_zero_right,
        RegularFermionFibre.relTensorVec_zero_right, mulVec_zero, mulVec_zero]
  copy a i := by
    funext ⟨u, o⟩
    rw [pairMap_apply R P₀ Pr, pairCode_join_apply R P₀ Pr Cr a a i _ u o]
    cases u with
    | false => exact congrFun (hO.copy (a, false) i) o
    | true =>
      erw [pairCode_pv_true_eq, RegularFermionFibre.relTensorVec_zero_right, mulVec_zero, mulVec_zero]
  counit a i := by
    funext ⟨u, o⟩
    rw [pairMap_apply R P₀ Pr]
    cases u with
    | false =>
      refine (congrFun (hO.counit (a, false) i) o).trans ?_
      have e : P₀.fibre.unitPt a = ⟨false, Pr.fibre.unitPt (a, false)⟩ := rfl
      rw [e, Pi.single_apply, Pi.single_apply]
      simp only [Sigma.mk.inj_iff, heq_iff_eq, true_and]
    | true =>
      have : IsEmpty (R.Idx .empty (a, false) (a, true)) := by
        rw [← Fintype.card_eq_zero_iff, R.unit_dim]
        simp
      exact isEmptyElim o

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
