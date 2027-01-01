module

public import SymPlGH.Paper.Standalone.MatchgateBoolean
public import SymPlGH.Hardness.Sorted.CyclesUndo
public import SymPlGH.Hardness.Sorted.CyclesAccess

/-!
# Tied matchgate Walsh form and matchgate product form

Theorem 27.1. The hard side of Cycles states its conclusion for complex tensors on
lists of cube labels (`Cycles.ProdMG` of the list transform `Cycles.walshL`); the tractable
side reads signatures of a presentation (`HasTiedMatchgateWalshForm`). The two agree on the
tensor of a signature (`hasTiedMatchgateWalshForm_map_iff_prodMG`).

Equalities of every arity have tied matchgate Walsh form, with every `ψ_g` twice the
even-parity signature (`hasTiedMatchgateWalshForm_equality`): the Walsh transform of the
equality of positive arity is `2^e` on the tuples of characters with sum zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Standalone

open PlanarHom.Boolean (Cube)
open SymPlGH.Statement SymPlGH.Bridge
open SymPlGH.Hardness.Sorted

variable {d e : ℕ} {G : Type}

theorem booleanCharacter_eq_character (a x : Cube e) :
    SymPlGH.Core.booleanCharacter (K := ℂ) a x = character a x := by
  unfold SymPlGH.Core.booleanCharacter character
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> cases x i <;> rfl

theorem colSet_ofFn {n : ℕ} (a : Fin n → Cube e) (i : Fin e) :
    Cycles.colSet n (List.ofFn a) i = bitLegs a i := by
  ext k
  simp [Cycles.colSet, bitLegs, List.getD_eq_getElem?_getD]

/-- The list transform of the tensor of a signature is its Walsh transform. -/
theorem walshL_signatureTensor {K : Type} [Field K] (emb : K →+* ℂ) (cube : Fin d ≃ Cube e)
    (σ : SymPlGH.Statement.Signature K d) (a : Fin σ.arity → Cube e) :
    Cycles.walshL (List.ofFn a) (Cycles.signatureTensor emb cube σ) = walsh cube (σ.map emb) a := by
  rw [Cycles.walshL_ofFn]
  unfold Cycles.walsh walsh
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) cube) _ _ fun x => ?_).symm
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    booleanCharacter_eq_character]
  congr 1
  unfold Cycles.signatureTensor
  rw [dite_true_of (List.length_ofFn)]
  simp [Signature.map]

/-- **The two readings of Cycles (1) agree**: a signature, read through a complex embedding, has
tied matchgate Walsh form iff the Walsh transform of its tensor on lists of cube labels has
matchgate product form. -/
theorem hasTiedMatchgateWalshForm_map_iff_prodMG {K : Type} [Field K] (emb : K →+* ℂ)
    (group : Fin e → G) (cube : Fin d ≃ Cube e) (σ : SymPlGH.Statement.Signature K d) :
    HasTiedMatchgateWalshForm group cube (σ.map emb) ↔
      Cycles.ProdMG group σ.arity
        (fun as => Cycles.walshL as (Cycles.signatureTensor emb cube σ)) := by
  constructor
  · rintro ⟨c, ψ, hψ, hform⟩
    refine ⟨c, ψ, hψ, fun as has => ?_⟩
    let a : Fin σ.arity → Cube e := fun k => as[k.val]'(by rw [has]; exact k.isLt)
    have has' : List.ofFn a = as := by
      apply List.ext_get (by simp [has])
      intro k h1 h2
      simp [a]
    rw [← has']
    refine (walshL_signatureTensor emb cube σ a).trans ((hform a).trans ?_)
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrArg _ (colSet_ofFn a i).symm
  · rintro ⟨c, ψ, hψ, hform⟩
    refine ⟨c, ψ, hψ, fun a => ?_⟩
    have h := hform (List.ofFn a) (List.length_ofFn)
    refine (walshL_signatureTensor emb cube σ a).symm.trans (h.trans ?_)
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrArg _ (colSet_ofFn a i)

theorem prod_boolSign_and {n : ℕ} (a : Fin n → Cube e) (i : Fin e) (t : Bool) :
    ∏ j, boolSign (K := ℂ) (a j i && t) =
      if t then (-1) ^ (bitLegs a i).card else 1 := by
  cases t
  · simp [boolSign]
  · simp only [Bool.and_true, ite_true, boolSign, bitLegs]
    rw [Finset.prod_ite]
    simp

/-- The equality of positive arity has Walsh transform `∏_i 2 [|S_i| even]`. -/
theorem walsh_equality (cube : Fin d ≃ Cube e) (s : SymPlGH.Statement.Signature ℂ d)
    (hs : IsEqualitySignature s) (hn : 0 < s.arity) (a : Fin s.arity → Cube e) :
    walsh cube s a = ∏ i, if Even (bitLegs a i).card then (2 : ℂ) else 0 := by
  have hs' : ∀ x, s.table x = if ∀ j k, x j = x k then 1 else 0 := hs
  unfold walsh
  simp_rw [hs']
  have hconst (x : Fin s.arity → Fin d) : (if ∀ j k, x j = x k then (1 : ℂ) else 0) =
      ∑ z : Fin d, if x = fun _ => z then 1 else 0 := by
    by_cases hx : ∀ j k, x j = x k
    · rw [ite_true_of hx, Finset.sum_eq_single (x ⟨0, hn⟩)]
      · rw [ite_true_of (funext fun j => hx j _)]
      · intro z _ hz
        refine ite_false_of (fun h => hz ?_) _ _
        rw [h]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_false_of hx]
      refine (Finset.sum_eq_zero fun z _ => ite_false_of (fun h => hx ?_) _ _).symm
      intro j k
      rw [h]
  simp_rw [hconst, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_equiv cube (fun z => ∏ j, character (K := ℂ) (a j) (cube z))
    (fun y => ∏ j, character (K := ℂ) (a j) y) (fun _ => rfl)]
  unfold character
  simp_rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin s.arity))) (t := Finset.univ)]
  simp_rw [prod_boolSign_and]
  refine (Fintype.prod_sum (fun i (t : Bool) =>
    if t = true then (-1 : ℂ) ^ (bitLegs a i).card else 1)).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  rcases Nat.even_or_odd (bitLegs a i).card with he | ho
  · simp only [ite_true, he.neg_one_pow, he]
    norm_num
  · simp only [ite_true, ho.neg_one_pow, Nat.not_even_iff_odd.mpr ho, ite_false]
    norm_num

/-- **Equalities have tied matchgate Walsh form**, with every `ψ_g` twice the even-parity
signature. -/
theorem hasTiedMatchgateWalshForm_equality (group : Fin e → G) (cube : Fin d ≃ Cube e)
    (s : SymPlGH.Statement.Signature ℂ d) (hs : IsEqualitySignature s) :
    HasTiedMatchgateWalshForm group cube s := by
  rcases Nat.eq_zero_or_pos s.arity with h0 | hn
  · obtain ⟨n, t⟩ := s
    change n = 0 at h0
    subst h0
    refine ⟨1, fun _ _ => 1, fun _ => caiFuMatchgateIdentities_fin_zero _, fun a => ?_⟩
    unfold walsh
    rw [Finset.sum_eq_single (fun i => i.elim0)]
    · have hs' : ∀ x, t x = if ∀ j k, x j = x k then 1 else 0 := hs
      change t _ * _ = _
      rw [hs']
      simp
    · intro x _ hx
      exact absurd (funext fun i => i.elim0) hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine ⟨1, fun _ S => if Even S.card then 2 else 0, fun _ => ?_, fun a => ?_⟩
    · exact caiFuMatchgateIdentities_evenParity _
    · rw [walsh_equality cube s hs hn, one_mul]

theorem isEqualitySignature_map {K : Type} [Field K] (emb : K →+* ℂ)
    {σ : SymPlGH.Statement.Signature K d} (h : IsEqualitySignature σ) :
    IsEqualitySignature (σ.map emb) := by
  intro x
  have hx := h x
  show emb (σ.table x) = _
  rw [hx]
  by_cases hc : ∀ j k : Fin σ.arity, x j = x k
  · rw [ite_true_of hc, map_one]
    exact (ite_true_of hc _ _).symm
  · rw [ite_false_of hc, map_zero]
    exact (ite_false_of hc _ _).symm

end SymPlGH.Paper.Standalone
