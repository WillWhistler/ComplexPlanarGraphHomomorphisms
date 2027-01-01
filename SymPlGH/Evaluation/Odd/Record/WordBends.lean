module

public import SymPlGH.Evaluation.Odd.Record.BendingValue
public import SymPlGH.Evaluation.Odd.Record.ExprMirror

@[expose] public section

attribute [local simp] Function.swap

/-!
# Genuine cups and caps of words

Lemma 15.23 (the adjoint of a diagram is its reflection with the outputs bent to inputs
by the genuine cups and caps), Lemma 13.25. Over a coupon signature with a cup `[] → [aᵛ, a]` and a cap
`[a, aᵛ] → []` for every letter, both genuine (the coordinate pairings `[y = x]`, a letter and its dual having the
same dimension), the nested cups of a word `w` (`cupW`, `[] → wᵛ w`) pair every coordinate of `w` with the
reversed coordinate of `wᵛ` (`pairing_cupW`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Bend

open SymPlGH.Evaluation.Odd.Record Matrix
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} {dim : Fin n → ℕ} (dual : Fin n → Fin n)
  (hd : ∀ a, dim (dual a) = dim a)

/-- The coordinate of the dual letter. -/
def dualC (c : Coord dim) : Coord dim := ⟨dual c.1, Fin.cast (hd c.1).symm c.2⟩

/-- The reversed dual list of coordinates. -/
def revC (cs : List (Coord dim)) : List (Coord dim) := (cs.map (dualC dual hd)).reverse

/-- Reversing coordinates keeps the length. -/
theorem length_revC (cs : List (Coord dim)) : (revC dual hd cs).length = cs.length := by
  simp [revC]

/-- **The reversed tuple of a word in coordinates** is the reversed dual list. -/
theorem coordList_dualRevIdx : ∀ (w : List (Fin n)) (x : WordIdx dim w),
    coordList dim (dualRev dual w) (dualRevIdx dim dual hd w x) = revC dual hd (coordList dim w x)
  | [], _ => rfl
  | a :: w, x => by
    change coordList dim (dualRev dual w ++ [dual a]) ((appendEquiv dim (dualRev dual w) [dual a]).symm
      (dualRevIdx dim dual hd w x.2, (Fin.cast (hd a).symm x.1, ()))) = _
    rw [coordList_append, Equiv.apply_symm_apply, coordList_dualRevIdx w x.2]
    simp [revC, coordList, dualC]

variable {𝕜 : Type} [CommRing 𝕜] (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) 𝕜)
  (cupL : ∀ a, Expr S [] [dual a, a])

/-- **The nested cups of a word**: `[] → wᵛ w`, the innermost cup on the first letter. -/
def cupW : ∀ w : List (Fin n), Expr S [] (dualRev dual w ++ w)
  | [] => Expr.id []
  | a :: w => castExpr rfl (by simp [dualRev])
      (Expr.comp (castExpr rfl (by simp) (cupW w) : Expr S [] (dualRev dual w ++ [] ++ w))
        (Expr.tensor (Expr.tensor (Expr.id (dualRev dual w)) (cupL a)) (Expr.id w)))

/-- The reversed dual of a word has its length. -/
theorem length_dualRev (w : List (Fin n)) : (dualRev dual w).length = w.length := by
  rw [dualRev_eq]; simp

/-- Reversing `c :: cs` puts the dual of `c` at the end. -/
theorem revC_cons (c : Coord dim) (cs : List (Coord dim)) :
    revC dual hd (c :: cs) = revC dual hd cs ++ [dualC dual hd c] := by
  simp [revC]

/-- **The nested genuine cups pair every coordinate with its reversed dual coordinate.** -/
theorem pairing_cupW
    (hcup : ∀ a (y₁ : Fin (dim (dual a))) (y₂ : Fin (dim a)),
      Expr.value dim mat (cupL a) (y₁, y₂, ()) () = if y₁ = Fin.cast (hd a).symm y₂ then 1 else 0) :
    ∀ (w : List (Fin n)) (Φ : List (Coord dim) → 𝕜),
      pairing mat (cupW dual cupL w) Φ =
        ∑ x : WordIdx dim w, Φ (revC dual hd (coordList dim w x) ++ coordList dim w x)
  | [], Φ => by
    change ∑ y : Unit, (1 : Matrix Unit Unit 𝕜) y () * Φ (coordList dim [] y) = ∑ _x : Unit, Φ ([] ++ [])
    simp [coordList]
  | a :: w, Φ => by
    unfold cupW
    rw [pairing_castExpr_cod, pairing_insert, pairing_castExpr_cod, pairing_cupW hcup w]
    have hL : (dualRev dual w).length = w.length := length_dualRev dual w
    have key : ∀ x : WordIdx dim w,
        (∑ b : WordIdx dim [dual a, a], mapFn mat (cupL a) (coordList dim [dual a, a] b)
          (((revC dual hd (coordList dim w x) ++ coordList dim w x).drop (dualRev dual w).length).take
            ([] : List (Fin n)).length) *
          Φ ((revC dual hd (coordList dim w x) ++ coordList dim w x).take (dualRev dual w).length ++
            coordList dim [dual a, a] b ++
              (revC dual hd (coordList dim w x) ++ coordList dim w x).drop
                ((dualRev dual w).length + ([] : List (Fin n)).length))) =
        ∑ i : Fin (dim a), Φ (revC dual hd (coordList dim w x) ++ [dualC dual hd ⟨a, i⟩, ⟨a, i⟩] ++
          coordList dim w x) := by
      intro x
      have hx : (revC dual hd (coordList dim w x)).length = (dualRev dual w).length := by
        rw [length_revC, length_coordList, hL]
      have e1 : (revC dual hd (coordList dim w x) ++ coordList dim w x).take (dualRev dual w).length =
          revC dual hd (coordList dim w x) := by
        rw [← hx]; simp
      have e2 : (revC dual hd (coordList dim w x) ++ coordList dim w x).drop
          (dualRev dual w).length = coordList dim w x := by
        rw [← hx]; simp
      simp only [List.length_nil, Nat.add_zero, List.take_zero, e1, e2]
      rw [show ([] : List (Coord dim)) = coordList dim [] () from rfl]
      simp only [mapFn_coordList]
      change ∑ b : Fin (dim (dual a)) × (Fin (dim a) × Unit), _ = _
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hcup, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [coordList, dualC]
    simp only [key]
    change _ = ∑ x : Fin (dim a) × WordIdx dim w, _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    simp [coordList, revC_cons]

open Classical in
/-- A list of coordinates of `wᵛ w` of the pairing form comes from one coordinate of `w`. -/
theorem revC_append_eq_iff (w : List (Fin n)) (d : WordIdx dim (dualRev dual w)) (c x : WordIdx dim w) :
    revC dual hd (coordList dim w x) ++ coordList dim w x = coordList dim (dualRev dual w) d ++ coordList dim w c ↔
      x = c ∧ d = dualRevIdx dim dual hd w c := by
  constructor
  · intro h
    have hl : (revC dual hd (coordList dim w x)).length = (coordList dim (dualRev dual w) d).length := by
      rw [length_revC, length_coordList, length_coordList, length_dualRev]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    have hx : x = c := coordList_injective w h2
    subst hx
    refine ⟨rfl, coordList_injective _ ?_⟩
    rw [coordList_dualRevIdx, h1]
  · rintro ⟨rfl, rfl⟩
    rw [coordList_dualRevIdx]

open Classical in
/-- **The nested genuine cups, pointwise.** -/
theorem value_cupW
    (hcup : ∀ a (y₁ : Fin (dim (dual a))) (y₂ : Fin (dim a)),
      Expr.value dim mat (cupL a) (y₁, y₂, ()) () = if y₁ = Fin.cast (hd a).symm y₂ then 1 else 0)
    (w : List (Fin n)) (d : WordIdx dim (dualRev dual w)) (c : WordIdx dim w) :
    Expr.value dim mat (cupW dual cupL w) ((appendEquiv dim (dualRev dual w) w).symm (d, c)) () =
      if d = dualRevIdx dim dual hd w c then 1 else 0 := by
  have h := pairing_cupW dual hd mat cupL hcup w
    (fun cs => if cs = coordList dim (dualRev dual w) d ++ coordList dim w c then 1 else 0)
  unfold pairing at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_eq_single ((appendEquiv dim (dualRev dual w) w).symm (d, c))] at h
  · rw [coordList_append, Equiv.apply_symm_apply] at h
    simp only [ite_true] at h
    rw [h]
    simp only [revC_append_eq_iff]
    by_cases hd' : d = dualRevIdx dim dual hd w c
    · simp [hd']
    · simp [hd']
  · intro y _ hy
    have hne : coordList dim (dualRev dual w ++ w) y ≠ coordList dim (dualRev dual w) d ++ coordList dim w c := by
      intro e
      apply hy
      apply coordList_injective
      rw [e, coordList_append, Equiv.apply_symm_apply]
    simp only [hne, ↓reduceIte]
  · simp

variable (capL : ∀ a, Expr S [a, dual a] [])

/-- **The nested caps of a word**: `w wᵛ → []`, the outermost cap on the first letter. -/
def capW : ∀ w : List (Fin n), Expr S (w ++ dualRev dual w) []
  | [] => Expr.id []
  | a :: w => castExpr (by simp [dualRev]) rfl
      (Expr.comp (Expr.tensor (Expr.tensor (Expr.id [a]) (capW w)) (Expr.id [dual a]))
        (castExpr (by simp) rfl (capL a) : Expr S ([a] ++ [] ++ [dual a]) []))

/-- The pairing of a costate with a function of coordinate lists. -/
def copairing {w : List (Fin n)} (c : Expr S w []) (Ψ : List (Coord dim) → 𝕜) : 𝕜 :=
  ∑ y : WordIdx dim w, Expr.value dim mat c () y * Ψ (coordList dim w y)

/-- **The transpose of a reflected map, bent by the genuine cups and caps**: for `M : uᵛ → vᵛ`, the map
`v → u` given by `(capW_v ⊗ 1_u)(1_v ⊗ M ⊗ 1_u)(1_v ⊗ cupW_u)`. -/
def bendAdj {u v : List (Fin n)} (M : Expr S (dualRev dual u) (dualRev dual v)) : Expr S v u :=
  Expr.comp
    (castExpr (List.append_nil v) (List.append_assoc v (dualRev dual u) u).symm
      (Expr.tensor (Expr.id v) (cupW dual cupL u)))
    (Expr.comp (Expr.tensor (Expr.tensor (Expr.id v) M) (Expr.id u))
      (castExpr rfl (List.nil_append u) (Expr.tensor (capW dual capL v) (Expr.id u))))

end SymPlGH.Evaluation.Odd.Record.Bend
