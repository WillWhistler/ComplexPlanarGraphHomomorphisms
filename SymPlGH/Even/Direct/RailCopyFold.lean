module

public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Even.Direct.PhysicalTable

/-!
# COPY of the strand as a fold of rail coupons

Section 14 (COPY of a physical strand, entry `1` exactly when all its legs
carry one colour), Lemma 14.22 (the counit `ε_L` closing a pure root tree) and Lemma 14.34 (COPY and host products
among the completed local maps), with Section 13. On the rail letters of the
datum, COPY on a word is built from the unit state of one leg (`1 → a`, every entry `1`) and the duplication of
a leg (`a → a b`, `e_x ↦ e_x ⊗ e_x`), duplicating the first leg once for every further leg (`copyFold`). Its
value is the COPY entry (`mapRep_copyFold`). The leaves are the coupons `oneLeaf`, `dupLeaf`, or these coupons
read at their output (`ReadLayers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} (one : Fin n → Fin S.coupons)
  (oneIn : ∀ a, S.input (one a) = []) (oneOut : ∀ a, S.output (one a) = [a])
  (dup : Fin n → Fin n → Fin S.coupons)
  (dupIn : ∀ a b, S.input (dup a b) = [a]) (dupOut : ∀ a b, S.output (dup a b) = [a, b])

variable {one oneIn oneOut dup dupIn dupOut}
variable (oneE : ∀ a : Fin n, SymPlGH.Evaluation.Odd.Record.Expr S [] [a])
  (dupE : ∀ a b : Fin n, SymPlGH.Evaluation.Odd.Record.Expr S [a] [a, b])

variable {K : Type} [CommRing K] {dim : Fin n → ℕ} {mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K}

/-- A list headed by `x, y` is constant exactly when `x = y` and the list without `y` is constant. -/
theorem allEqual_pair_head (x y : ℕ) (o : List ℕ) :
    AllEqual (x :: y :: o) ↔ x = y ∧ AllEqual (x :: o) := by
  unfold AllEqual
  constructor
  · intro h
    refine ⟨h x (by simp) y (by simp), fun a ha b hb => h a ?_ b ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)
    · rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  · rintro ⟨rfl, h⟩ a ha b hb
    have ha' : a ∈ x :: o := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · exact List.mem_cons_of_mem _ ha
    have hb' : b ∈ x :: o := by
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · exact List.mem_cons_of_mem _ hb
    exact h a ha' b hb'

/-- A one-element list is constant. -/
theorem allEqual_single (x : ℕ) : AllEqual [x] := by
  intro a ha b hb
  simp only [List.mem_singleton] at ha hb
  rw [ha, hb]

end SymPlGH.Record.Direct
