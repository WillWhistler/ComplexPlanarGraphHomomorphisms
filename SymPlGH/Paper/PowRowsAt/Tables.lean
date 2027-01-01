module

public import SymPlGH.Paper.PowRowsAt.Lift
public import SymPlGH.Decision.Compile.Bal.OrdPal.Tables

/-!
# Tables at a period `ℓ` of a choice with unit diagonal

At marks of degree `h ≡ 0 (mod ℓ)` an exact two-mark table is `c₀^{|E|}` times the class table with edge
`H'` and the class moments of the inner degrees (`exact_table_classesL`), for any `ℓ > 1` even with
`periodB c ℓ` (Section 43.1).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open PlanarHom SymPlGH
open scoped BigOperators Classical

section Lift

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)
  (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)

include Lf hL hr hc he hcl hph hℓ1 hℓ2 hℓB in
/-- **An exact two-mark table on classes** at marks of degree `h ≡ 0 (mod ℓ)`. -/
theorem exact_table_classesL {K : Type} [Field K] (ι : K →+* ℂ) (M : Matrix (Fin q) (Fin q) K)
    (hM : ∀ x y, D x y = ι (M x y)) {h : ℕ} (hh : h % ℓ = 0) {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ SymPlGH.FiniteType.ordinaryExactTables M h) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = h) ∧
      ∀ x y : Fin q, ι (t x y) = NumC.val (envOf L) (c0N c) ^ Fintype.card E *
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C))
          ![clsOf Lf hr hc hL he x, clsOf Lf hr hc hL he y] := by
  obtain ⟨V, E, hV, hE, G, hD, -, hdeg, rfl⟩ := ht
  refine ⟨V, E, hV, hE, G, hD, hdeg, fun x y => ?_⟩
  have hfac : ∀ a b, ι (M a b) = NumC.val (envOf L) (c0N c) * NumC.val (envOf L) (alphaN c a) *
      NumC.val (envOf L) (alphaN c b) *
      (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
        (clsOf Lf hr hc hL he a) (clsOf Lf hr hc hL he b) := fun a b => by
    rw [← hM]; exact entry_factor Lf hL hr hc he hcl hph a b
  rw [Matrix.of_apply, twoMark_factor ι M (NumC.val (envOf L) (c0N c))
    (fun z : Fin q => NumC.val (envOf L) (alphaN c z)) (clsOf Lf hr hc hL he)
    (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C')) hfac G x y, hdeg, hdeg]
  have hpow : ∀ z : Fin q, NumC.val (envOf L) (alphaN c z) ^ h = 1 := by
    intro z
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hh
    rw [hu, pow_mul, alpha_pow_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB z, one_pow]
  rw [hpow x, hpow y, one_mul, mul_one]
  congr 1
  unfold Negative.gval
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 := fiber_momN Lf hL hr hc he 1 (G.degree (.inr v)) (g v)
  simp only [pow_one] at h1
  exact h1

end Lift

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
