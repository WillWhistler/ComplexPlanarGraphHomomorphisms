module

public import SymPlGH.Paper.Section14PlusSideChainMk

/-!
# The blocks of the chain of a side as expressions with codes (proof of Lemma 14.36, with Lemma 14.43)

* `occC_alike_free`: an inclusion or its adjoint with the list `1` or nothing prescribed is free;
* `codesA_none_free`: at the valuation with no code, a compressed expression codes its expansion with no prescribed
  code;
* `rdC_none_alike`: a reader with no prescribed code is the identity of its letter;
* `alike_bendC_congr`: the bent map is a congruence.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
  SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record.CodedE

attribute [local instance] Classical.propDecidable
attribute [local instance] PTData.grp

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) {d : ℕ} {Dt : PTData P.R.signature d}

/-- **An inclusion or its adjoint with the list `1` or nothing prescribed is free.** -/
theorem occC_alike_free {listOne : Fin d}
    (hL : ∀ (s : Bool) (c : Letter) (k : Fin P.R.signature.coupons),
      (Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k) → ∀ ρ : Dt.H,
        Dt.den ρ (Expr.coupon k) (fun j => if j = 0 then some (Dt.occMove ρ listOne) else none) =
          Dt.den ρ (Expr.coupon k) noCodes)
    {s : Bool} {c : Letter} {k : Fin P.R.signature.coupons}
    (hk : Cat.inclusion s c = some k ∨ Cat.inclusionAdj s c = some k) {o : Option (Fin d)}
    (ho : o = none ∨ o = some listOne) : (occC (Dt := Dt) k o).Alike (free (Expr.coupon k)) := by
  refine alike_of_den fun ρ => ?_
  unfold den occC free
  dsimp only
  rcases ho with rfl | rfl
  · congr 1
    funext j
    split_ifs <;> rfl
  · exact hL s c k hk ρ

/-- **At the valuation with no code a compressed expression codes its expansion with no prescribed code.** -/
theorem codesA_none_free {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S}
    {pw : WordProgram} {c : CExpr S} {ks : List PlusVarKey} {u v : List (Fin n)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := pw) c (fun _ => none) ks x) :
    ∃ e : Expr S u v, (∃ ps, CExpr.expandVars X pw c = some (⟨u, v, e⟩, ps)) ∧ x.Alike (free e) := by
  obtain ⟨u₀, v₀, z, ⟨ps, he, hl, hc⟩, hz⟩ := h
  have ⟨hu, hv, _⟩ := hz
  subst hu hv
  refine ⟨z.e, ⟨ps, he⟩, hz.symm.trans (alike_of_den fun ρ => ?_)⟩
  unfold den free
  rw [hc ρ]
  congr 1
  funext j
  rw [keyCodesL_eq]
  unfold noCodes
  rcases coordKey ks ps j <;> rfl

/-- **A reader with no prescribed code is the identity of its letter.** -/
theorem rdC_none_alike {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} (a : Fin n) :
    (rdC (Dt := Dt) a none).Alike (idW [a]) := by
  rw [rdC_none]
  exact alike_free _ _ rfl rfl HEq.rfl

/-- **The bent map is a congruence.** -/
theorem alike_bendC_congr {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} (a a' b b' : Fin n)
    {Y Y' : List (Fin n)} (hY : Y = Y') {z : CodedE Dt (Y ++ [b]) ([a] ++ Y)} {z' : CodedE Dt (Y' ++ [b]) ([a] ++ Y')}
    (hz : z.Alike z') {cup cup' : CodedE Dt [] [b, b']} (hcup : cup.Alike cup') {cap cap' : CodedE Dt [a', a] []}
    (hcap : cap.Alike cap') : (bendC a a' b b' Y z cup cap).Alike (bendC a a' b b' Y' z' cup' cap') := by
  subst hY
  unfold bendC compC
  exact Alike.comp (Alike.tensor (Alike.refl _) (Alike.tensor (Alike.refl _) hcup))
    ((alike_cast _ _ _).trans ((Alike.comp (Alike.tensor (Alike.refl _) (Alike.tensor hz (Alike.refl _)))
      ((alike_cast _ _ _).trans ((Alike.tensor hcap (Alike.refl _)).trans (alike_cast _ _ _).symm))).trans
        (alike_cast _ _ _).symm))

end SymPlGH.Paper.Section14Composite
