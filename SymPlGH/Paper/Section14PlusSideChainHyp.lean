module

public import SymPlGH.Paper.Section14PlusSideChainD

/-!
# The hypotheses of the chain of a side as laws of expressions with codes (proof of Lemma 14.36, with Lemma 14.43)

* `alike_of_denC_eq`: codings of compressed expressions with the same summed terms at the unit are alike;
* `mate_alike`: the name carried across the cap of a bank current (`RotSideHyps.mate`) as a law of alikeness;
* `LC_of_free`: a part with no prescribed code commuting with the left action.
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

theorem alike_of_denC_eq {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S}
    {pw : WordProgram} {c c' : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks ks' : List PlusVarKey}
    {u v u' v' : List (Fin n)} {x : CodedE Dt u v} {y : CodedE Dt u' v'}
    (hx : CodesA (Dt := Dt) (X := X) (ws := pw) c α ks x) (hy : CodesA (Dt := Dt) (X := X) (ws := pw) c' α ks' y)
    (h : ∀ ρ, Dt.denC X pw ρ c α ks = Dt.denC X pw ρ c' α ks') : x.Alike y := by
  have e := fun ρ => (denC_of_codesA hx ρ).symm.trans ((h ρ).trans (denC_of_codesA hy ρ))
  obtain ⟨hu, hv, -⟩ := denMat_eq Dt (Option.some.inj (e (Classical.arbitrary _)))
  exact ⟨hu, hv, fun ρ => (denMat_eq Dt (Option.some.inj (e ρ))).2.2⟩

/-- **The name carried across the cap of a bank current** as a law of alikeness. -/
theorem mate_alike {N : ℕ} (hmate : ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)) (κ : PlusVarKey),
      Dt.denC P.X (Cat.plusProgram ws) ρ (capReadT Cat ws N) α [κ] =
        Dt.denC P.X (Cat.plusProgram ws) ρ (capReadD Cat ws N) α [κ])
    (hNt : (N, true) ∈ Cat.letters) (hNf : (N, false) ∈ Cat.letters) (α : PlusVarKey → Option (Fin d))
    {cap : CodedE Dt [P.X.letterOf (N, true), P.X.letterOf (N, false)] []}
    (hcap : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false))
      α [] cap) (κ : PlusVarKey) :
    (((idW [P.X.letterOf (N, true)]).tensor (rdC (P.X.letterOf (N, false)) (α κ))).comp cap).Alike
      (((rdC (P.X.letterOf (N, true)) (α κ)).tensor (idW [P.X.letterOf (N, false)])).comp cap) := by
  have hT : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (capReadT Cat ws N) α (([] ++ [κ]) ++ [])
      (((idW [P.X.letterOf (N, true)]).tensor (rdC (P.X.letterOf (N, false)) (α κ))).comp cap) :=
    ((codesA_leaf_mk Cat ws hNt α).tensor (codesA_read _ α κ)).comp hcap
  have hD : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (capReadD Cat ws N) α (([κ] ++ []) ++ [])
      (((rdC (P.X.letterOf (N, true)) (α κ)).tensor (idW [P.X.letterOf (N, false)])).comp cap) :=
    ((codesA_read _ α κ).tensor (codesA_leaf_mk Cat ws hNf α)).comp hcap
  exact alike_of_denC_eq hT hD fun ρ => hmate ρ α κ

/-- **A part with no prescribed code commutes with the left action** where its expansion does. -/
theorem LC_of_free {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {u v u' v' : List (Fin n)}
    {x : CodedE Dt u v} {e : Expr S u' v'} (hx : x.Alike (free e))
    (hLC : ∀ ρ : Dt.H, DenLeftComm Dt.laws (Dt.den ρ e noCodes)) : x.LC :=
  LC.of_alike hx.symm fun ρ => hLC ρ

end SymPlGH.Paper.Section14Composite
