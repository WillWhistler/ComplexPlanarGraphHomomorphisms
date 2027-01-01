module

public import SymPlGH.Paper.Section14PlusDetachedCodes

/-!
# The summed term at the unit of a compressed expression with keys (proof of Lemma 14.36, with Lemma 14.43)

For a compressed expression with a list of keys and a valuation of the keys in absolute names, `PTData.denC` is the
summed term at the unit of its expansion at the codes of the valuation, with the words of the expansion (`none` where
there is no expansion). Two expressions simulate each other where these agree (`ptSim_of_denC`). The rules:

* `denC_comp`, `denC_tensor`: a composite is the product of its arms; a tensor product is the tensor rule at the unit
  of its arms, the first arm at the left lift past the output word of the second;
* `denC_free`: with no keys, the conjugate of the value of the expansion by the passages of its words;
* `denC_free_congr`: two expressions with no keys, expanding between the same words with equal values, agree.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {S : CouponSignature n} {d : ℕ} (Dt : PTData S d) (X : CompressedExpansion S) (ws : WordProgram)

/-- The matrices of the summed terms at the unit, with their words. -/
abbrev DenMat (Dt : PTData S d) := Σ u v : List (Fin n), Matrix (Dt.R.Reg × WordIdx Dt.dim v) (Dt.R.Reg × WordIdx Dt.dim u) Dt.L.K

/-- **The summed term at the unit of a compressed expression with keys**, at the lift `ρ` and the valuation `α` in
absolute names, with the words of its expansion. -/
def PTData.denC (ρ : Dt.H) (c : CExpr S) (α : PlusVarKey → Option (Fin d)) (ks : List PlusVarKey) :
    Option (DenMat Dt) :=
  match CExpr.expandVars X ws c with
  | some (⟨u, v, e⟩, ps) => some ⟨u, v, Dt.den ρ e (Dt.keyCodesL ρ e α ks ps)⟩
  | none => none

theorem denC_of_expand {ρ : Dt.H} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {ks : List PlusVarKey}
    {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) :
    Dt.denC X ws ρ c α ks = some ⟨u, v, Dt.den ρ e (Dt.keyCodesL ρ e α ks ps)⟩ := by
  unfold PTData.denC
  rw [h]

/-- The parts of an equality of matrices with their words. -/
theorem denMat_eq {u v u' v' : List (Fin n)} {m : Matrix (Dt.R.Reg × WordIdx Dt.dim v) (Dt.R.Reg × WordIdx Dt.dim u) Dt.L.K}
    {m' : Matrix (Dt.R.Reg × WordIdx Dt.dim v') (Dt.R.Reg × WordIdx Dt.dim u') Dt.L.K}
    (h : (⟨u, v, m⟩ : DenMat Dt) = ⟨u', v', m'⟩) : u = u' ∧ v = v' ∧ HEq m m' := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- **Two expressions with keys simulate each other where their summed terms at the unit agree**, with the
condition on the support. -/
theorem ptSim_of_denC (A : Set (PlusVarKey → Option (Fin d))) {cT cD : CExpr S} {kT kD : List PlusVarKey}
    (h : ∀ (ρ : Dt.H), ∀ α ∈ A, Dt.denC X ws ρ cT α kT = Dt.denC X ws ρ cD α kD)
    (hsupp : ∀ (uD vD : List (Fin n)) (eD : Expr S uD vD) (psD : List ℕ),
      CExpr.expandVars X ws cD = some (⟨uD, vD, eD⟩, psD) →
      ∀ (ρ : Dt.H) (α : PlusVarKey → Option (Fin d)), Dt.den ρ eD (Dt.keyCodesL ρ eD α kD psD) ≠ 0 →
        ∃ α' ∈ A, ∀ k ∈ kD, α' k = α k) (hne : A.Nonempty) :
    PTSim Dt X ws A cT kT cD kD := by
  intro uT vT uD vD eT eD psT psD hT hD
  obtain ⟨α₀, hα₀⟩ := hne
  have e₀ := h (letI := Dt.grp; 1) α₀ hα₀
  rw [denC_of_expand Dt X ws hT, denC_of_expand Dt X ws hD, Option.some.injEq] at e₀
  obtain ⟨hu, hv, -⟩ := denMat_eq Dt e₀
  refine ⟨hu, hv, fun ρ α hα => ?_, hsupp uD vD eD psD hD⟩
  have e := h ρ α hα
  rw [denC_of_expand Dt X ws hT, denC_of_expand Dt X ws hD, Option.some.injEq] at e
  exact (denMat_eq Dt e).2.2

/-- The coordinates of the variables of an expansion are distinct and below its arity. -/
theorem expandVars_nodup_bound {c : CExpr S} {u v : List (Fin n)} {e : Expr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) : ps.Nodup ∧ ∀ p ∈ ps, p < Expr.arity e := by
  obtain ⟨hp, hb⟩ := CExpr.expandVars_spec X ws c h
  exact ⟨hp.imp (fun h => Nat.ne_of_lt h), hb⟩

/-- **A composite is the product of its arms.** -/
theorem denC_comp (ρ : Dt.H) {f g : CExpr S} (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey}
    {u v w : List (Fin n)} {ef : Expr S u v} {eg : Expr S v w} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨v, w, eg⟩, pg))
    (hlen : kf.length = pf.length) :
    Dt.denC X ws ρ (.comp f g) α (kf ++ kg) =
      some ⟨u, w, Dt.den ρ eg (Dt.keyCodesL ρ eg α kg pg) * Dt.den ρ ef (Dt.keyCodesL ρ ef α kf pf)⟩ := by
  have he : CExpr.expandVars X ws (.comp f g) = some (⟨u, w, Expr.comp ef eg⟩, armCoords (Expr.arity ef) pf pg) := by
    simp only [CExpr.expandVars, hf, hg, dite_true]
    rfl
  rw [denC_of_expand Dt X ws he]
  obtain ⟨nf, bf⟩ := expandVars_nodup_bound X ws hf
  obtain ⟨ng, -⟩ := expandVars_nodup_bound X ws hg
  congr 3
  let _ := Dt.grp
  unfold PTData.den
  rw [partDen_comp_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ ef eg _
    (keyCodesL_comp_zero Dt ρ ef eg α _ pf pg), keyCodesL_comp_armL Dt ρ ef eg α hlen nf ng bf,
    keyCodesL_comp_armR Dt ρ ef eg α hlen nf ng bf]

/-- **A tensor product is the tensor rule at the unit of its arms**, the first arm at the left lift past the output
word of the second. -/
theorem denC_tensor (ρ : Dt.H) {f g : CExpr S} (α : PlusVarKey → Option (Fin d)) {kf kg : List PlusVarKey}
    {u v u' v' : List (Fin n)} {ef : Expr S u v} {eg : Expr S u' v'} {pf pg : List ℕ}
    (hf : CExpr.expandVars X ws f = some (⟨u, v, ef⟩, pf)) (hg : CExpr.expandVars X ws g = some (⟨u', v', eg⟩, pg))
    (hlen : kf.length = pf.length) :
    letI := Dt.grp
    Dt.denC X ws ρ (.tensor f g) α (kf ++ kg) =
      some ⟨u ++ u', v ++ v', (denTensor (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ u' ρ)))
          (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u (leftLift Dt.σ v' ρ)))
          (Dt.den (leftLift Dt.σ v' ρ) ef (Dt.keyCodesL (leftLift Dt.σ v' ρ) ef α kf pf))
          (Dt.den ρ eg (Dt.keyCodesL ρ eg α kg pg))).submatrix
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim v v'))
        (Equiv.prodCongr (Equiv.refl _) (appendEquiv Dt.dim u u'))⟩ := by
  have he : CExpr.expandVars X ws (.tensor f g) =
      some (⟨u ++ u', v ++ v', Expr.tensor ef eg⟩, armCoords (Expr.arity ef) pf pg) := by
    simp only [CExpr.expandVars, hf, hg]
    rfl
  rw [denC_of_expand Dt X ws he]
  obtain ⟨nf, bf⟩ := expandVars_nodup_bound X ws hf
  obtain ⟨ng, -⟩ := expandVars_nodup_bound X ws hg
  congr 3
  let _ := Dt.grp
  unfold PTData.den
  rw [partDen_tensor_den Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete ρ ef eg _
    (keyCodesL_tensor_zero Dt ρ ef eg α _ pf pg), keyCodesL_tensor_armL Dt ρ ef eg α hlen nf ng bf,
    keyCodesL_tensor_armR Dt ρ ef eg α hlen nf ng bf]

/-- **With no keys, the conjugate of the value** by the passages of the words of the expansion. -/
theorem denC_free (ρ : Dt.H) {c : CExpr S} (α : PlusVarKey → Option (Fin d)) {u v : List (Fin n)} {e : Expr S u v}
    {ps : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps)) :
    letI := Dt.grp
    Dt.denC X ws ρ c α [] = some ⟨u, v, conjugate (wordPassageAt Dt.σ Dt.P u (leftLift Dt.σ u ρ))
      (wordPassageAt Dt.σ Dt.P v (leftLift Dt.σ v ρ)) (Expr.value Dt.dim Dt.mat e)⟩ := by
  rw [denC_of_expand Dt X ws h, keyCodesL_nil]
  congr 3
  let _ := Dt.grp
  unfold PTData.den
  exact partDen_free Dt.R Dt.laws Dt.dim Dt.σ Dt.P Dt.mat Dt.B Dt.Θ Dt.code Dt.hr Dt.complete Dt.readers_complete ρ e

/-- **Two expressions with no keys agree** when they expand between the same words with equal values. -/
theorem denC_free_congr (ρ : Dt.H) {c c' : CExpr S} (α α' : PlusVarKey → Option (Fin d)) {u v : List (Fin n)}
    {e e' : Expr S u v} {ps ps' : List ℕ} (h : CExpr.expandVars X ws c = some (⟨u, v, e⟩, ps))
    (h' : CExpr.expandVars X ws c' = some (⟨u, v, e'⟩, ps'))
    (hv : Expr.value Dt.dim Dt.mat e = Expr.value Dt.dim Dt.mat e') :
    Dt.denC X ws ρ c α [] = Dt.denC X ws ρ c' α' [] := by
  rw [denC_free Dt X ws ρ α h, denC_free Dt X ws ρ α' h', hv]

end SymPlGH.Paper.Section14Record
