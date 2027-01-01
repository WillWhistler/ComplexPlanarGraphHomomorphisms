module

public import SymPlGH.Paper.Section14PlusSideChainT

/-!
# Building the codings of the pieces of a side (proof of Lemma 14.36, with Lemma 14.43)

* `CodesA.nil_indep`: a compressed expression with no key codes the same expression at every valuation;
* `codesA_idPorts_mk`, `codesA_cup_mk`, `codesA_cap_mk`: the identity of a list of ports, the cup and the cap of the
  leaf of a listed current (under `PieceHyps`, where the genuine cups and caps exist);
* `codesA_bendE_mk`: the transport with its current legs bent codes the bent map (`CodedE.bendC`);
* `codesA_transB_mk`: the transport past one port codes its table followed by the reader.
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

/-- **With no key the coding does not depend on the valuation.** -/
theorem CodesA.nil_indep {n : ℕ} {S : CouponSignature n} {Dt : PTData S d} {X : CompressedExpansion S}
    {pw : WordProgram} {c : CExpr S} {α : PlusVarKey → Option (Fin d)} {u v : List (Fin n)} {x : CodedE Dt u v}
    (h : CodesA (Dt := Dt) (X := X) (ws := pw) c α [] x) (α' : PlusVarKey → Option (Fin d)) :
    CodesA (Dt := Dt) (X := X) (ws := pw) c α' [] x := by
  obtain ⟨u₀, v₀, z, ⟨ps, he, hl, hc⟩, hz⟩ := h
  exact ⟨u₀, v₀, z, ⟨ps, he, hl, fun ρ => by rw [hc ρ, keyCodesL_nil, keyCodesL_nil]⟩, hz⟩

theorem codesA_idPorts_mk (D : List (ℕ × Bool)) (α : PlusVarKey → Option (Fin d)) :
    CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.idPorts ws D) α []
      (idW ((Cat.pws ws D).map P.X.letterOf)) := by
  obtain ⟨w, e, he, hw, hv⟩ := expand_idPorts_one (Dt := Dt) Cat ws D
  exact (codesA_free α he).alike ((alike_free e (Expr.id w) rfl rfl (heq_of_eq hv)).trans (alike_idW_of_eq hw))

theorem codesA_leaf_mk {a : Letter} (ha : a ∈ Cat.letters) (α : PlusVarKey → Option (Fin d)) :
    CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.identity (Cat.leafAddr ws a, false)) α []
      (idW [P.X.letterOf a]) :=
  codesA_identity _ α (by simp [portWordAt, Cat.word_leafAddr ws a ha])

/-- **The cup of the leaf of a listed current codes a part with no prescribed code.** -/
theorem codesA_cup_mk {dimE : ℕ → ℕ} (hP : PieceHyps Cat ws dimE) {M : ℕ} (hMf : (M, false) ∈ Cat.letters) :
    ∃ cup : CodedE Dt [] [P.X.letterOf (M, false), P.X.letterOf (M, true)], cup.IsFree ∧
      ∀ α, CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) α []
        cup := by
  have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false) = [(M, false)] := by
    simp [portWordAt, Cat.word_leafAddr ws _ hMf]
  obtain ⟨e, he, -⟩ := hP.turns.cup (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (M, false), false))
    (hP.dfits (by rw [hw]; simp [PlusCatalogue.Listed, hMf]))
  have hx : CExpr.expandVars P.X (Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) =
      some (⟨_, _, e⟩, []) := by simp [CExpr.expandVars, he]
  have h0 := codesA_free (Dt := Dt) (fun _ => none) hx
  obtain ⟨-, cup, fcup, hc⟩ := codesA_cup_inv Cat ws hMf h0
  exact ⟨cup, fcup, fun α => CodesA.nil_indep (h0.alike hc) α⟩

/-- **The cap of the leaf of a listed current codes a part with no prescribed code.** -/
theorem codesA_cap_mk {dimE : ℕ → ℕ} (hP : PieceHyps Cat ws dimE) {N : ℕ} (hNf : (N, false) ∈ Cat.letters) :
    ∃ cap : CodedE Dt [P.X.letterOf (N, true), P.X.letterOf (N, false)] [], cap.IsFree ∧
      ∀ α, CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false)) α []
        cap := by
  have hw : portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (N, false), false) = [(N, false)] := by
    simp [portWordAt, Cat.word_leafAddr ws _ hNf]
  obtain ⟨e, he, -⟩ := hP.turns.cap (portWordAt (Cat.plusProgram ws) (Cat.leafAddr ws (N, false), false))
    (hP.dfits (by rw [hw]; simp [PlusCatalogue.Listed, hNf]))
  have hx : CExpr.expandVars P.X (Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false)) =
      some (⟨_, _, e⟩, []) := by simp [CExpr.expandVars, he]
  have h0 := codesA_free (Dt := Dt) (fun _ => none) hx
  obtain ⟨-, cap, fcap, hc⟩ := codesA_cap_inv Cat ws hNf h0
  exact ⟨cap, fcap, fun α => CodesA.nil_indep (h0.alike hc) α⟩

/-- **The transport with its current legs bent codes the bent map.** -/
theorem codesA_bendE_mk {D : List (ℕ × Bool)} {N M : ℕ} {xC : CExpr P.R.signature}
    (hNt : (N, true) ∈ Cat.letters) (hMt : (M, true) ∈ Cat.letters) {α : PlusVarKey → Option (Fin d)}
    {kx : List PlusVarKey}
    {z : CodedE Dt ((Cat.pws ws D).map P.X.letterOf ++ [P.X.letterOf (M, false)])
      ([P.X.letterOf (N, false)] ++ (Cat.pws ws D).map P.X.letterOf)}
    (hz : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) xC α kx z)
    {cup : CodedE Dt [] [P.X.letterOf (M, false), P.X.letterOf (M, true)]}
    (hcup : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cup (Cat.leafAddr ws (M, false), false)) α []
      cup)
    {cap : CodedE Dt [P.X.letterOf (N, true), P.X.letterOf (N, false)] []}
    (hcap : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.cap (Cat.leafAddr ws (N, false), false)) α []
      cap) :
    CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Section14Record.bendE Cat ws D N M xC) α kx
      (bendC (P.X.letterOf (N, false)) (P.X.letterOf (N, true)) (P.X.letterOf (M, false)) (P.X.letterOf (M, true))
        ((Cat.pws ws D).map P.X.letterOf) z cup cap) := by
  have h := CodesA.compC ((codesA_leaf_mk Cat ws hNt α).tensor ((codesA_idPorts_mk Cat ws D α).tensor hcup))
    (CodesA.compC ((codesA_leaf_mk Cat ws hNt α).tensor (hz.tensor (codesA_leaf_mk Cat ws hMt α)))
      (hcap.tensor ((codesA_idPorts_mk Cat ws D α).tensor (codesA_leaf_mk Cat ws hMt α))) (bend_h3 _ _ _ _))
    (bend_h2 _ _ _ _)
  have hk : kx = ([] ++ ([] ++ [])) ++ (([] ++ (kx ++ [])) ++ ([] ++ ([] ++ []))) := by simp
  rw [hk]
  exact h

/-- **The transport past one port codes its table followed by the reader** of the transported current. -/
theorem codesA_transB_mk {q : ℕ × Bool} {K : ℕ} {α : PlusVarKey → Option (Fin d)} (κ : PlusVarKey)
    {u : List (Fin P.R.letters)}
    {tb : CodedE Dt u ([P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)] ++
      (portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)}
    (htb : CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (.table Cat.transLabel
      (Cat.transAddr ws q.1 q.2 (K, false) true, false)
      (Cat.transAddr ws q.1 q.2 (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false) false, false)) α [] tb) :
    CodesA (Dt := Dt) (X := P.X) (ws := Cat.plusProgram ws) (Cat.transB ws q K) α [κ]
      (tb.comp ((rdC (P.X.letterOf (Cat.trW (portWordAt (Cat.plusProgram ws) q) K, false)) (α κ)).tensor
        (idW ((portWordAt (Cat.plusProgram ws) q).map P.X.letterOf)))) :=
  htb.comp ((codesA_read _ α κ).tensor (codesA_identity q α rfl))

end SymPlGH.Paper.Section14Composite
