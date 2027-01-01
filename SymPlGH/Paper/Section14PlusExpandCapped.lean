module

public import SymPlGH.Paper.Section14PlusExpandAt
public import SymPlGH.Paper.Section14PlusCapForm
public import SymPlGH.Paper.Section14PlusCapC1

/-! The precise expansion at a capped readout, with all three constituent expressions. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite


variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} {dimE : ℕ → ℕ}

local notation "Kd" => plusKinds Cat ws
local notation "exv" => CExpr.expandVars P.X (Cat.plusProgram ws)
local notation "flt" => flatten Cat ws
local notation "ltr" => P.X.letterOf

set_option maxHeartbeats 800000 in
/-- The actual expansion with source, target, labelled subexpressions and variable
positions. No hypothesis about the shape of the expanded cap is required. -/
theorem expandVars_at_capped (h : PieceHyps Cat ws dimE)
    {p : Word} {t : Term Letter (Piece P)} {a : Letter} {w : Word}
    {r : Body Letter (Piece P)} {pp : Piece P}
    (hd : PartsDen Cat ws ((cappedLocalDisc Kd p t a w r pp).term Kd))
    (hv : (cappedLocalDisc Kd p t a w r pp).Valid Kd) :
    ∃ (J : Expr P.R.signature (p.map ltr)
        ((ltr a :: ltr ((Kd).dual a) :: w.map ltr) ++ r.src.map ltr))
      (g : Expr P.R.signature (r.src.map ltr) ((r.front Kd).map ltr))
      (X : Expr P.R.signature [ltr a, ltr ((Kd).dual a)] [])
      (pJ pg pX ps : List ℕ),
      exv (flt t) = some (⟨_, _, J⟩, pJ) ∧
      exv (flt (r.term Kd)) = some (⟨_, _, g⟩, pg) ∧
      exv pp.expr = some (⟨_, _, X⟩, pX) ∧
      exv (flt ((cappedLocalDisc Kd p t a w r pp).term Kd)) =
        some (⟨_, _, capLeaf (w.map ltr) X g J⟩, ps) := by
  rw [cappedLocalDisc_term] at hd ⊢
  simp only [partsDen_comp_iff, partsDen_tensor_iff, partsDen_ident_iff] at hd
  obtain ⟨⟨ht, hi, hr⟩, -, hpp, hi'⟩ := hd
  obtain ⟨⟨hb, -, hty, hs, hf, -⟩, -, -, hps, hpt⟩ := hv
  have hJ := expandVars_at_parts h ht hty hs hf
  rw [Body.src, List.map_append] at hJ
  obtain ⟨J, pJ, hJ⟩ := hJ
  obtain ⟨tr, sr, fr⟩ := Body.term_typed Kd r hb
  obtain ⟨g, pg, hg⟩ := expandVars_at_parts h hr tr sr fr
  have hX := expandVars_at_parts h hpp trivial hps hpt
  obtain ⟨X, pX, hX⟩ := hX
  have hI := expandVars_flatten_ident Cat ws _ hi
  have hR := expandVars_flatten_ident Cat ws _ hi'
  have h0 := expandVars_flatten_ident Cat ws [] (by simp)
  rw [List.map_append] at hR
  suffices he : ∃ ps, exv (flt ((cappedLocalDisc Kd p t a w r pp).term Kd)) =
      some (⟨_, _, capLeaf (w.map ltr) X g J⟩, ps) by
    obtain ⟨ps,hps⟩ := he
    rw [cappedLocalDisc_term] at hps
    exact ⟨J,g,X,pJ,pg,pX,ps,hJ,hg,hX,hps⟩
  rw [cappedLocalDisc_term]
  simp only [flatten] at hI hR h0 hX ⊢
  simp only [CExpr.expandVars, hJ, hg, hX, hI, hR, h0, dite_true]
  rw [dite_eq_left (by rfl)]
  exact ⟨_,rfl⟩

end SymPlGH.Paper.Section14Record
