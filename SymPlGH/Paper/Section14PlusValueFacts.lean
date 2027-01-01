module

public import SymPlGH.Paper.Section14CompositeSnake
public import SymPlGH.Paper.Section14CompositeRotationAlgebra
public import SymPlGH.Paper.Section14CompositeDetachedValue

/-!
# Values of the parts of the expansion (proof of Lemma 14.36, with Lemma 14.43)

The summed terms of two parts with no prescribed code agree when the expansions of the parts have equal values over
the datum. The values of the parts are computed as the values they denote on strings of the datum (`CDen`): two
compressed expressions denoting values that agree on the indices of their strings have expansions with the same words
and equal values (`value_heq_of_cden`); one denoting the identity has an expansion of value one
(`value_eq_one_of_cden`).

* `cden_wrapTerm`: the term of a wrap (C2), the cup of `X` beside the port `p`, the crossings `χ` beside `X^∨`, and the
  disc inside between `X` and `X^∨`, denotes the map `χ` followed by the disc beside `X`, with `X` bent round
  (`rotBendV`);
* `cden_snakePorts`: the cup of the string of a list of ports beside the string, then the string beside its pairing,
  denotes the identity of the string (the snake).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open SymPlGH.Evaluation.Odd.Record (WordIdx)

variable {P : PlusData} {dimE : ℕ → ℕ}

/-! ## Values of expansions from denotations -/

/-- The parts of an equality of expansions. -/
theorem sigmaExpr_eq {n : ℕ} {S : SymPlGH.Evaluation.Odd.Record.CouponSignature n} {u v u' v' : List (Fin n)}
    {E : OExpr S u v} {E' : OExpr S u' v'} (h : (⟨u, v, E⟩ : Σ u v, OExpr S u v) = ⟨u', v', E'⟩) :
    u = u' ∧ v = v' ∧ HEq E E' := by
  cases h
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- **Two compressed expressions denoting values that agree on the indices of their strings have expansions with the
same words and equal values** over the datum. -/
theorem value_heq_of_cden {pw : WordProgram} {c c' : CExpr P.R.signature} {N N' : NVal} (hc : CDen pw c N)
    (hc' : CDen pw c' N') (e : NVal.EqOn dimE N N') (fs : DFits dimE P N.src) (ft : DFits dimE P N.tgt)
    {u v u' v' : List (Fin P.R.letters)} {E : OExpr P.R.signature u v} {E' : OExpr P.R.signature u' v'}
    {ps ps' : List ℕ} (h : CExpr.expandVars P.X pw c = some (⟨u, v, E⟩, ps))
    (h' : CExpr.expandVars P.X pw c' = some (⟨u', v', E'⟩, ps')) :
    u = u' ∧ v = v' ∧ HEq (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E)
      (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E') := by
  obtain ⟨es, et, ef⟩ := e
  obtain ⟨E₀, ps₀, h₀, rep⟩ := hc
  obtain ⟨E₁, ps₁, h₁, rep'⟩ := hc'
  rw [h, Option.some.injEq, Prod.mk.injEq] at h₀
  rw [h', Option.some.injEq, Prod.mk.injEq] at h₁
  obtain ⟨hu, hv, h₀⟩ := sigmaExpr_eq h₀.1
  obtain ⟨hu', hv', h₁⟩ := sigmaExpr_eq h₁.1
  subst hu hv hu' hv'
  cases eq_of_heq h₀
  cases eq_of_heq h₁
  obtain ⟨Us, Ut, Uf⟩ := N
  obtain ⟨Vs, Vt, Vf⟩ := N'
  dsimp only at es et ef rep rep' fs ft ⊢
  subst es et
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  ext y x
  apply P.ι.injective
  have a := rep y x
  have b := rep' y x
  rw [value_matC] at a b
  simp only [Matrix.map_apply] at a b
  rw [a, b, ef _ _ (valid_idxList _ ft y) (valid_idxList _ fs x)]

/-- **A compressed expression denoting the identity has an expansion of value one.** -/
theorem value_eq_one_of_cden {pw : WordProgram} {c : CExpr P.R.signature} {W : Word} (hc : CDen pw c (NVal.idOn W))
    {u v : List (Fin P.R.letters)} {E : OExpr P.R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars P.X pw c = some (⟨u, v, E⟩, ps)) :
    u = v ∧ HEq (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E)
      (1 : Matrix (WordIdx P.R.letterDim v) (WordIdx P.R.letterDim v) P.L.K) := by
  obtain ⟨E₀, ps₀, h₀, rep⟩ := hc
  rw [h, Option.some.injEq, Prod.mk.injEq] at h₀
  obtain ⟨hu, hv, h₀⟩ := sigmaExpr_eq h₀.1
  subst hu hv
  cases eq_of_heq h₀
  refine ⟨rfl, heq_of_eq ?_⟩
  ext y x
  apply P.ι.injective
  have a := rep y x
  rw [value_matC] at a
  simp only [Matrix.map_apply] at a
  rw [a]
  by_cases hyx : y = x
  · subst hyx; simp [NVal.idOn]
  · rw [Matrix.one_apply_ne hyx, map_zero]
    have hne : ¬ idxList P.R.letterDim (W.map P.X.letterOf) y = idxList P.R.letterDim (W.map P.X.letterOf) x :=
      fun k => hyx (idxList_injective _ _ k)
    simp [NVal.idOn, hne]

/-! ## The wrap and the snake -/

variable {Cat : PlusCatalogue P} {ws : WordProgram}

/-- An identity of the term of a disc on listed letters denotes the identity. -/
theorem cden_flatten_ident (h : PieceHyps Cat ws dimE) {w : Word} (hw : Cat.Listed w) :
    CDen (Cat.plusProgram ws) (flatten Cat ws (.ident w)) (NVal.idOn w) := by
  have := cden_idPorts h (leafPorts Cat ws w)
  rwa [pws_leafPorts w hw] at this

/-- **The term of a wrap (C2) denotes a bent map**: the cup of `X` beside the port `p`, the crossings `χ` beside
`X^∨` and the disc inside between `X` and `X^∨` denote `χ` followed by the value `T` of the disc beside `X`, with `X`
bent round. -/
theorem cden_wrapTerm (h : PieceHyps Cat ws dimE) {p X : Word} {chi : Term Letter (Piece P)}
    {d : Disc Letter (Piece P)} {χ T : NVal} (lp : Cat.Listed p) (lX : Cat.Listed X)
    (hχ : CDen (Cat.plusProgram ws) (flatten Cat ws chi) χ)
    (hT : CDen (Cat.plusProgram ws) (flatten Cat ws (d.term (plusKinds Cat ws))) T)
    (hχs : χ.src = p ++ X) (hχt : χ.tgt = X ++ T.src) (lT : Cat.Listed T.src) :
    ∃ N, CDen (Cat.plusProgram ws) (flatten Cat ws ((Disc.wrap p X chi d).term (plusKinds Cat ws))) N ∧
      NVal.EqOn dimE N (rotBendV dimE p X (NVal.comp dimE χ (NVal.tensor (NVal.idOn X) T))) := by
  have lXd : Cat.Listed (WordNode.dualWord X) := listed_dual_of lX
  have iP := cden_flatten_ident h lp
  have iX := cden_flatten_ident h lX
  have iXd := cden_flatten_ident (Cat := Cat) h lXd
  have cX := (pieceDen_cup (Cat := Cat) (ws := ws) h lX).1
  have c1 := cden_tensor iP cX
  have c2 := cden_tensor hχ iXd
  have c3 := cden_tensor iX (cden_tensor hT iXd)
  have c23 := cden_comp (dimE := dimE) c2 c3 (by simp [NVal.tensor, NVal.idOn, hχt])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, hχt, PlusCatalogue.listed_append, lX, lT, lXd]))
  have c123 := cden_comp (dimE := dimE) c1 c23
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp, hχs])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append, lp, lX, lXd]))
  refine ⟨_, ?_, wrapV_eqOn dimE p X _ χ T (NVal.EqOn.refl _) hχs hχt⟩
  simp only [Disc.term, flatten, dualStr_eq] at c123 ⊢
  exact c123

/-- **The snake on the string of a list of ports**: the cup of the string beside it, then the string beside its
pairing, denotes the identity of the string. -/
theorem cden_snakePorts (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) :
    ∃ N, CDen (Cat.plusProgram ws) (.comp (.tensor (Cat.cupPorts ws ps) (Cat.idPorts ws ps))
        (.tensor (Cat.idPorts ws ps) (Cat.capPorts ws ps))) N ∧ NVal.EqOn dimE N (NVal.idOn (Cat.pws ws ps)) := by
  have lY := h.pws ps
  have lYd : Cat.Listed (WordNode.dualWord (Cat.pws ws ps)) := listed_dual_of lY
  have c := cden_comp (dimE := dimE) (cden_tensor (cden_cupPorts h ps) (cden_idPorts h ps))
    (cden_tensor (cden_idPorts h ps) (cden_capPorts h ps)) (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append, lY, lYd]))
  exact ⟨_, c, snake_eqOn _⟩

/-- **The other snake**: `Y^∨` beside the cup of `Y`, then the pairing of `Y` beside `Y^∨`, is the identity of
`Y^∨`. -/
theorem snakeDual_eqOn {d : ℕ → ℕ} (Y : Word) :
    NVal.EqOn d (NVal.comp d (NVal.tensor (NVal.idOn (WordNode.dualWord Y)) (NVal.cupOf Y))
        (NVal.tensor (NVal.capOf Y) (NVal.idOn (WordNode.dualWord Y)))) (NVal.idOn (WordNode.dualWord Y)) := by
  have hY : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  refine ⟨by simp [NVal.comp, NVal.tensor, NVal.cupOf, NVal.idOn],
    by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf], fun o i ho hi => ?_⟩
  change Valid d ([] ++ WordNode.dualWord Y) o at ho
  change Valid d (WordNode.dualWord Y ++ []) i at hi
  simp only [List.append_nil, List.nil_append] at ho hi
  have li := valid_length hi
  rw [hY] at li
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.cupOf, NVal.idOn, NVal.capOf])]
  show sumOver d (WordNode.dualWord Y ++ (Y ++ WordNode.dualWord Y)) _ = _
  rw [sumOver_app, sumOver_congr d _ fun a _ => sumOver_app (d := d) Y (WordNode.dualWord Y) _]
  have step : ∀ a, Valid d (WordNode.dualWord Y) a → ∀ b, Valid d Y b → ∀ c, Valid d (WordNode.dualWord Y) c →
      (NVal.tensor (NVal.capOf Y) (NVal.idOn (WordNode.dualWord Y))).f o (a ++ (b ++ c)) *
        (NVal.tensor (NVal.idOn (WordNode.dualWord Y)) (NVal.cupOf Y)).f (a ++ (b ++ c)) i =
      (if a = i then 1 else 0) * ((if b = a.reverse then 1 else 0) *
        ((if o = c then 1 else 0) * (if c = b.reverse then 1 else 0))) := by
    intro a ha b hb c hc
    have la := valid_length ha
    have lb := valid_length hb
    rw [hY] at la
    simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, List.length_append, List.length_nil, hY]
    have t1 : List.take Y.length (a ++ (b ++ c)) = a := List.take_left' la
    have d1 : List.drop Y.length (a ++ (b ++ c)) = b ++ c := List.drop_left' la
    have t2 : List.take Y.length (b ++ c) = b := List.take_left' lb
    have d2 : List.drop Y.length (b ++ c) = c := List.drop_left' lb
    have t3 : List.take Y.length i = i := List.take_of_length_le (le_of_eq li)
    have d3 : List.drop Y.length i = [] := List.drop_of_length_le (le_of_eq li)
    have t4 : List.take (Y.length + Y.length) (a ++ (b ++ c)) = a ++ b := by
      rw [← List.append_assoc]; exact List.take_left' (by simp [la, lb])
    have d4 : List.drop (Y.length + Y.length) (a ++ (b ++ c)) = c := by
      rw [← List.append_assoc]; exact List.drop_left' (by simp [la, lb])
    have t5 : List.take Y.length (a ++ b) = a := List.take_left' la
    have d5 : List.drop Y.length (a ++ b) = b := List.drop_left' la
    simp only [t4, d4, t5, d5, t1, d1, t2, d2, t3, d3]
    simp only [List.take_zero, List.drop_zero, true_and]
    by_cases h1 : a = i <;> by_cases h2 : b = a.reverse <;> by_cases h3 : o = c <;> by_cases h4 : c = b.reverse <;>
      simp [h1, h2, h3, h4]
  rw [sumOver_congr d _ fun a ha => sumOver_congr d _ fun b hb => sumOver_congr d _ fun c hc => step a ha b hb c hc]
  simp only [sumOver_mul_left]
  have sc : ∀ b, Valid d Y b → (sumOver d (WordNode.dualWord Y) fun c =>
      (if o = c then (1 : ℂ) else 0) * (if c = b.reverse then 1 else 0)) = if o = b.reverse then 1 else 0 := by
    intro b hb
    have vb : Valid d (WordNode.dualWord Y) b.reverse := by
      exact valid_dualWord_reverse hb
    exact sumOver_delta_r d _ b.reverse vb _
  have sb : ∀ a, Valid d (WordNode.dualWord Y) a → (sumOver d Y fun b =>
      (if b = a.reverse then (1 : ℂ) else 0) * sumOver d (WordNode.dualWord Y) fun c =>
        (if o = c then (1 : ℂ) else 0) * (if c = b.reverse then 1 else 0)) = if o = a then 1 else 0 := by
    intro a ha
    have va : Valid d Y a.reverse := by
      have := valid_dualWord_reverse ha
      rwa [Section14Record.dualWord_dualWord] at this
    rw [sumOver_congr d Y fun b hb => by rw [sc b hb, mul_comm]]
    rw [sumOver_delta_r d Y a.reverse va (fun b => if o = b.reverse then (1 : ℂ) else 0)]
    simp
  rw [sumOver_congr d _ fun a ha => by rw [sb a ha, mul_comm]]
  rw [sumOver_delta_r d _ i hi (fun a => if o = a then (1 : ℂ) else 0)]
  simp [NVal.idOn]

/-- **The other snake on the string of a list of ports**: the string of the dual ports beside the cup of the string,
then the pairing of the string beside the dual string, denotes the identity of the dual string. -/
theorem cden_snakeDualPorts (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) :
    ∃ N, CDen (Cat.plusProgram ws) (.comp (.tensor (Cat.idPorts ws (dualPorts ps)) (Cat.cupPorts ws ps))
        (.tensor (Cat.capPorts ws ps) (Cat.idPorts ws (dualPorts ps)))) N ∧
      NVal.EqOn dimE N (NVal.idOn (WordNode.dualWord (Cat.pws ws ps))) := by
  have lY := h.pws ps
  have lYd : Cat.Listed (WordNode.dualWord (Cat.pws ws ps)) := listed_dual_of lY
  have iD := cden_idPorts h (dualPorts ps)
  rw [pws_dualPorts] at iD
  have c := cden_comp (dimE := dimE) (cden_tensor iD (cden_cupPorts h ps))
    (cden_tensor (cden_capPorts h ps) iD) (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.capOf])
    (h.dfits (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, PlusCatalogue.listed_append, lY, lYd]))
  exact ⟨_, c, snakeDual_eqOn _⟩

/-- **The expansion of the snake on the string of a list of ports has value one.** -/
theorem value_snakePorts (h : PieceHyps Cat ws dimE) (ps : List (ℕ × Bool)) {u v : List (Fin P.R.letters)}
    {E : OExpr P.R.signature u v} {qs : List ℕ}
    (hE : CExpr.expandVars P.X (Cat.plusProgram ws) (.comp (.tensor (Cat.cupPorts ws ps) (Cat.idPorts ws ps))
        (.tensor (Cat.idPorts ws ps) (Cat.capPorts ws ps))) = some (⟨u, v, E⟩, qs)) :
    u = v ∧ HEq (SymPlGH.Evaluation.Odd.Record.Expr.value P.R.letterDim P.R.signatureMat E)
      (1 : Matrix (WordIdx P.R.letterDim v) (WordIdx P.R.letterDim v) P.L.K) := by
  obtain ⟨N, hN, e⟩ := cden_snakePorts (dimE := dimE) h ps
  have lY := h.pws ps
  have lYd : Cat.Listed (WordNode.dualWord (Cat.pws ws ps)) := listed_dual_of lY
  exact value_eq_one_of_cden (hN.of_eqOn e (h.dfits (by rw [e.1]; exact lY)) (h.dfits (by rw [e.2.1]; exact lY))) hE

end SymPlGH.Paper.Section14Composite
