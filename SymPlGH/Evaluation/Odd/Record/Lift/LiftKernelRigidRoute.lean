module

public import SymPlGH.Evaluation.Odd.Record.LoopProbe
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftKernelRoute

/-!
# The supports of the closed tests of the route, by rigidity

Lemma 14.36 (in its proof, preservation: the supports are read through closed tests whose labels
commute with the operation), Lemma 12.7 (the kernel test of a state), Section 13
(the loop transport), Section 14 (the tests enclosed in the loops of a word), read in the labelled frame
of Section 14.

Every closed expression over the untyped signature of the route with mirrors, with any mask, has a block record on the
code legs of its kinds at the lifts that is zero or a scaled member of the family of the labelled frame
(`routeClosedRecord`, `routeClosedRecord_mem`); at the leg tuple of a labelling it is the record at that labelling with
the masked edges reversed (`routeClosedRecord_legs`).

`routeClosed_support_preserved_rigid`: on a preserved domain of tuples with a labelling of a closed test at each,
consistent after the masked edges are reversed, every operation preserving the supports of the members of the family
preserves the tuples at which the record of the test at the leg tuple of the labelling does not vanish, when the leg
tuples combine with the operation **at the coordinates not fixed by consistency** (`ClosedLegsCombine`). At the
combination of three leg tuples the record does not vanish, so the combination decodes to a labelling with a nonzero
value; by the rigidity of the closed tests (`eq_of_unitL_ne_zero_of_agree`) it is the labelling at the combined tuple.

Instances:

* `routeKernel_support_preserved_rigid`: the kernel test of a state at two consistent readings;
* `routeProbe_support_preserved`: the kernel test of the bent probe of a node (`routeProbeState`) enclosed in the loops
  of a word (`routeProbeE`, `routeProbeMask`, `routeProbeLabels`), for any kit of genuine cups and caps of the route
  (`LoopCaps`, for example `routeLoopCaps`); by `routeProbe_legs_ne_zero_iff` its record at the diagonal of a
  labelling is nonzero exactly when the full row of the node at that labelling is nonzero at the column linked to the
  block of the partial bijection of a word of selected line letters over the reading block.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen SymPlGH.Statement
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.Expr (tupleRecord codeTuple)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ}
  (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf)) {L : ExactFieldPresentation} (f : ℂ → L.K)
  (conj : L.K →+* L.K) (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws) {q : ℕ}
  (CL : RecordCodeLegs (C.datum f conj) laws q) (C₀ : EvenDatumCore K' e names dimOf)
  (laws₀ : (C₀.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  {d : ℕ} (code : (C.datum f conj).Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-! ## The closed tests of the route -/

/-- **The coding of the labels of a closed expression of the route** on the code legs of their kinds at the lifts. -/
abbrev routeClosedCoding (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) :=
  (routeLifted C f conj s).liftCoding CL code readers hreaders hr 1 E

/-- **The block record of a closed expression of the route with a mask** (Theorem 13.30 and Lemma 15.23): the lifted
record
(root lift `1`, twisted resolutions) at the labels with the masked edges reversed, on the code legs of the kinds at
the
lifts. -/
def routeClosedRecord (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) (m : ℕ → Bool) :
    (Fin (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j)) → Fin q) →
      L.K :=
  blockRecord (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
    (fun j => CL.atomBlock code ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
    (tupleRecord code fun ℓ =>
      SymPlGH.Evaluation.Odd.Record.Expr.readRoot (C.datum f conj).comul (C.datum f conj).root
        (C.datum f conj).reading
        (SymPlGH.Evaluation.Odd.Record.Expr.liftTerm ((C.datum f conj).regAlgebra laws) (routeLifted C f conj s).dim
          (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj)
          (twistedResolution (C.datum f conj) A) readers ((routeLifted C f conj s).liftedReader readers hreaders) 1 E
          (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt (routeLifted C f conj s).σ act 1 E m ℓ)))

/-- **The block record of a closed expression of the route with a mask is zero or a scaled member of the family of the
labelled frame** (`liftRecordMem`). -/
theorem routeClosedRecord_mem (hA : TwistLaws (C.datum f conj) A act) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d)
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) (m : ℕ → Bool) :
    routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr E m = 0 ∨
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr E m ∈
        (twPlanarFamily CL A act).scaled.functions
          (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j)) :=
  liftRecordMem C f conj s laws CL C₀ A act hA mate hf₀ hf φ hφ H readers hreaders code hrd E m

/-- **The leg tuple of a labelling** of a closed expression of the route. -/
abbrev routeClosedLegs (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [])
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) :
    Fin (∑ j, CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j)) → Fin q :=
  (routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).legTuple ℓ

/-- **The block record at the leg tuple of a labelling is the record at the labelling** with the masked edges
reversed. -/
theorem routeClosedRecord_legs (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] [])
    (m : ℕ → Bool) (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) :
    routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr E m
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E ℓ) =
      twRecord (C.datum f conj) laws (routeLifted C f conj s) (routeMatM C₀ f conj) A readers
        ((routeLifted C f conj s).liftedReader readers hreaders) E
        (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt (routeLifted C f conj s).σ act 1 E m ℓ) := by
  unfold routeClosedRecord routeClosedLegs RecordCodeLegs.LegCoding.legTuple
  rw [blockRecord_expand (fun j => CL.atomBlock_injective code _)]
  change tupleRecord code _ (codeTuple code hr _ _) = _
  rw [tupleRecord_codeTuple']
  rfl

/-- **The leg tuples of labellings of a closed test combine with an operation at the coordinates not fixed by
consistency**: at every such coordinate the block of the leg tuple of the labelling at the combined tuple is the
operation applied to the blocks at the three tuples. -/
def ClosedLegsCombine (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) {N : ℕ}
    (D : (Fin N → Fin q) → Prop) (op : Fin q → Fin q → Fin q → Fin q)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E) : Prop :=
  ∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
    ∀ j : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E),
      ¬ (routeLifted C f conj s).FreeCoord laws (routeMatM C₀ f conj) A 1 E j →
      blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
          (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E (lab (combineTuple op z₁ z₂ z₃))) j =
        fun i => op
          (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
            (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E (lab z₁)) j i)
          (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
            (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E (lab z₂)) j i)
          (blocksOf (fun j => CL.legWidth ((routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E).kind j))
            (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E (lab z₃)) j i)

/-- **The support of a closed test of the route is preserved, by the rigidity of the closed tests** (Lemma 14.36): on a
preserved domain of tuples with a labelling of the test at each, consistent after the masked edges are reversed, every
operation preserving the supports of the members of the family of the labelled frame preserves the tuples at which the
record of the test at the leg tuple of the labelling does not vanish, when the leg tuples combine with the operation at
the coordinates not fixed by consistency. -/
theorem routeClosed_support_preserved_rigid (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {op : Fin q → Fin q → Fin q → Fin q}
    (hfam : ∀ m (F : (Fin m → Fin q) → L.K), F ∈ (twPlanarFamily CL A act).functions m →
      PreservesRelation op (fun a => F a ≠ 0))
    (E : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] []) (m : ℕ → Bool)
    {N : ℕ} (D : (Fin N → Fin q) → Prop) (hD : PreservesRelation op D)
    (lab : (Fin N → Fin q) → SymPlGH.Evaluation.Odd.Record.Expr.Labels (C.datum f conj).Perms readers E)
    (hcons : ∀ z, D z → (C.datum f conj).LiftConsistentNode laws (routeLifted C f conj s).dim
      (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws) (routeMatM C₀ f conj) A act readers 1 E
        (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt (routeLifted C f conj s).σ act 1 E m (lab z)))
    (hleaf : ClosedLegsCombine C f conj s laws CL C₀ A readers hreaders code hr E D op lab) :
    PreservesRelation op (fun z => D z ∧
      routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr E m
        (routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E (lab z)) ≠ 0) := by
  have hmem := routeClosedRecord_mem C f conj s laws CL C₀ A act readers hreaders code hr hA mate hf₀ hf φ hφ H hrd E m
  have hpres := preserves_support_of_member (twPlanarFamily CL A act) hfam hmem
  rintro z₁ z₂ z₃ ⟨d₁, g₁⟩ ⟨d₂, g₂⟩ ⟨d₃, g₃⟩
  have dz := hD _ _ _ d₁ d₂ d₃
  refine ⟨dz, ?_⟩
  have ht := hpres _ _ _ g₁ g₂ g₃
  set zc := combineTuple op z₁ z₂ z₃ with hzc
  set Kc := routeClosedCoding C f conj s laws CL C₀ readers hreaders code hr E with hKc
  set legs := routeClosedLegs C f conj s laws CL C₀ readers hreaders code hr E with hlegs
  set t : Fin (∑ j, CL.legWidth (Kc.kind j)) → Fin q :=
    fun i => op (legs (lab z₁) i) (legs (lab z₂) i) (legs (lab z₃) i) with htdef
  change routeClosedRecord C f conj s laws CL C₀ A act readers hreaders code hr E m t ≠ 0 at ht
  have hdec : ∃ cz, Decodes (fun j => CL.legWidth (Kc.kind j)) (fun j => CL.atomBlock code (Kc.kind j)) cz t ∧
      tupleRecord code (fun ℓ => SymPlGH.Evaluation.Odd.Record.Expr.readRoot (C.datum f conj).comul
        (C.datum f conj).root (C.datum f conj).reading
        (SymPlGH.Evaluation.Odd.Record.Expr.liftTerm ((C.datum f conj).regAlgebra laws)
          (routeLifted C f conj s).dim (routeLifted C f conj s).σ ((routeLifted C f conj s).passage laws)
          (routeMatM C₀ f conj) (twistedResolution (C.datum f conj) A) readers
          ((routeLifted C f conj s).liftedReader readers hreaders) 1 E
          (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt (routeLifted C f conj s).σ act 1 E m ℓ))) cz ≠ 0 := by
    unfold routeClosedRecord blockRecord at ht
    split_ifs at ht with hd
    · exact ⟨_, Classical.choose_spec hd, ht⟩
    · exact absurd rfl ht
  obtain ⟨cz, hdz, htup⟩ := hdec
  rw [SymPlGH.Evaluation.Odd.Record.Expr.tupleRecord_eq_sum code hr] at htup
  obtain ⟨ℓt, hℓt, hGt⟩ := Finset.exists_ne_zero_of_sum_ne_zero htup
  have hcz : codeTuple code hr E ℓt = cz := (Finset.mem_filter.mp hℓt).2
  have hne : (routeLifted C f conj s).unitL laws (routeMatM C₀ f conj) A readers hreaders 1 E
      (SymPlGH.Evaluation.Odd.Record.Expr.twInvAt (routeLifted C f conj s).σ act 1 E m ℓt) ≠ 0 := by
    intro h0
    apply hGt
    rw [(routeLifted C f conj s).liftTerm_eq_leftExtend (mat := routeMatM C₀ f conj) readers hreaders 1, h0]
    simp [SymPlGH.Evaluation.Odd.Record.Expr.readRoot, leftExtend]
  have hblk : ∀ j : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E),
      blocksOf (fun j => CL.legWidth (Kc.kind j)) t j =
        fun i => op (blocksOf (fun j => CL.legWidth (Kc.kind j)) (legs (lab z₁)) j i)
          (blocksOf (fun j => CL.legWidth (Kc.kind j)) (legs (lab z₂)) j i)
          (blocksOf (fun j => CL.legWidth (Kc.kind j)) (legs (lab z₃)) j i) := fun j => rfl
  have hag : ∀ j, ¬ (routeLifted C f conj s).FreeCoord laws (routeMatM C₀ f conj) A 1 E j →
      (SymPlGH.Evaluation.Odd.Record.Expr.encode code hr E ℓt)[j]? =
        (SymPlGH.Evaluation.Odd.Record.Expr.encode code hr E (lab zc))[j]? := by
    intro j hj
    by_cases hjl : j < SymPlGH.Evaluation.Odd.Record.Expr.arity E
    · set jj : Fin (SymPlGH.Evaluation.Odd.Record.Expr.arity E) := ⟨j, hjl⟩
      have h1 := hdz jj
      rw [hblk jj, ← hleaf z₁ z₂ z₃ d₁ d₂ d₃ jj hj] at h1
      have h3 := Kc.decodes_legTuple (lab zc) jj
      have h4 := CL.atomBlock_injective code _ _ _ _ h1 h3
      rw [List.getElem?_eq_getElem (by rw [SymPlGH.Evaluation.Odd.Record.Expr.length_encode]; exact hjl),
        List.getElem?_eq_getElem (by rw [SymPlGH.Evaluation.Odd.Record.Expr.length_encode]; exact hjl)]
      congr 1
      have e1 : codeTuple code hr E ℓt jj = cz jj := by rw [hcz]
      exact e1.trans h4
    · rw [List.getElem?_eq_none (by rw [SymPlGH.Evaluation.Odd.Record.Expr.length_encode]; omega),
        List.getElem?_eq_none (by rw [SymPlGH.Evaluation.Odd.Record.Expr.length_encode]; omega)]
  have heq := (routeLifted C f conj s).eq_of_unitL_ne_zero_of_agree code hr hA hT 1 E m ℓt (lab zc) (hcons _ dz)
    hne hag
  have htleg' : t = Kc.legTuple ℓt := by
    apply eq_of_blocksOf
    intro j
    have h1 := hdz j
    have h3 := Kc.decodes_legTuple ℓt j
    rw [show Kc.codes ℓt = cz from hcz] at h3
    exact Option.some.inj (h1.symm.trans h3)
  have htleg : t = legs (lab zc) := by
    rw [htleg', heq]
  rw [htleg] at ht
  exact ht

/-! ## The kernel test of a state -/

/-! ## The loop-enclosed probe test of a node -/

section Probe

open SymPlGH.Evaluation.Odd.Record.Expr (bentProbe bentProbeLabels selReadsLabelsOn IsOnes)

variable (K : LoopCaps (C.datum f conj) laws (routeLifted C f conj s) (routeSignatureM C₀ f conj) (routeMatM C₀ f conj)
  A)

/-- **The bent probe of a node of the route** (Section 14): the node after the layer of readers of its input, with
the input bent to the right of its output by the genuine cups of the kit. -/
abbrev routeProbeState (w : List (Fin (2 * names.length))) {v : List (Fin (2 * names.length))}
    (eN : SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) (dualRev K.dual w) v) :
    SymPlGH.Evaluation.Odd.Record.Expr (routeSignatureM C₀ f conj) [] (v ++ w) :=
  bentProbe K.dual K.cupE w (SymPlGH.Evaluation.Odd.Record.Expr.comp (readsOn (dualRev K.dual w)) eN)

end Probe

end SymPlGH.Record.Direct
