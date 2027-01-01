module

public import SymPlGH.Paper.Section15GradesStab
public import SymPlGH.Paper.Section15CarriedPairsPass
public import SymPlGH.Paper.Section15CentreRefinedCut

/-!
# Lemma 15.17(b) at the cell: the number of the comparison code and the group of the grades with a loop

At a refinement `I` of the fine cut of a cell (`Refinement`), with the cut `A = I.cut nc c` whose copies `c_i` of the
centre satisfy the hypotheses of the block units (`refinedBlocks`), the summands `p_a` of the grade-zero algebra are
the block units of `A`, and the loops are the loop algebra of `A`. With the passage of the summands
(15.summandpass for `X = C`: the host passes each `c_i` literally in the passing slot):

* `cell_jCutLawInputs_n`: **the number `n` of the comparison code of the cell is the number of grades with a loop at
  every summand**, `n = |Γ_a|`, with the constant `1`: the Gram `ν ν^* = n J′` is kept by the refinement
  (`RNatCell.refined_jGram_of_eq`), the total-zero pairs pass every word there (`FineCut.carriedCrossings_pairsPass`),
  and the frame law has the constant `d_B k²` of the product (`jCutLawInputs_n_eq_card`);
* `cell_gradesWithLoop_eq_of_diag`: **the groups of the grades with a loop at the summands are one group**, when the end cut
  is the diagonal cut over the summands (15.endcutdiag) and the grades act transitively on the summands
  (`loopSpace_ne_bot_of_move`, `gradesWithLoopFull_eq_of_transitive`); `cell_gradesWithLoop_eq_of_factor` takes the
  transitivity from a trivial centre of the grade-zero part (`CentralBlocks.move_surjective`).

Paper: Lemma 15.17(b), Section 15.12, Step 4 and step (5a).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Frames SymPlGH.TwoSorted

attribute [local instance] StrandComponent.positionGroup

/-! ### A state of the vacuum fixed by the loops, read flat -/

section CutFlat

variable {Kk : Type} [Ring Kk] [Algebra ℂ Kk] [StarRing Kk] {Fr : RefFrobenius Kk} {ℓ : Type}
  {Aw : ℓ → BimCat Fr} {R : PositiveRead (BalObj.monoidalDagger Aw)} {Ks : CutStrands R}
  {Cr : CutCrossingsCore Ks} (W : CutVacuumCentre Cr)

/-- **A state whose value lies in the vacuum and is fixed by the loops is a loop of grade zero.** -/
theorem state_piece_zero_of_flat {c : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj}
    (hv : vacF W * hostStateVec Ks.host c = hostStateVec Ks.host c)
    (hl : loopF W * hostStateVec Ks.host c = hostStateVec Ks.host c) :
    c ≫ (W.piece 0).loopProjH = c := by
  have hl' : W.hostLoopProj.flat * hostStateVec Ks.host c = hostStateVec Ks.host c := hl
  have key : loopFlatGrade W 0 * hostStateVec Ks.host c = hostStateVec Ks.host c := by
    rw [loopFlatGrade_eq W 0, Matrix.mul_assoc, hl', ← vacF_eq W, hv]
  apply hostStateVec_injective Ks.host
  show (fun f : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj => mat (BalObj.hom f) * refOne Fr) (c ≫ (W.piece 0).loopProjH) =
    (fun f : 𝟙_ (BalObj Aw) ⟶ Ks.hostObj => mat (BalObj.hom f) * refOne Fr) c
  simp only [bal_mat_comp, Matrix.mul_assoc]
  exact key

end CutFlat

/-! ### At the cell -/

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)
  (I : Refinement Yc.jFineCut) {nc : ℕ}
  (c : Fin nc → (𝟙_ (BalObj (openedLetters I.Dl)) ⟶ (FineCut.carriedStrands I.hB).hostObj))
  (hnat : ∀ i, NaturalStateC (I.cut nc c).Cr (c i))
  (hvac : ∀ i, vacF (I.cut nc c).W * hostStateVec (I.cut nc c).Ks.host (c i) =
    hostStateVec (I.cut nc c).Ks.host (c i))
  (hloop : ∀ i, loopF (I.cut nc c).W * hostStateVec (I.cut nc c).Ks.host (c i) =
    hostStateVec (I.cut nc c).Ks.host (c i))
  (hvv : ∀ i j, frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i)) *
      frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c j)) =
    if i = j then frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i))
    else 0)
  (hv1 : ∑ i, frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (hostStateVec (I.cut nc c).Ks.host (c i)) = 1)
  (hscal : ClosedScalarC (I.cut nc c).Cr) (hlines : CentreLinesC (I.cut nc c).W c)
  (hpass : ∀ i, (λ_ (I.cut nc c).Ks.hostObj).inv ≫ (c i ▷ (I.cut nc c).Ks.hostObj) ≫ (I.cut nc c).Cr.hostCable =
    (ρ_ (I.cut nc c).Ks.hostObj).inv ≫ ((I.cut nc c).Ks.hostObj ◁ c i))

include hpass in
/-- **The number of the comparison code of the cell is the number of grades with a loop at a summand**
(Lemma 15.17(b), steps 4 and (5a)): at the cut refined by the numbering of the centre, for every block unit `p_a`,
`n = |{g : L_{ag} ≠ 0}|`. -/
theorem cell_jCutLawInputs_n (a : Fin (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).r) :
    (Yc.jCutLawInputsOf.n : ℂ) = ((Finset.univ.filter fun g =>
      LoopSystem.loopSpace (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (I.cut nc c).loopAlg a g ≠ ⊥).card : ℂ) := by
  obtain ⟨i, hi, -⟩ := refinedBlocks_p (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines a
  have hn := refined_jGram_of_eq Yc I.hB I.hmin (I.cut nc c).W rfl HEq.rfl HEq.rfl
  exact jCutLawInputs_n_eq_card (I.cut nc c).W (I.cut nc c).hostLaws (I.cut nc c).hostStd
    (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
    (FineCut.carriedCrossings_pairsPass I.hB I.hmin)
    (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
    (fun s hs hf hid => refinedBlocks_splitNatural (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines a s hs hf hid)
    hi (state_piece_zero_of_flat (I.cut nc c).W (hvac i) (hloop i)) (hpass i) hn

/-- The loops of the refined cut are full: the frame law with the positive constant `d_B k²`. -/
theorem cell_fullLoops :
    FullLoops (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines) (I.cut nc c).loopAlg :=
  (refinedBlocks_frameLoops (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).full_loops
    (supportScale_pos (I.cut nc c).W)

include hpass in
/-- **The groups of the grades with a loop at the summands are one group** (Lemma 15.17(b), steps 4 and (5a)):
when the end cut is the diagonal cut over the summands (15.endcutdiag) and the grades act transitively on the
summands, `Γ_a = Γ_b` for all summands `a`, `b`; each is the group of the grades that fix a summand. -/
theorem cell_gradesWithLoop_eq_of_diag
    (hdiag : ∀ v : Matrix (I.cut nc c).Ks.host.H.bo.bim.ι Unit ℂ,
      (frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (endCutFlat (I.cut nc c).W * v) :
          Matrix (I.cut nc c).cutAlg.ι (I.cut nc c).cutAlg.ι ℂ) =
        ∑ b, (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).p b *
          (frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) v :
            Matrix (I.cut nc c).cutAlg.ι (I.cut nc c).cutAlg.ι ℂ) *
          (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).p b)
    (htrans : ∀ a b, ∃ k, (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).move k a = b)
    (a b : Fin (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).r) :
    gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) a =
      gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) b := by
  refine gradesWithLoopFull_eq_of_transitive _ _ (fun a g hg => ?_) htrans a b
  obtain ⟨i, hi, -⟩ := refinedBlocks_p (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines a
  exact loopSpace_ne_bot_of_move (I.cut nc c).W (I.cut nc c).hostLaws (I.cut nc c).hostStd
    (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
    (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines) hi (hnat i)
    (state_piece_zero_of_flat (I.cut nc c).W (hvac i) (hloop i)) (hpass i) hdiag hg

include hpass in
/-- **The groups of the grades with a loop are one group** when the grade-zero part of the refined cut algebra has a
trivial centre (`MatchingCutAlgebra.Factor`), the grades then acting transitively on the summands. -/
theorem cell_gradesWithLoop_eq_of_factor
    (hdiag : ∀ v : Matrix (I.cut nc c).Ks.host.H.bo.bim.ι Unit ℂ,
      (frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) (endCutFlat (I.cut nc c).W * v) :
          Matrix (I.cut nc c).cutAlg.ι (I.cut nc c).cutAlg.ι ℂ) =
        ∑ b, (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).p b *
          (frobeniusLeftAction (hostFlatMul (I.cut nc c).Ks.host) v :
            Matrix (I.cut nc c).cutAlg.ι (I.cut nc c).cutAlg.ι ℂ) *
          (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).p b)
    (hfac : (I.cut nc c).cutAlg.Factor)
    (a b : Fin (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).r) :
    gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) a =
      gradesWithLoopFull (refinedBlocks_mem_loop (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines)
        (cell_fullLoops Yc I c hnat hvac hloop hvv hv1 hscal hlines) b :=
  cell_gradesWithLoop_eq_of_diag Yc I c hnat hvac hloop hvv hv1 hscal hlines hpass hdiag
    (fun a b => (refinedBlocks (I.cut nc c) hnat hvac hloop hvv hv1 hscal hlines).move_surjective hfac a b) a b

end RNatCell

end SymPlGH.Paper.Section15
