module

public import SymPlGH.Paper.Section14RecordPlusEntryLiveChains

/-!
# The positions witnessed by a live labelling (Section 14.10, Lemmas 14.46 and 14.47;
Lemma 14.37)

The lifted term of a closed expression is a product of the values of its nodes at the unit, read between selections of
the positions of the letters of every interface. A labelling consistent at a lift with a nonzero lifted record has, at
every interface of the expression, a selection of positions at which every node is nonzero (`PosWit`): a reader and a
reader layer read their input positions and output the labels they read, a read cup outputs its turn slots on the
diagonal, a read cap reads its input on the diagonal of its turn slots, a table asks its clause and outputs its entry,
an identity keeps its positions, all off the summed letters; a local tensor may output any positions. Unlike the
carried positions of the flow (`flowCL`), the witnessed positions at the outputs of a local tensor are free: the runs of
`D⁺` that end at an output of a local tensor start elsewhere.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- A compressed expression that is an occurrence. -/
def isOccC {n : ℕ} {S : CouponSignature n} : CExpr S → Bool
  | .occ _ => true
  | _ => false

section Witness

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (sm : Fin R₀.letters → Bool)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (act : H → RT.Perms → RT.Perms) (inProgram outP : CExpr R₀.signature → H)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (carries : Fin R₀.signature.coupons → Bool)
  (tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop)
  (tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount)

/-- **The positions witnessed at the interfaces of an expression** at the right lift `ρ`, from the tuple `y` of the
text and the tuple `t` of the turn slots, with the input positions `σ` and the output positions `σ'`: a leaf other than
an occurrence reads its input as the labels ask (`StrandCompatibleCL`) and outputs its carried positions off the summed
letters; an occurrence asks nothing; a composite has positions `μ` between its arms; a tensor product splits its input
and its output, the input of the first arm moved by the top label of the second. -/
def PosWit : H → CExpr R₀.signature → List (Fin d) → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount → Prop
  | ρ, .comp f g, y, t, σ, σ' => ∃ μ : TSel R₀.readerCount, μ.letters = outLettersC X ws f ∧
      PosWit ρ f (y.take (nVars f)) (t.take (nTurns X ws letterCup f)) σ μ ∧
      PosWit ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) μ σ'
  | ρ, .tensor f g, y, t, σ, σ' =>
      PosWit (permLift (outP g) ρ) f (y.take (nVars f)) (t.take (nTurns X ws letterCup f))
          (T.moveSel R₀.readerCount hreaders (topCL code act inProgram outP g (y.drop (nVars f)) ρ)
            (permLift (inProgram f) (permLift (outP g) ρ)) (σ.take (inLen ws f)))
          (σ'.take (outLettersC X ws f).length) ∧
        PosWit ρ g (y.drop (nVars f)) (t.drop (nTurns X ws letterCup f)) (σ.drop (inLen ws f))
          (σ'.drop (outLettersC X ws f).length)
  | ρ, c, y, t, σ, σ' =>
      T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t σ ∧
        (isOccC c = false → AgreeS sm (outLettersC X ws c) σ'.pos
          (T.flowCL hreaders code act inProgram outP X ws letterCup couponOutL tabF ρ c y t σ).pos)

end Witness

end SymPlGH.Paper.Section14Record
