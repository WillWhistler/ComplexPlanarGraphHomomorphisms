module

public import SymPlGH.Paper.Section14PlusCapLeaf
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC1

/-! The lifted rule on the actual product of identities in the expansion. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum LiftedLetters SymPlGH.Paper.StepsDiscs
open SymPlGH.Paper.Section14Composite (Body)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} {ML : MultLines M hsize} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {readers : Fin n → ℕ} {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}
  {act : H → R.Perms → R.Perms}
  {a b : Fin n} {u v p : List (Fin n)} (w : List (Fin n))
  (X : Expr S [a, b] []) (g : Expr S u v) (J : Expr S p ((a :: b :: w) ++ u))

/-- A compressed identity in the mirror signature has the same identity factors. -/
theorem toMirrors_leafIdent (R₀ : RecordDatum L) : ∀ w : List (Fin R₀.letters),
    R₀.toMirrors (leafIdent R₀.signature w) = leafIdent R₀.withMirrors.signature w
  | [] => rfl
  | [_] => rfl
  | a :: b :: w => congrArg (Expr.tensor (.id [a])) (toMirrors_leafIdent R₀ (b :: w))

theorem toMirrors_capLeaf (R₀ : RecordDatum L) {a b : Fin R₀.letters}
    {p u v : List (Fin R₀.letters)} (w : List (Fin R₀.letters))
    (X : Expr R₀.signature [a,b] []) (g : Expr R₀.signature u v)
    (J : Expr R₀.signature p ((a :: b :: w) ++ u)) :
    R₀.toMirrors (capLeaf w X g J) =
      capLeaf w (R₀.toMirrors X) (R₀.toMirrors g) (R₀.toMirrors J) := by
  change Expr.comp (Expr.comp (R₀.toMirrors J)
    (Expr.tensor (R₀.toMirrors (leafIdent R₀.signature (a :: b :: w))) (R₀.toMirrors g)))
    (Expr.tensor (u := []) (v := []) (Expr.id [])
      (Expr.tensor (R₀.toMirrors X) (R₀.toMirrors (leafIdent R₀.signature (w ++ v))))) = _
  erw [toMirrors_leafIdent R₀ (a :: b :: w), toMirrors_leafIdent R₀ (w ++ v)]
  rfl

variable {W B : Type}

open Classical in
/-- The value formula with precisely the arrangement of the residual body.
The extra leg has no hole. Its input is the original uncontracted string. -/
theorem stationRow_capLeaf_rule1 (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (l : List W) (r : Body W B)
    (hcl : Rule1Clauses ML T mat A readers hreaders act J
      (c1FrontOf (.leg l r) (Expr.tensor (capLocalLeg w X) g)))
    (ρ : H) (μ : Expr.Labels R.Perms readers (capLeaf w X g J))
    (tw : TSel readers) (hw : tw.letters = w ++ v) (c : Fin M.blocks) :
    let e := Expr.tensor (capLocalLeg w X) g
    let F := c1FrontOf (.leg l r) e
    let μ' := capLeafBodyLab T w X g J act ρ μ
    let lab := c1LocalOf (.leg l r) e μ' tw hw
    let x := c1FillingOf (.leg l r) e μ'
    stationRow ML T mat A readers hreaders ρ (capLeaf w X g J) μ tw hw c =
      (if capLeafOK (laws := laws) (mat := mat) (A := A) (act := act) T w X g J ρ μ then
        rule1Lam ML T mat A readers hreaders act ρ c J μ.2.1.2.1 μ.1 F lab else 0)
          (c1Vals ML T mat A readers hreaders ρ c F lab x) := by
  intro e F μ' lab x
  rw [stationRow_capLeaf T w X g J hA hT ρ μ tw hw c]
  split
  · exact stationRow_c1_rule1 ML T mat A readers hreaders act J (.leg l r) e hcl ρ c μ.1 μ.2.1.2.1 μ' tw hw
  · rfl

end SymPlGH.Paper.Section14Record
