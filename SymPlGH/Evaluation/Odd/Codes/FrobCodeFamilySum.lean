module

public import SymPlGH.Evaluation.Odd.Codes.FrobDiagAlgebraic
public import SymPlGH.Evaluation.Odd.Codes.FrobLetterMates
public import SymPlGH.Evaluation.Frames.CodeFamilySum

/-!
# Two families of Frobenius codes with their mixed crossings as one family (Section 15)

See Section 15.

For a family `F` of codes of Section 13 on the sorts `σ` and a family `G` on the sorts `τ`, the passages of the codes of
`F` through the lines of `G` (`FrobMixedCrossing F G`: passages in both orders with the passage laws, keeping the
ranges of both codes, and the six half-braids of three codes from the two families) make the codes of both one family
on `σ ⊕ τ` (`FrobCodeFamily.sum`): the crossing of a code of `G` through a code of `F` is the adjoint of the passage of
the code of `F` through it. Its codes of the sorts of `F` are those of `F` and those of the sorts of `G` are those of
`G`, definitionally (`sum_code_inl`, `sum_code_inr`).

* `FrobCodeFamily.Carrier.sum`: a carrier of `F` and a carrier of `G` with the two mixed half-braids are one carrier
  of the family; mate carriers sum to mate carriers (`Carrier.sum_mateOf`);
* `FrobCodeFamily.sum_algebraic`, `Carrier.sum_algebraic`: algebraic entries;
* `CodeFamily.MixedCrossing.toFrob`: the mixed crossing of two families of COPY codes is a mixed crossing of the codes
  of Section 13.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- **The passages of the codes of one family through the lines of another** (for Lemma 15.17): `mix s t` is
the passage of the code `s` of `F` through the line of the code `t` of `G`, in the convention of `FrobCodeFamily.T`;
its adjoint is the passage of `t` through the line of `s`. Both are passages with the passage laws keeping the range of
the passed line, and they satisfy the half-braids of three codes from the two families. -/
structure FrobMixedCrossing (F : FrobCodeFamily σ) (G : FrobCodeFamily τ) where
  mix : ∀ s t, Matrix ((G.code t).H × (F.code s).H) ((F.code s).H × (G.code t).H) ℂ
  laws : ∀ s t, FrobPassLaws (F.code s) (mix s t)
  laws_adj : ∀ s t, FrobPassLaws (G.code t) (mix s t)ᴴ
  carrier : ∀ s t, mix s t * ((1 : Matrix (F.code s).H (F.code s).H ℂ) ⊗ₖ (G.code t).P) =
    ((G.code t).P ⊗ₖ (1 : Matrix (F.code s).H (F.code s).H ℂ)) * mix s t
  carrier_adj : ∀ s t, (mix s t)ᴴ * ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (F.code s).P) =
    ((F.code s).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) * (mix s t)ᴴ
  /-- Two codes of `F` and one of `G`. -/
  braid_oon : ∀ s t u, ProbeHalfBraid (F.T s t) (mix s u) (mix t u)
  braid_ono : ∀ s t u, ProbeHalfBraid (mix s t) (F.T s u) (mix u t)ᴴ
  braid_noo : ∀ s t u, ProbeHalfBraid (mix t s)ᴴ (mix u s)ᴴ (F.T t u)
  /-- One code of `F` and two of `G`. -/
  braid_onn : ∀ s t u, ProbeHalfBraid (mix s t) (mix s u) (G.T t u)
  braid_non : ∀ s t u, ProbeHalfBraid (mix t s)ᴴ (G.T s u) (mix t u)
  braid_nno : ∀ s t u, ProbeHalfBraid (G.T s t) (mix u s)ᴴ (mix u t)ᴴ

namespace FrobCodeFamily

variable (F : FrobCodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F G)

/-- The codes of both families. -/
abbrev sumCode : σ ⊕ τ → FrobCode := Sum.elim F.code G.code

/-- The crossings of the codes of both families. -/
def sumT : ∀ x y : σ ⊕ τ, Matrix ((sumCode F G y).H × (sumCode F G x).H) ((sumCode F G x).H × (sumCode F G y).H) ℂ
  | Sum.inl s, Sum.inl t => F.T s t
  | Sum.inl s, Sum.inr t => M.mix s t
  | Sum.inr t, Sum.inl s => (M.mix s t)ᴴ
  | Sum.inr s, Sum.inr t => G.T s t

/-- **The codes of two families with their mixed crossings as one family** (Sections 13 and 15). -/
def sum : FrobCodeFamily (σ ⊕ τ) where
  code := sumCode F G
  T := sumT F G M
  laws
    | Sum.inl s, Sum.inl t => F.laws s t
    | Sum.inl s, Sum.inr t => M.laws s t
    | Sum.inr t, Sum.inl s => M.laws_adj s t
    | Sum.inr s, Sum.inr t => G.laws s t
  carrier
    | Sum.inl s, Sum.inl t => F.carrier s t
    | Sum.inl s, Sum.inr t => M.carrier s t
    | Sum.inr t, Sum.inl s => M.carrier_adj s t
    | Sum.inr s, Sum.inr t => G.carrier s t
  opposite
    | Sum.inl s, Sum.inl t => F.opposite s t
    | Sum.inl _, Sum.inr _ => rfl
    | Sum.inr t, Sum.inl s => congrArg (· * _) (conjTranspose_conjTranspose (M.mix s t)).symm
    | Sum.inr s, Sum.inr t => G.opposite s t
  braid
    | Sum.inl s, Sum.inl t, Sum.inl u => F.braid s t u
    | Sum.inl s, Sum.inl t, Sum.inr u => M.braid_oon s t u
    | Sum.inl s, Sum.inr t, Sum.inl u => M.braid_ono s t u
    | Sum.inr s, Sum.inl t, Sum.inl u => M.braid_noo s t u
    | Sum.inl s, Sum.inr t, Sum.inr u => M.braid_onn s t u
    | Sum.inr s, Sum.inl t, Sum.inr u => M.braid_non s t u
    | Sum.inr s, Sum.inr t, Sum.inl u => M.braid_nno s t u
    | Sum.inr s, Sum.inr t, Sum.inr u => G.braid s t u
  fixesCopy
    | Sum.inl s => F.fixesCopy s
    | Sum.inr t => G.fixesCopy t

/-- **The sum of two algebraic families with algebraic mixed crossings is algebraic** (Section 15). -/
theorem sum_algebraic (hF : F.Algebraic) (hG : G.Algebraic) (hmix : ∀ s t p q, IsAlgebraic ℚ (M.mix s t p q)) :
    (F.sum G M).Algebraic where
  P
    | Sum.inl s => hF.P s
    | Sum.inr t => hG.P t
  m
    | Sum.inl s => hF.m s
    | Sum.inr t => hG.m t
  η
    | Sum.inl s => hF.η s
    | Sum.inr t => hG.η t
  T
    | Sum.inl s, Sum.inl t => hF.T s t
    | Sum.inl s, Sum.inr t => hmix s t
    | Sum.inr t, Sum.inl s => fun p q => SymPlGH.AlgEntries.star (hmix s t q p)
    | Sum.inr s, Sum.inr t => hG.T s t

variable {F G}

namespace Carrier

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The passages of the codes of both families through a carrier. -/
def sumPass (V : F.Carrier Y) (V' : G.Carrier Y) : ∀ x : σ ⊕ τ, Matrix (Y × (sumCode F G x).H) ((sumCode F G x).H × Y) ℂ
  | Sum.inl s => V.pass s
  | Sum.inr t => V'.pass t

/-- **A carrier of both families** (Lemma 13.19): a carrier of the codes of `F` and of those of `G` whose passages braid
with the mixed crossings. -/
def sum (V : F.Carrier Y) (V' : G.Carrier Y) (braid_on : ∀ s t, ProbeHalfBraid (M.mix s t) (V.pass s) (V'.pass t))
    (braid_no : ∀ s t, ProbeHalfBraid (M.mix s t)ᴴ (V'.pass t) (V.pass s)) : (F.sum G M).Carrier Y where
  pass := sumPass V V'
  laws
    | Sum.inl s => V.laws s
    | Sum.inr t => V'.laws t
  braid
    | Sum.inl s, Sum.inl t => V.braid s t
    | Sum.inl s, Sum.inr t => braid_on s t
    | Sum.inr t, Sum.inl s => braid_no s t
    | Sum.inr s, Sum.inr t => V'.braid s t

/-- **The sum of carriers with algebraic passages has algebraic passages.** -/
theorem sum_algebraic (V : F.Carrier Y) (V' : G.Carrier Y)
    (braid_on : ∀ s t, ProbeHalfBraid (M.mix s t) (V.pass s) (V'.pass t))
    (braid_no : ∀ s t, ProbeHalfBraid (M.mix s t)ᴴ (V'.pass t) (V.pass s)) (hV : V.Algebraic) (hV' : V'.Algebraic) :
    (Carrier.sum M V V' braid_on braid_no).Algebraic
  | Sum.inl s => hV s
  | Sum.inr t => hV' t

variable {Y' : Type} [Fintype Y'] [DecidableEq Y']

/-- **Sums of mate carriers are mates** (Theorem 14.1). -/
theorem sum_mateOf {V : F.Carrier Y} {V' : G.Carrier Y} {W : F.Carrier Y'} {W' : G.Carrier Y'}
    {braid_on : ∀ s t, ProbeHalfBraid (M.mix s t) (V.pass s) (V'.pass t)}
    {braid_no : ∀ s t, ProbeHalfBraid (M.mix s t)ᴴ (V'.pass t) (V.pass s)}
    {braid_on' : ∀ s t, ProbeHalfBraid (M.mix s t) (W.pass s) (W'.pass t)}
    {braid_no' : ∀ s t, ProbeHalfBraid (M.mix s t)ᴴ (W'.pass t) (W.pass s)} {e : Y' ≃ Y}
    (h : W.MateOf V e) (h' : W'.MateOf V' e) :
    (Carrier.sum M W W' braid_on' braid_no').MateOf (Carrier.sum M V V' braid_on braid_no) e
  | Sum.inl s => h s
  | Sum.inr t => h' t

end Carrier

end FrobCodeFamily

/-- **The mixed crossing of two families of COPY codes as a mixed crossing of codes of Section 13.** -/
def _root_.SymPlGH.Evaluation.Frames.CodeFamily.MixedCrossing.toFrob {F : SymPlGH.Evaluation.Frames.CodeFamily σ}
    {G : SymPlGH.Evaluation.Frames.CodeFamily τ} (M : SymPlGH.Evaluation.Frames.CodeFamily.MixedCrossing F G) :
    FrobMixedCrossing F.toFrob G.toFrob where
  mix := M.mix
  laws s t := FrobCode.copy_passLaws (M.unitary s t) (M.magic s t)
  laws_adj s t := FrobCode.copy_passLaws (SymPlGH.Evaluation.Frames.CodeFamily.unitary_adj (M.unitary s t))
    (M.magic_adj s t)
  carrier s t := by
    change M.mix s t * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (1 : Matrix (G.X t) (G.X t) ℂ)) =
      ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * M.mix s t
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  carrier_adj s t := by
    change (M.mix s t)ᴴ * ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
      ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ (1 : Matrix (G.X t) (G.X t) ℂ)) * (M.mix s t)ᴴ
    rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.mul_one, Matrix.one_mul]
  braid_oon := M.braid_oon
  braid_ono := M.braid_ono
  braid_noo := M.braid_noo
  braid_onn := M.braid_onn
  braid_non := M.braid_non
  braid_nno := M.braid_nno

end SymPlGH.Evaluation.Odd.Codes
