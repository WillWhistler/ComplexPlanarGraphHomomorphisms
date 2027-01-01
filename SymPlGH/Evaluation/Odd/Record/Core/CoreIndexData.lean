module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegments
public import SymPlGH.Evaluation.Odd.Record.FoldRefsParts

/-!
# The visited core at an index of the core data

Lemma 14.36.

The core data read off the environment (`coreDataProgram`) are the visited cores, each given by its root token, the first
token of its enlarged root, the number of its tokens and the right lift of its site (`coreDataProgram_run`), and the visited
cores are listed in the order of their root tokens (`pairwise_visitedCores`). So a visited core `y` whose data stand at
an index `i` of the core data is the visited core at `i` (`visitedCores_getElem_of_coreDataP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (SubAt rootAt)

section Index

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (islP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (coreP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB) (ρ₀ σ₀ : H)

/-- **A visited core whose data stand at an index of the core data is the visited core at that index**
(`coreDataProgram_run`, `pairwise_visitedCores`, `getElem_eq_of_map_pairwise`). -/
theorem visitedCores_getElem_of_coreDataP {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) (e : E) (c : CExpr S)
    (hlen : (toksP.run e).length = c.tokens.length)
    (Ht : SegTokens tagP startP offP islP inPtP outPtP inProgram outP carries island e c 0 0)
    (hcore : ∀ f g q v, SubAt c 0 0 (.comp f g) q v → coreP.run (e, rootAt q (.comp f g)) = island (.comp f g))
    {i : ℕ} (hi : i < ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e).length)
    {y : ℕ × CExpr S × ℕ × H} (hy : y ∈ visitedCores inProgram outP carries island c ρ₀ σ₀)
    (he : ((coreDataProgram eE eA toksP tagP startP islP inPtP outPtP coreP ρ₀ σ₀).run e)[i] =
      (y.1, y.2.2.1, y.2.1.tokens.length, y.2.2.2)) :
    ∃ h : i < (visitedCores inProgram outP carries island c ρ₀ σ₀).length,
      (visitedCores inProgram outP carries island c ρ₀ σ₀)[i] = y := by
  have hr := coreDataProgram_run eE eA toksP tagP startP offP islP inPtP outPtP coreP ρ₀ σ₀ inProgram outP carries island e c
    hlen Ht hcore
  have hi' : i < ((visitedCores inProgram outP carries island c ρ₀ σ₀).map
      fun x => (x.1, x.2.2.1, x.2.1.tokens.length, x.2.2.2)).length := hr ▸ hi
  exact getElem_eq_of_map_pairwise (fun x : ℕ × CExpr S × ℕ × H => (x.1, x.2.2.1, x.2.1.tokens.length, x.2.2.2))
    Prod.fst (pairwise_visitedCores inProgram outP carries island c ρ₀ σ₀) hy hi' ((List.getElem_of_eq hr hi).symm.trans he)

end Index

end SymPlGH.Evaluation.Odd.Record
