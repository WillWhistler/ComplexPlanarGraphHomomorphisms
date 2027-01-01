module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTopDescsLt

/-!
# The tokens of the descriptors of the top labels read by their programs lie in the expression

Lemma 14.36, Theorem 14.1 (the programs of the record).

When the program of the cores lists the visited cores and the data at the tokens of the enlarged root of every
visited core are those of its subterms, the descriptors of the top labels read by `coreTopDescsProgram` at the listed cores
are those of the visited cores (`coreTopDescsProgram_run`), so their tokens lie below the number of the tokens
(`coreTopDescsProgram_flatMap_tok_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr liftBits)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open EvenProg (SubAt rootAt)

section DescPrograms

variable {H : Type} [Group H] [Fintype H] {E A : Type} (eE : BitEncoding E) (eA : BitEncoding A)
  (toksP : Program E (List A) eE (listBitEncoding eA))
  (tagP startP offP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)
  (inPtP outPtP : Program (E × ℕ) H (prodBitEncoding eE NB) (liftBits H))
  (islCP : Program (E × ℕ) Bool (prodBitEncoding eE NB) BB)
  (kindP : Program (E × ℕ) ℕ (prodBitEncoding eE NB) NB)

/-- **The tokens of the descriptors of the top labels at the listed cores lie in the expression**: when the cores
listed are the visited cores, the number of the tokens is that of the expression and the data at the tokens of the
enlarged root of every visited core are those of its subterms. -/
theorem coreTopDescsProgram_flatMap_tok_lt {n : ℕ} {S : CouponSignature n} (inProgram outP : CExpr S → H)
    (carries : Fin S.coupons → Bool) (island islC : CExpr S → Bool) (e : E) (c : CExpr S) (ρ₀ σ₀ : H)
    (cores : List (ℕ × ℕ × ℕ × H))
    (hcores : cores = (visitedCores inProgram outP carries island c ρ₀ σ₀).map
      fun y => (y.1, y.2.2.1, y.2.1.tokens.length, y.2.2.2))
    (hlen : (toksP.run e).length = c.tokens.length)
    (htok : ∀ cl U q v, SubAt c 0 0 (.comp cl U) q v → island (.comp cl U) = true →
      SegTokens tagP startP offP islCP inPtP outPtP inProgram outP carries islC e U (q + cl.tokens.length) (v + nVars cl)) :
    ∀ d ∈ cores.flatMap (fun y => (coreTopDescsProgram eE eA toksP tagP startP inPtP outPtP islCP kindP).run (y, e)),
      d.2.1 < (toksP.run e).length := by
  intro d hd
  rw [hcores, List.flatMap_map] at hd
  obtain ⟨y, hy, hdy⟩ := List.mem_flatMap.mp hd
  obtain ⟨cl, q, v, hsub, hisl, ha, hU⟩ := visitedCores_place inProgram outP carries island hy
  have hT := htok cl y.2.1 q v hsub hisl
  rw [← ha] at hT
  rw [coreTopDescsProgram_run eE eA toksP tagP startP offP inPtP outPtP islCP kindP inProgram outP carries islC e y.1 y.2.1
    y.2.2.1 _ y.2.2.2 hT (by rw [hlen]; exact subAt_tokens_le hU)] at hdy
  rw [hlen]
  exact coreTopDescs_tok_lt inProgram outP carries island islC (fun t => kindP.run (e, t)) c ρ₀ σ₀
    (mem_topDescs inProgram outP carries island islC (fun t => kindP.run (e, t)) hy hdy)

end DescPrograms

end SymPlGH.Evaluation.Odd.Record
