module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkParams
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeWalk
public import SymPlGH.Complexity.Structured.NaturalListSum

/-!
# The lengths of the output words of the subterms

Lemma 14.37: the probe walk cuts the
output selected word of a tensor product at the length of the output word of its first arm. Along a composite the
output word of the first arm is the input word of the second, so the difference of the lengths of the output and the
input words is additive over the tokens: the length of the output word of an expanding subterm plus the input parts of
its tokens is the length of its input word plus the output parts of its tokens (`outLen_parts`). Hence the length of
the output word at the root of a subterm is read off the record of its input length and the tokens of the subterm
(`oLP`, `oLP_root`), by two sums over the tokens and no fold.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CToken ctokenBits CompressedExpansion OExpr portWordAt WordProgram)
open SymPlGH.Record.Direct.CompileProg (NB BB ifProgram ifProgram_run)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The parts of the tokens -/

section Parts

variable (outK inK' lenP : ℕ → ℕ)

/-- **The part of a token in the length of the output word**: the output of a coupon, one letter at a reader, the
output port of a table entry, the word of an identity, twice the word of a cup. -/
def oPart (t : CToken) : ℕ :=
  if t.1 = 0 then outK t.2.1
  else if t.1 = 1 then 1
  else if t.1 = 2 then lenP t.2.2.2.1
  else if t.1 = 3 then lenP t.2.2.1.1
  else if t.1 = 4 then lenP t.2.2.1.1 + lenP t.2.2.1.1
  else 0

/-- **The part of a token in the length of the input word**: the input of a coupon, one letter at a reader, the input
port of a table entry, the word of an identity, twice the word of a cap. -/
def iPart (t : CToken) : ℕ :=
  if t.1 = 0 then inK' t.2.1
  else if t.1 = 1 then 1
  else if t.1 = 2 ∨ t.1 = 3 then lenP t.2.2.1.1
  else if t.1 = 5 then lenP t.2.2.1.1 + lenP t.2.2.1.1
  else 0

end Parts

/-- The length of the output word of a coupon. -/
def outK (k : ℕ) : ℕ := if h : k < R.signature.coupons then (R.signature.output ⟨k, h⟩).length else 0

/-! ## Expansions of the parts -/

section Expand

variable {n : ℕ} {S : CouponSignature n} {X : CompressedExpansion S} {ws : WordProgram}

/-- The arms of an expandable composite are expandable. -/
theorem expandVars_comp_some {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.comp f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr S u v) (pf : List ℕ) (Eg : Σ u v, OExpr S u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) ∧ Eg.1 = Ef.2.1 := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v0 e pf v w e' pg hf hg
    split_ifs at h with hv
    exact ⟨_, _, _, _, hf, hg, hv⟩
  · exact absurd h (by simp)

/-- The arms of an expandable tensor product are expandable. -/
theorem expandVars_tensor_some {f g : CExpr S} {E : Σ u v, OExpr S u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws (.tensor f g) = some (E, ps)) :
    ∃ (Ef : Σ u v, OExpr S u v) (pf : List ℕ) (Eg : Σ u v, OExpr S u v) (pg : List ℕ),
      CExpr.expandVars X ws f = some (Ef, pf) ∧ CExpr.expandVars X ws g = some (Eg, pg) := by
  simp only [CExpr.expandVars] at h
  split at h
  · rename_i u v e pf u' v' e' pg hf hg
    exact ⟨_, _, _, _, hf, hg⟩
  · exact absurd h (by simp)

/-- **A subterm of an expanding expression expands.** -/
theorem SubAt.expands {c s : CExpr S} {q v : ℕ} (hs : SubAt c 0 0 s q v)
    (hc : ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws c = some (E, ps)) :
    ∃ (E : Σ u v, OExpr S u v) (ps : List ℕ), CExpr.expandVars X ws s = some (E, ps) := by
  induction hs with
  | refl => exact hc
  | compL _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      obtain ⟨Ef, pf, _, _, hf, _, _⟩ := expandVars_comp_some h
      exact ⟨Ef, pf, hf⟩
  | compR _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      obtain ⟨_, _, Eg, pg, _, hg, _⟩ := expandVars_comp_some h
      exact ⟨Eg, pg, hg⟩
  | tens_l _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      obtain ⟨Ef, pf, _, _, hf, _⟩ := expandVars_tensor_some h
      exact ⟨Ef, pf, hf⟩
  | tens_r _ ih =>
      obtain ⟨E, ps, h⟩ := ih
      obtain ⟨_, _, Eg, pg, _, hg⟩ := expandVars_tensor_some h
      exact ⟨Eg, pg, hg⟩

end Expand

/-! ## The additive form of the output length -/

section Additive

variable (X : CompressedExpansion R.signature) (ws : WordProgram) (lenP : ℕ → ℕ)
  (hlen : ∀ w, (portWordAt ws w).length = lenP w.1)

include hlen in
/-- **The length of the output word plus the input parts is the length of the input word plus the output parts**, at
an expanding subterm: along a composite the output word of the first arm is the input word of the second. -/
theorem outLen_parts : ∀ (s : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ},
    CExpr.expandVars X ws s = some (E, ps) →
      outLenC ws s + (s.tokens.map (iPart (inK (R := R)) lenP)).sum =
        inLen ws s + (s.tokens.map (oPart (outK (R := R)) lenP)).sum
  | .occ k, _, _, _ => by
      simp [CExpr.tokens, iPart, oPart, inK, outK, outLenC, inLen, k.isLt]
      omega
  | .read _, _, _, _ => by simp [CExpr.tokens, iPart, oPart, outLenC, inLen]
  | .table l s t, _, _, _ => by
      simp only [CExpr.tokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, iPart, oPart, outLenC,
        inLen, hlen]
      simp
      omega
  | .identity w, _, _, _ => by
      simp only [CExpr.tokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, iPart, oPart, outLenC,
        inLen, hlen]
      simp
  | .cup w, _, _, _ => by
      simp only [CExpr.tokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, iPart, oPart, outLenC,
        inLen, hlen]
      simp
  | .cap w, _, _, _ => by
      simp only [CExpr.tokens, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, iPart, oPart, outLenC,
        inLen, hlen]
      simp
  | .select ls, _, _, _ => by
      have h1 : (ls.map SymPlGH.Record.Direct.CExpr.letterTok).map (iPart (inK (R := R)) lenP) =
          ls.map fun _ => 0 := by
        simp [Function.comp_def, iPart]
      have h2 : (ls.map SymPlGH.Record.Direct.CExpr.letterTok).map (oPart (outK (R := R)) lenP) =
          ls.map fun _ => 0 := by
        simp [Function.comp_def, oPart]
      simp only [CExpr.tokens, List.map_cons, List.sum_cons, h1, h2, outLenC, inLen]
      simp [iPart, oPart]
  | .comp f g, E, ps, h => by
      obtain ⟨Ef, pf, Eg, pg, hf, hg, hv⟩ := expandVars_comp_some h
      have ihf := outLen_parts f hf
      have ihg := outLen_parts g hg
      have h1 := outLenC_spec X ws f hf
      have h2 := inLen_spec X ws g hg
      rw [hv] at h2
      simp only [CExpr.tokens, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, outLenC, inLen]
      have h3 : iPart (inK (R := R)) lenP SymPlGH.Record.Direct.compTok = 0 := by simp [iPart]
      have h4 : oPart (outK (R := R)) lenP SymPlGH.Record.Direct.compTok = 0 := by simp [oPart]
      rw [h3, h4]
      omega
  | .tensor f g, E, ps, h => by
      obtain ⟨Ef, pf, Eg, pg, hf, hg⟩ := expandVars_tensor_some h
      have ihf := outLen_parts f hf
      have ihg := outLen_parts g hg
      simp only [CExpr.tokens, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, outLenC, inLen]
      have h3 : iPart (inK (R := R)) lenP SymPlGH.Record.Direct.tensTok = 0 := by simp [iPart]
      have h4 : oPart (outK (R := R)) lenP SymPlGH.Record.Direct.tensTok = 0 := by simp [oPart]
      rw [h3, h4]
      omega

include hlen in
/-- **The length of the output word from the input length and the parts.** -/
theorem outLen_eq_parts (s : CExpr R.signature) {E : Σ u v, OExpr R.signature u v} {ps : List ℕ}
    (h : CExpr.expandVars X ws s = some (E, ps)) :
    outLenC ws s = inLen ws s + (s.tokens.map (oPart (outK (R := R)) lenP)).sum -
      (s.tokens.map (iPart (inK (R := R)) lenP)).sum := by
  have := outLen_parts X ws lenP hlen s h
  omega

end Additive

/-! ## The output length as a program -/

section Program

/-- The length of the output word of a coupon, on numbers, as a table. -/
def outKP : Program ℕ ℕ NB NB :=
  fixedFiniteValueTableProgram NB NB (List.range R.signature.coupons) (outK (R := R)) 0

/-- The output length program returns the output length of the coupon. -/
@[simp] theorem outKP_run (k : ℕ) : (outKP (R := R)).run k = outK (R := R) k := by
  by_cases hk : k < R.signature.coupons
  · exact fixedFiniteValueTableProgram_mem _ _ _ _ _ _ (List.mem_range.mpr hk)
  · rw [outKP, table_run_of_not_mem _ _ _ _ _ _ (by simpa using hk)]
    simp [outK, hk]

local notation "TB" => prodBitEncoding ctokenBits (listBitEncoding NB)

/-- The tag of a token with the lengths. -/
def ptTag : Program (CToken × List ℕ) ℕ TB NB := (projectFirst _ _).comp (projectFirst _ _)
/-- The number of a token with the lengths. -/
def ptNum : Program (CToken × List ℕ) ℕ TB NB := (projectFirst _ _).comp ((projectSecond _ _).comp (projectFirst _ _))
/-- The length of the node of the first port of a token. -/
def ptLen1 : Program (CToken × List ℕ) ℕ TB NB :=
  getDP ((projectFirst _ _).comp ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))) (projectSecond _ _) 0
/-- The length of the node of the second port of a token. -/
def ptLen2 : Program (CToken × List ℕ) ℕ TB NB :=
  getDP ((projectFirst _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp ((projectSecond _ _).comp
    (projectFirst _ _))))) (projectSecond _ _) 0

/-- The tag program returns the tag of the token. -/
@[simp] theorem ptTag_run (x : CToken × List ℕ) : ptTag.run x = x.1.1 := rfl
/-- The number program returns the number of the token. -/
@[simp] theorem ptNum_run (x : CToken × List ℕ) : ptNum.run x = x.1.2.1 := rfl
/-- The first-length program returns the length at the first index of the token, with default `0`. -/
@[simp] theorem ptLen1_run (x : CToken × List ℕ) : ptLen1.run x = x.2.getD x.1.2.2.1.1 0 := by simp [ptLen1]
/-- The second-length program returns the length at the second index of the token, with default `0`. -/
@[simp] theorem ptLen2_run (x : CToken × List ℕ) : ptLen2.run x = x.2.getD x.1.2.2.2.1 0 := by simp [ptLen2]

/-- **The output part of a token**, as a program. -/
def oPartProgram : Program (CToken × List ℕ) ℕ TB NB :=
  ifProgram (isNatProgram ptTag 0) ((outKP (R := R)).comp ptNum)
    (ifProgram (isNatProgram ptTag 1) (constant _ NB 1)
      (ifProgram (isNatProgram ptTag 2) ptLen2
        (ifProgram (isNatProgram ptTag 3) ptLen1
          (ifProgram (isNatProgram ptTag 4) (addP ptLen1 ptLen1) (constant _ NB 0)))))

/-- **The input part of a token**, as a program. -/
def iPartProgram : Program (CToken × List ℕ) ℕ TB NB :=
  ifProgram (isNatProgram ptTag 0) ((inKP (R := R)).comp ptNum)
    (ifProgram (isNatProgram ptTag 1) (constant _ NB 1)
      (ifProgram (orBP (isNatProgram ptTag 2) (isNatProgram ptTag 3)) ptLen1
        (ifProgram (isNatProgram ptTag 5) (addP ptLen1 ptLen1) (constant _ NB 0))))

/-- The output part program computes the output length contributed by a token. -/
theorem oPartProgram_run (t : CToken) (lens : List ℕ) :
    (oPartProgram (R := R)).run (t, lens) = oPart (outK (R := R)) (fun j => lens.getD j 0) t := by
  unfold oPartProgram oPart
  by_cases h0 : t.1 = 0
  · simp [h0]
  by_cases h1 : t.1 = 1
  · simp [h1]
  by_cases h2 : t.1 = 2
  · simp [h2]
  by_cases h3 : t.1 = 3
  · simp [h3]
  by_cases h4 : t.1 = 4
  · simp [h4]
  · simp [h0, h1, h2, h3, h4]

/-- The input part program computes the input length contributed by a token. -/
theorem iPartProgram_run (t : CToken) (lens : List ℕ) :
    (iPartProgram (R := R)).run (t, lens) = iPart (inK (R := R)) (fun j => lens.getD j 0) t := by
  unfold iPartProgram iPart
  by_cases h0 : t.1 = 0
  · simp [h0]
  by_cases h1 : t.1 = 1
  · simp [h1]
  by_cases h23 : t.1 = 2 ∨ t.1 = 3
  · rcases h23 with h | h <;> simp [h]
  have h2 : t.1 ≠ 2 := fun h => h23 (Or.inl h)
  have h3 : t.1 ≠ 3 := fun h => h23 (Or.inr h)
  by_cases h5 : t.1 = 5
  · simp [h5]
  · simp [h0, h1, h2, h3, h5]

/-- The sum of the parts of the tokens of a list, with the lengths. -/
def partsSumProgram (part : Program (CToken × List ℕ) ℕ TB NB) :
    Program (List CToken × List ℕ) ℕ (prodBitEncoding (listBitEncoding ctokenBits) (listBitEncoding NB)) NB :=
  naturalListSum.comp ((mapFramedList part).comp (attachRetainedToFramedList ctokenBits (listBitEncoding NB)))

/-- The parts sum program adds the parts of the tokens. -/
theorem partsSumProgram_run (part : Program (CToken × List ℕ) ℕ TB NB) (ts : List CToken) (lens : List ℕ) :
    (partsSumProgram part).run (ts, lens) = (ts.map fun t => part.run (t, lens)).sum := by
  simp [partsSumProgram, Function.comp_def]

variable {Λ : Type} [CommGroup Λ] {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b}
  {val : Λ →* L.Kˣ} (T : EvenTables M hsize Λ val) (LB : LedgerOps Λ) (Gl : List ℕ) (d : ℕ)

local notation "PI" => WEnv T Gl d × ℕ
local notation "PE" => prodBitEncoding (wenvBits T LB Gl d) NB

/-- The lengths of the nodes of the program of the environment. -/
def pLens : Program PI (List ℕ) PE (listBitEncoding NB) :=
  (projectFirst _ _).comp ((projectSecond _ _).comp (pCtx T LB Gl d))

/-- The lengths program returns the lengths field of a probe input. -/
@[simp] theorem pLens_run (x : PI) : (pLens T LB Gl d).run x = x.1.2.1.1.1.2.1 := rfl

end Program

end SymPlGH.Evaluation.Odd.Record.EvenProg
