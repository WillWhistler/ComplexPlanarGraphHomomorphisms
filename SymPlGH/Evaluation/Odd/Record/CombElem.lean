module

public import SymPlGH.Evaluation.Odd.Record.ElemChain
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombCols
public import SymPlGH.Evaluation.Odd.Record.Renew

/-!
# The combs over the prefixes of a letter function

See Section 15.

The static data of the combs over the prefixes `pfx a k` of a letter function (`ElemStatic`, the analogue of
`CombStatic` with the letter actions `Xs` and the passage coefficients `Pi` as data and the first letter given with its
flags and coordinates), and the comb over the prefix of length `k` (`combTreeK`): a first letter, then joins with the
letters `a 1, a 2, …` at the members reached along the left spine. The keys of the letters act on columns: the static
keys and the actions are matrices, the passage keys are the hatted coefficients `X ↦ N(Π X)` (`hatKey`), and the
line-inserted keys insert a line matrix after the key (Lemma 15.24, returning to columns).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace VerificationData
open VerShared (letterCls)
open VerShared (classAverageOp clsL clsR opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (V : VerificationData R laws) in
/-- **The static data of the combs over the prefixes of letter functions** (Section 15), read along
the left spine at the member `i₀` (the right letter of a prefix `A` at the member `jOf A`, the member reached after `A`
when `A` is read from `i₀`, Lemma 15.17): the actions `Xs` of the letter families and the passage coefficients `Pi`;
the static keys and vectors of every prefix and of every letter at every member; the value of a letter as a right
child (its corner family in the layout `letterOps`) and as the first letter (its corner family in the layout
`nodeList`, with the flags and coordinates of the identity and the projected actions `letterRec`); at every join the
schemes splitting the static keys and the vectors (against the keys of the letter at its class `c`), the test keys of
the class three-cycles of the class maps refining the letters, and the Gram key. -/
structure ElemStatic (Fam : VerFamily V.toLetters) (i₀ : Fam.ι) (C : Type) [Fintype C] [DecidableEq C] (d : ℕ) where
  /-- The actions of the letter families. -/
  Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K
  /-- The passage coefficients of a letter across a word. -/
  Pi : (A : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K
  jOf : List (Fin V.pieces) → Fam.ι
  ops : (A : List (Fin V.pieces)) → (Fin A.length → C) →
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
  vops : (A : List (Fin V.pieces)) → (Fin A.length → C) →
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
  rops : Fam.ι → (b : Fin V.pieces) → C →
    List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  rvops : Fam.ι → (b : Fin V.pieces) → C → List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K)
  rval : Fam.ι → Fin V.pieces → C → NodeVal L.K × CombExt.CombE L.K
  rval_spec : ∀ j b c (D₂ : (V.memberOf Fam j).NMor [] [b]),
    D₂.ω = opCoords (V := (V.memberOf Fam j).toShared) [b] ((V.memberOf Fam j).classAverageOp [b] fun _ => c) →
    ∃ (ℓ₂ : List (List (ℕ × ℕ))) (n₂ : ℕ) (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d →
        ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base))),
      (∀ ℓ ∈ ℓ₂, ℓ.length = [b].length) ∧
      IsCornerFamily laws ((V.memberOf Fam j).stateMat [b] D₂) ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) ∧
      (rval j b c).1 = (semTabC R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂)
          (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) ((rops j b c).map (mkey R))
            (fun g => mkey R (Xs b g)) (fun a' k'' k' => hatKey R laws ([b].map V.base) (Pi [b] a' k'' k')) Dr₂),
        vTab R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) (rvops j b c), ℓ₂) ∧
      (rval j b c).2.1.1 = (rops j b c).length ∧ (rval j b c).2.1.2.1 = d ∧ (rval j b c).2.2.1.length = n₂ ∧
      (rval j b c).2.1.2.2 = b.val
  fval : Fin V.pieces → C → NodeVal L.K × CombExt.CombE L.K
  fval_spec : ∀ a c (D : (V.memberOf Fam i₀).NMor [] [a]),
    D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) [a] ((V.memberOf Fam i₀).classAverageOp [a] fun _ => c) →
    ∃ labs : List (List (ℕ × ℕ)), (∀ ℓ ∈ labs, ℓ.length = [a].length) ∧
      IsCornerFamily laws ((V.memberOf Fam i₀).stateMat [a] D) ((V.memberOf Fam i₀).labelFamily [a] D labs) ∧
      (fval a c).1 = (semTabC R ((V.memberOf Fam i₀).labelFamily [a] D labs)
          (CombExt.nodeList ((ops [a] fun _ => c).map (mkey R)) ((List.ofFn (Xs a)).map (mkey R))
            (fun a' k' g => hatKey R laws ([a].map V.base) (Pi [a] a' k' g)) (fun c' a' k' g =>
            mkey R ((1 :: List.ofFn fun g =>
              (V.memberOf Fam i₀).stateMat [a] D * Xs a g * (V.memberOf Fam i₀).stateMat [a] D).get
              ((CombExt.opSel ((V.memberOf Fam i₀).labelFamily [a] D labs) (1 :: List.ofFn fun g =>
                (V.memberOf Fam i₀).stateMat [a] D * Xs a g * (V.memberOf Fam i₀).stateMat [a] D)).get c')) *
              hatKey R laws ([a].map V.base) (Pi [a] a' k' g)) []),
        vTab R ((V.memberOf Fam i₀).labelFamily [a] D labs) (vops [a] fun _ => c), labs) ∧
      (fval a c).2 = CombExt.letterRec ((V.memberOf Fam i₀).labelFamily [a] D labs) (ops [a] fun _ => c).length a.val
        (fun g => (V.memberOf Fam i₀).stateMat [a] D * Xs a g * (V.memberOf Fam i₀).stateMat [a] D)
  sch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List (List Term)
  vsch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List (List (VTerm L.K))
  tests : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List ℕ
  gram : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → ℕ
  sch_spec : ∀ A b cls c, letterCls (clsR A [b] cls) = c →
    (V.memberOf Fam i₀).SchemeSplits A [b] (ops (A ++ [b]) cls) (ops A (clsL A [b] cls)) (rops (jOf A) b c)
      (sch A b cls) ∧
    ∀ s ∈ sch A b cls, ∀ e ∈ s, e.1 < (ops A (clsL A [b] cls)).length ∧ e.2.2.2 < (rops (jOf A) b c).length
  vsch_spec : ∀ A b cls c, letterCls (clsR A [b] cls) = c →
    (V.memberOf Fam i₀).VSchemeSplits A [b] (vops (A ++ [b]) cls) (vops A (clsL A [b] cls)) (rvops (jOf A) b c)
      (vsch A b cls)
  tests_spec : ∀ A b cls, (∀ x y, cls x = cls y → (A ++ [b]).get x = (A ++ [b]).get y) →
    (Fam.F i₀).LiveWord (A ++ [b]) →
    ∃ (ts : List (Fin (ops (A ++ [b]) cls).length)) (gm : Fin (ops (A ++ [b]) cls).length),
    ts.map Fin.val = tests A b cls ∧ gm.val = gram A b cls ∧ (ops (A ++ [b]) cls).get gm = 1 ∧
    (∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (A ++ [b]) ((V.memberOf Fam i₀).permOp (A ++ [b]) g) →
        ∃ q, (V.memberOf Fam i₀).stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q)) ∧
    (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (A ++ [b]) ((V.memberOf Fam i₀).permOp (A ++ [b]) g) ∧
        (V.memberOf Fam i₀).stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q))


variable {V : VerificationData R laws} {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C]
  [DecidableEq C] {d : ℕ}

/-- **The comb over the prefix of length `k`** of the letter function `a` with the class function `cl` (for `k ≥ 1`):
the first letter, then the joins with the letters `a 1, …, a (k - 1)`. -/
def combTreeK (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) :
    ℕ → JVTreeX (recPres L).K (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E
  | 0 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | 1 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | k + 2 => .node (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) (combTreeK St a cl (k + 1))
      (.leaf (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2)

/-- The comb tree at level `k + 1` has size `2 (k + 1) - 1`. -/
theorem size_combTreeK (St : V.ElemStatic Fam i₀ C d) (a : ℕ → Fin V.pieces) (cl : ℕ → C) :
    ∀ k, (combTreeK St a cl (k + 1)).size + 1 = 2 * (k + 1)
  | 0 => rfl
  | k + 1 => by
    simp only [combTreeK, JVTreeX.size]
    have := size_combTreeK St a cl k
    omega

end VerificationData

end SymPlGH.Evaluation.Odd.Record
