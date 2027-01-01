module

public import SymPlGH.Evaluation.Odd.Record.ElemChain
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombNode
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombSplits
public import SymPlGH.Evaluation.Odd.Record.JoinColumns
public import SymPlGH.Evaluation.Odd.Record.JoinVec
public import SymPlGH.Evaluation.Odd.Record.Renew
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt

/-!
# The combs over the prefixes of a letter function, at a family of members

See Section 15.

The static data of the combs over the prefixes `pfx a k` of a letter function at a family of members of the phase
calculation over an abstract action (`PhaseFamily.ElemStatic`): the letter actions `Xs` and the passage coefficients
`Pi` as data; the static keys and vectors of every prefix and of every letter at every member; the value of a letter
as a right child at the member reached after the prefix (its corner family in the layout `letterOps`) and as the first
letter at the reading member `i₀` (its corner family in the layout `nodeList`, with the flags and coordinates of the
identity and the projected actions `letterRec`); and the schemes, tests and Gram key of every join. The comb over the
prefix of length `k` (`PhaseFamily.combTreeK`): a first letter, then joins with the letters `a 1, a 2, …` at the members
reached along the left spine. The keys of the letters act on columns: the static keys and the actions are matrices, the
passage keys are the hatted coefficients `X ↦ N(Π X)` (`hatKey`), and the line-inserted keys insert a line matrix after
the key (Lemma 15.24, returning to columns).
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

namespace PhaseFamily

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

open VerificationData (classThreeCycles)
open VerShared (letterCls)
open VerShared (opCoords classAverageOp permOp clsR clsL)

variable (F : PhaseFamily A) in
/-- **The static data of the combs over the prefixes of letter functions** (Section 15), read along
the left spine at the member `i₀` (the right letter of a prefix `A` at the member `jOf A`, the member reached after `A`
when `A` is read from `i₀`, Lemma 15.17): the actions `Xs` of the letter families and the passage coefficients `Pi`;
the static keys and vectors of every prefix and of every letter at every member; the value of a letter as a right
child (its corner family in the layout `letterOps`) and as the first letter (its corner family in the layout
`nodeList`, with the flags and coordinates of the identity and the projected actions `letterRec`); at every join whose
left prefix `A` reaches the member `jOf A` from `i₀` the schemes splitting the static keys and the vectors (against the
keys of the letter at its class `c` at that member), and, when the joined word reaches the member `jOf (A ++ [b])`,
the test keys of the class three-cycles of the class maps refining the letters and the Gram key. -/
structure ElemStatic (i₀ : F.ι) (Cl : Type) [Fintype Cl] [DecidableEq Cl] (d : ℕ) where
  /-- The actions of the letter families. -/
  Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K
  /-- The passage coefficients of a letter across a word. -/
  Pi : (A : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K
  jOf : List (Fin V.pieces) → F.ι
  ops : (A : List (Fin V.pieces)) → (Fin A.length → Cl) →
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
  vops : (A : List (Fin V.pieces)) → (Fin A.length → Cl) →
    List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K)
  rops : F.ι → (b : Fin V.pieces) → Cl →
    List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  rvops : F.ι → (b : Fin V.pieces) → Cl →
    List (Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × Unit) L.K)
  rval : F.ι → Fin V.pieces → Cl → NodeVal L.K × CombExt.CombE L.K
  rval_spec : ∀ j b c (D₂ : (F.F j).NMor [] [b]),
    D₂.ω = opCoords (V := V) [b] (V.classAverageOp [b] fun _ => c) →
    ∃ (ℓ₂ : List (List (ℕ × ℕ))) (n₂ : ℕ) (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d →
        ColKey R (R.Reg × WordIdx R.letterDim ([b].map V.base))),
      (∀ ℓ ∈ ℓ₂, ℓ.length = [b].length) ∧
      IsCornerFamily laws (PhaseComp.stateMat [b] D₂) (PhaseComp.labelFamily [b] D₂ ℓ₂) ∧
      (rval j b c).1 = (semTabC R (PhaseComp.labelFamily [b] D₂ ℓ₂)
          (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) ((rops j b c).map (mkey R))
            (fun g => mkey R (Xs b g)) (fun a' k'' k' => hatKey R laws ([b].map V.base) (Pi [b] a' k'' k')) Dr₂),
        vTab R (PhaseComp.labelFamily [b] D₂ ℓ₂) (rvops j b c), ℓ₂) ∧
      (rval j b c).2.1.1 = (rops j b c).length ∧ (rval j b c).2.1.2.1 = d ∧ (rval j b c).2.2.1.length = n₂ ∧
      (rval j b c).2.1.2.2 = b.val
  fval : Fin V.pieces → Cl → NodeVal L.K × CombExt.CombE L.K
  fval_spec : ∀ a c (D : (F.F i₀).NMor [] [a]),
    D.ω = opCoords (V := V) [a] (V.classAverageOp [a] fun _ => c) →
    ∃ labs : List (List (ℕ × ℕ)), (∀ ℓ ∈ labs, ℓ.length = [a].length) ∧
      IsCornerFamily laws (PhaseComp.stateMat [a] D) (PhaseComp.labelFamily [a] D labs) ∧
      (fval a c).1 = (semTabC R (PhaseComp.labelFamily [a] D labs)
          (CombExt.nodeList ((ops [a] fun _ => c).map (mkey R)) ((List.ofFn (Xs a)).map (mkey R))
            (fun a' k' g => hatKey R laws ([a].map V.base) (Pi [a] a' k' g)) (fun c' a' k' g =>
            mkey R ((1 :: List.ofFn fun g =>
              PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D).get
              ((CombExt.opSel (PhaseComp.labelFamily [a] D labs) (1 :: List.ofFn fun g =>
                PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D)).get c')) *
              hatKey R laws ([a].map V.base) (Pi [a] a' k' g)) []),
        vTab R (PhaseComp.labelFamily [a] D labs) (vops [a] fun _ => c), labs) ∧
      (fval a c).2 = CombExt.letterRec (PhaseComp.labelFamily [a] D labs) (ops [a] fun _ => c).length a.val
        (fun g => PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D)
  sch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → Cl) → List (List Term)
  vsch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → Cl) → List (List (VTerm L.K))
  tests : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → Cl) → List ℕ
  gram : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → Cl) → ℕ
  sch_spec : ∀ A b cls c, F.trm i₀ A = some (jOf A) → letterCls (clsR A [b] cls) = c →
    V.SchemeSplits A [b] (ops (A ++ [b]) cls) (ops A (clsL A [b] cls)) (rops (jOf A) b c) (sch A b cls) ∧
    ∀ s ∈ sch A b cls, ∀ e ∈ s, e.1 < (ops A (clsL A [b] cls)).length ∧ e.2.2.2 < (rops (jOf A) b c).length
  vsch_spec : ∀ A b cls c, F.trm i₀ A = some (jOf A) → letterCls (clsR A [b] cls) = c →
    V.VSchemeSplits A [b] (vops (A ++ [b]) cls) (vops A (clsL A [b] cls)) (rvops (jOf A) b c) (vsch A b cls)
  tests_spec : ∀ A b cls, F.trm i₀ (A ++ [b]) = some (jOf (A ++ [b])) →
    (∀ x y, cls x = cls y → (A ++ [b]).get x = (A ++ [b]).get y) →
    (F.F i₀).LiveWord (A ++ [b]) →
    ∃ (ts : List (Fin (ops (A ++ [b]) cls).length)) (gm : Fin (ops (A ++ [b]) cls).length),
    ts.map Fin.val = tests A b cls ∧ gm.val = gram A b cls ∧ (ops (A ++ [b]) cls).get gm = 1 ∧
    (∀ g ∈ classThreeCycles cls, ∀ S : (F.F i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := V) (A ++ [b]) (V.permOp (A ++ [b]) g) →
        ∃ q, PhaseComp.stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q)) ∧
    (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (F.F i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := V) (A ++ [b]) (V.permOp (A ++ [b]) g) ∧
        PhaseComp.stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q))

variable {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The comb over the prefix of length `k`** of the letter function `a` with the class function `cl` (for `k ≥ 1`):
the first letter, then the joins with the letters `a 1, …, a (k - 1)`. -/
def combTreeK (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ℕ → JVTreeX (recPres L).K (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E
  | 0 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | 1 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | k + 2 => .node (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) (combTreeK St a cl (k + 1))
      (.leaf (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).1
        (St.rval (St.jOf (pfx a (k + 1))) (a (k + 1)) (cl (k + 1))).2)

/-- The comb tree at level `k + 1`, at a family of members, has size `2 (k + 1) - 1`. -/
theorem size_combTreeK (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ∀ k, (combTreeK St a cl (k + 1)).size + 1 = 2 * (k + 1)
  | 0 => rfl
  | k + 1 => by
    simp only [combTreeK, JVTreeX.size]
    have := size_combTreeK St a cl k
    omega

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
