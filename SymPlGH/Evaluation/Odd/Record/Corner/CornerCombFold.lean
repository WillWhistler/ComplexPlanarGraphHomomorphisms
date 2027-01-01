module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerCombNode

/-!
# The compressed corner algebras along a comb: the fold

See Section 15.

A comb over a word `A b₁ … b_k` (every right child a letter) is evaluated by the fold with the extension `combX`. Along
its left spine, read at one member `i₀` of a family, the value of every prefix is the value of its corner family at the
keys `nodeList`, the derived keys being the products of operators `OpC c` with the passage coefficients `Pi`, where the
`OpC c` belong to a class `Adm` of operators closed under the projected candidates (`CombLaws`). The static keys of the
fold and the values of the letters are given by `CombStatic`.

* `schemeSplits_extend`: schemes reading only the first keys of the children split the keys against any extensions of
  the children's lists.
* `CombLaws`: the operator laws of the compressed algebras along a comb (Lemma 15.24): the actions `Xs` of the
  letter families, the passage coefficients `Pi`, the class `Adm` and the candidate operators `cand` with their splits,
  the receiver split, the preservation of the corners by `Pi`.
* `CombStatic`: the static keys of the fold along a comb and the values of the letters.
* `IsComb`, `CombInv`, `combTree_eval`: **the fold over a comb computes, at every prefix, the value of its corner
  family in the layout `nodeList`**.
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

namespace VerificationData
open VerShared (chainOn classAverageOp clsL clsL_refines clsR opCoords permOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The operator laws of the compressed corner algebras along a comb** (Section 15), read at the member `i₀`
of a family: the actions `Xs b g` of the family of every letter, the passage coefficients `Pi A a k' k` of the letter
`a` across a word `A`, a class `Adm A` of operators of `A` (the actions of the corner states and the identity), and
for an admissible `O` the candidate operators `cand A b O g` (the action of the corner state of `O` tensored with the
member `g` of the letter `b`): they split on chain composites into `O · Pi A b k' g` on the left and `Xs b k'` on the
letter, keep right-linear vectors right-linear, and their projections by the corner of `A b` are admissible; the
identity and the projected actions of the letters are admissible; the passage coefficients split by the receiver split
and preserve the corners. -/
structure CombLaws (Fam : VerFamily V.toLetters) (i₀ : Fam.ι) (C : Type) [Fintype C] [DecidableEq C] (d : ℕ) where
  /-- The actions of the family of a letter. -/
  Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K
  /-- The passage coefficients of a letter across a word. -/
  Pi : (A : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K
  /-- The admissible operators of a word. -/
  Adm : (A : List (Fin V.pieces)) →
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K → Prop
  /-- The candidate operators. -/
  cand : (A : List (Fin V.pieces)) → (b : Fin V.pieces) →
    Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K
  cand_split : ∀ A b O g, Adm A O → ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    cand A b O g * chainOn (V := V.toShared) A [b] X₁ X₂ =
      ∑ k', chainOn (V := V.toShared) A [b] (O * Pi A b k' g * X₁) (Xs b k' * X₂)
  cand_rightLin : ∀ A b O g, Adm A O → ∀ v : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) (R.Reg × Unit) L.K,
    R.RightLinVec laws v → R.RightLinVec laws (cand A b O g * v)
  adm_one : ∀ A, Adm A 1
  adm_cand : ∀ A b O g (cls : Fin (A ++ [b]).length → C) (D : (V.memberOf Fam i₀).NMor [] (A ++ [b])),
    D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (A ++ [b]) ((V.memberOf Fam i₀).classAverageOp (A ++ [b]) cls) →
    ∀ 𝔇 : Matrix (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base))
      (R.Reg × WordIdx R.letterDim ((A ++ [b]).map V.base)) L.K,
    (V.memberOf Fam i₀).stateMat (A ++ [b]) D = 𝔇 → Adm A O → Adm (A ++ [b]) (𝔇 * cand A b O g * 𝔇)
  adm_letter : ∀ a g (cls : Fin [a].length → C) (D : (V.memberOf Fam i₀).NMor [] [a]),
    D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) [a] ((V.memberOf Fam i₀).classAverageOp [a] cls) →
    ∀ 𝔇 : Matrix (R.Reg × WordIdx R.letterDim ([a].map V.base)) (R.Reg × WordIdx R.letterDim ([a].map V.base)) L.K,
    (V.memberOf Fam i₀).stateMat [a] D = 𝔇 → Adm [a] (𝔇 * Xs a g * 𝔇)
  receiver : ∀ A b a k'' k X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    Pi (A ++ [b]) a k'' k * chainOn (V := V.toShared) A [b] X₁ X₂ =
      ∑ k', chainOn (V := V.toShared) A [b] (Pi A a k' k * X₁) (Pi [b] a k'' k' * X₂)
  corner : ∀ A (cls : Fin A.length → C) (D : (V.memberOf Fam i₀).NMor [] A),
    D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) A ((V.memberOf Fam i₀).classAverageOp A cls) →
    ∀ 𝔇 : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K,
    (V.memberOf Fam i₀).stateMat A D = 𝔇 →
    ∀ a k' k (v : Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K),
      R.RightLinVec laws v → 𝔇 * v = v → R.RightLinVec laws (Pi A a k' k * v) ∧ 𝔇 * (Pi A a k' k * v) = Pi A a k' k * v

variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

/-- **The value of a prefix of a comb** (Section 15): read at the member `i₀`, the value `v` of the
word `A` with class map `cls` is the value of the corner family of the class average of `cls` at the keys
`nodeList (opsF A cls) C₀ (Pi A) (OpC · Pi A) Ls` and the vectors `vopsF A cls`, with admissible `OpC c`, and the
record of `v` gives the numbers of static keys, of candidates and of flagged keys. -/
def CombInv (Λ : V.CombLaws Fam i₀ C d)
    (opsF : (A : List (Fin V.pieces)) → (Fin A.length → C) →
      List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (vopsF : (A : List (Fin V.pieces)) → (Fin A.length → C) →
      List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × Unit) L.K))
    (A : List (Fin V.pieces)) (cls : Fin A.length → C) (v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  ∃ (labs : List (List (ℕ × ℕ)))
    (C₀ Ls : List (Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K))
    (n : ℕ) (OpC : Fin n →
      Matrix (R.Reg × WordIdx R.letterDim (A.map V.base)) (R.Reg × WordIdx R.letterDim (A.map V.base)) L.K)
    (D : (V.memberOf Fam i₀).NMor [] A),
    D.ω = opCoords (V := (V.memberOf Fam i₀).toShared) A ((V.memberOf Fam i₀).classAverageOp A cls) ∧
    (∀ c, Λ.Adm A (OpC c)) ∧ (∀ ℓ ∈ labs, ℓ.length = A.length) ∧
    IsCornerFamily laws ((V.memberOf Fam i₀).stateMat A D) ((V.memberOf Fam i₀).labelFamily A D labs) ∧
    v.1 = (semTab R ((V.memberOf Fam i₀).labelFamily A D labs)
        (CombExt.nodeList (opsF A cls) C₀ (Λ.Pi A) (fun c a k' g => OpC c * Λ.Pi A a k' g) Ls),
      vTab R ((V.memberOf Fam i₀).labelFamily A D labs) (vopsF A cls), labs) ∧
    v.2.1.1 = (opsF A cls).length ∧ v.2.1.2.1 = C₀.length ∧ v.2.2.1.length = n

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
variable {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

/-- The class of the letter of a one-letter word. -/
abbrev letterCls {b : Fin V.pieces} {C : Type} (cls : Fin [b].length → C) : C := cls ⟨0, Nat.zero_lt_one⟩

end VerShared

namespace VerificationData
open VerShared (letterCls)

open VerShared (chainOn classAverageOp clsL clsL_refines clsR opCoords permOp)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
variable {Fam : VerFamily V.toLetters} {i₀ : Fam.ι} {C : Type} [Fintype C] [DecidableEq C] {d : ℕ}

variable (V) in
/-- **The static keys of the fold along a comb and the values of its letters**, read along the left spine at the
member `i₀` (the right letter of a prefix `A` at the member `jOf A` reached at the right end of `A`): the static keys
and vectors of every prefix and of every letter at every member; the value of a letter as a right child (the tables of
its corner family in the layout `letterOps` with its record) and as the first letter (`CombInv`); at every join the
schemes splitting the static keys (reading only the static keys of the children) and the vectors, the test keys of the
class three-cycles and the Gram key. -/
structure CombStatic (Λ : V.CombLaws Fam i₀ C d) where
  jOf : List (Fin V.pieces) → Fam.ι
  trm_jOf : ∀ A, Fam.trm i₀ A = some (jOf A)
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
        Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K),
      (∀ ℓ ∈ ℓ₂, ℓ.length = [b].length) ∧
      IsCornerFamily laws ((V.memberOf Fam j).stateMat [b] D₂) ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) ∧
      (rval j b c).1 = (semTab R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂)
          (CombExt.letterOps (fun s s' => R.lineInsert (lineUnit R s s')) (rops j b c) (Λ.Xs b) (Λ.Pi [b]) Dr₂),
        vTab R ((V.memberOf Fam j).labelFamily [b] D₂ ℓ₂) (rvops j b c), ℓ₂) ∧
      (rval j b c).2.1.1 = (rops j b c).length ∧ (rval j b c).2.1.2.1 = d ∧ (rval j b c).2.2.1.length = n₂ ∧
      (rval j b c).2.1.2.2 = b.val
  fval : Fin V.pieces → C → NodeVal L.K × CombExt.CombE L.K
  fval_spec : ∀ a c, CombInv Λ ops vops [a] (fun _ => c) (fval a c)
  sch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List (List Term)
  vsch : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List (List (VTerm L.K))
  tests : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → List ℕ
  gram : (A : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A ++ [b]).length → C) → ℕ
  sch_spec : ∀ A b cls, (V.memberOf Fam i₀).SchemeSplits A [b] (ops (A ++ [b]) cls) (ops A (clsL A [b] cls))
      (rops (jOf A) b (letterCls (clsR A [b] cls))) (sch A b cls) ∧
    ∀ s ∈ sch A b cls, ∀ e ∈ s, e.1 < (ops A (clsL A [b] cls)).length ∧
      e.2.2.2 < (rops (jOf A) b (letterCls (clsR A [b] cls))).length
  vsch_spec : ∀ A b cls, (V.memberOf Fam i₀).VSchemeSplits A [b] (vops (A ++ [b]) cls) (vops A (clsL A [b] cls))
    (rvops (jOf A) b (letterCls (clsR A [b] cls))) (vsch A b cls)
  tests_spec : ∀ A b cls, ∃ (ts : List (Fin (ops (A ++ [b]) cls).length)) (gm : Fin (ops (A ++ [b]) cls).length),
    ts.map Fin.val = tests A b cls ∧ gm.val = gram A b cls ∧ (ops (A ++ [b]) cls).get gm = 1 ∧
    (∀ g ∈ classThreeCycles cls, ∀ S : (V.memberOf Fam i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (A ++ [b]) ((V.memberOf Fam i₀).permOp (A ++ [b]) g) →
        ∃ q, (V.memberOf Fam i₀).stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q)) ∧
    (∀ q, ∃ g ∈ classThreeCycles cls, ∃ S : (V.memberOf Fam i₀).NMor [] (A ++ [b]),
      S.ω = opCoords (V := (V.memberOf Fam i₀).toShared) (A ++ [b]) ((V.memberOf Fam i₀).permOp (A ++ [b]) g) ∧
        (V.memberOf Fam i₀).stateMat (A ++ [b]) S = (ops (A ++ [b]) cls).get (ts.get q))

local notation "c₀" => Fintype.card R.Reg

variable (V) in
/-- **A comb of the fold** over a word with a class map: a first letter (its value `fval`), and the joins of a comb
with a letter at the member reached at its right end (its value `rval`), with the static data of `CombStatic`. -/
inductive IsCombTree (Λ : V.CombLaws Fam i₀ C d) (St : V.CombStatic Λ) :
    JVTreeX (recPres L).K (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E →
      (A : List (Fin V.pieces)) → (Fin A.length → C) → Prop
  | leaf (a : Fin V.pieces) (cls : Fin [a].length → C) :
      IsCombTree Λ St (.leaf (St.fval a (letterCls cls)).1 (St.fval a (letterCls cls)).2) [a] cls
  | node (A : List (Fin V.pieces)) (b : Fin V.pieces) (cls : Fin (A ++ [b]).length → C)
      (t : JVTreeX (recPres L).K (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E)
      (ht : IsCombTree Λ St t A (clsL A [b] cls)) :
      IsCombTree Λ St (.node (St.sch A b cls) (St.vsch A b cls) (St.tests A b cls) (St.gram A b cls) t
        (.leaf (St.rval (St.jOf A) b (letterCls (clsR A [b] cls))).1
          (St.rval (St.jOf A) b (letterCls (clsR A [b] cls))).2)) (A ++ [b]) cls

end VerificationData

end SymPlGH.Evaluation.Odd.Record
