module

public import SymPlGH.Evaluation.Odd.Record.ElemComb
public import SymPlGH.Evaluation.Odd.Record.ElemHistAt

/-!
# The fold along a comb as a chain of open-end elements, at a family of members

Lemma 15.24 (the passage coefficients and the return to columns), Lemma 15.17.

At a family of members of the phase calculation over an abstract action, with the action of the elements through an
opened action `Wa`, the comb over the prefixes of a letter function read at the member `i₀`:

* `PhaseWire.colCut z`: the cut of the columns of a word by a central element.
* `PhaseWire.ElemLaws`: **the element laws along the comb**: the laws of the action, the members and transports; the
  prefixes reached from `i₀` reach the member `St.jOf` of the prefix, at which the next letter is read; the schemes,
  vector schemes, test codes and Gram code of every join are in the shape of the static keys and vectors of its node;
  at a reached prefix, the split of the action of a tensor of an open-end element with a letter element over chain
  composites (the first factor after the hatted passage coefficient, Lemma 15.24); the receiver split of the
  passage coefficients (Lemma 15.24: the cabling); the right-linearity of the action of
  a tensor; the corner rule for the passage; the action of a projected tensor and of the first letter; and, on a prefix
  whose readers the member keeps, the corner elements and the faithfulness of the action on them (Lemma 15.24).
* `PhaseWire.ElemInv`: **the invariant of a node of the comb**: the record of the chain of the prefixes, its
  relations at every level whose prefix keeps its readers at `i₀`, its flag bounds, and the tables of a corner family
  of the corner projection of the prefix at the static keys, the candidate keys, the hatted passage keys and the
  derived keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

namespace PhaseWire

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

open VerShared (opCoords classAverageOp chainOn)

variable (R) in
/-- **The cut of the columns of a word by a central element** `z`: the left multiplication by `z` on the regular
factor. -/
abbrev colCut (z : R.Reg → L.K) (w : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K :=
  R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim w) (WordIdx R.letterDim w) L.K)

variable (Wa : PhaseWire A) {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The element laws along a comb** (Lemma 15.24: the passage coefficients and the return to columns;
Lemma 15.17) for the letter function `a`, the class function `cl` (refining the letters), the corner
projections `Dn` of the prefixes at the member `i₀` (the class averages of `cl`) and the letter elements `xs`: the laws
of the action, of the opened action and of the family; every prefix along which `i₀` reaches a member reaches the
member `St.jOf` of the prefix (Lemma 15.17), at which the next letter is read; every join has one scheme per
static key and one vector scheme per vector of its node, and its test codes and Gram code index static keys; at a
reached prefix, the action of a tensor of an open-end element cut by `i₀` with a letter element splits over chain
composites into the action of the element after the hatted passage coefficients `N_A(Π X₁)` and the actions of the
letter family; the hatted passage coefficients split by the receiver split over chain composites (the cabling); the
action of a tensor keeps right-linear vectors right-linear; the outputs of the passage
coefficients on the right-linear vectors of a corner stay in the corner; the action of the projected tensor is the
projected action; the first letter acts as its letter family; and on a prefix whose readers the member keeps, the
corner identities and projected tensors are corner elements and the action is faithful on corner elements. -/
structure ElemLaws (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]) : Prop where
  hcl : ∀ i j, cl i = cl j → a i = a j
  hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))
  hA : A.Laws
  hF : F.Laws
  hAL : ∀ i, (F.F i).ActionLaws
  hW : Wa.Laws
  liveP : ∀ k, (F.F i₀).LiveWord (pfx a k)
  trm : ∀ k, (F.trm i₀ (pfx a (k + 1))).isSome → F.trm i₀ (pfx a (k + 1)) = some (St.jOf (pfx a (k + 1)))
  live : ∀ k, (F.F (St.jOf (pfx a (k + 1)))).LiveWord [a (k + 1)]
  shape : ∀ k, (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))).length =
      (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ∧
    (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))).length =
      (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length ∧
    (∀ q ∈ St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)),
      q < (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length) ∧
    St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) < (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).length
  split : ∀ k (y : A.St (pfx a (k + 1))) (g : Fin d), A.IsOE (pfx a (k + 1)) y →
    ocut R (F.F i₀).comp y = y → ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      (F.trm i₀ (pfx a (k + 1))).isSome →
      Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)) *
          chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂ =
        ∑ k', chainOn (pfx a (k + 1)) [a (k + 1)]
          (Wa.sAct (pfx a (k + 1)) y *
            renew laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) (a (k + 1)) k' g * X₁))
          (St.Xs (a (k + 1)) k' * X₂)
  rightLin : ∀ k (y : A.St (pfx a (k + 1))) (g : Fin d), A.IsOE (pfx a (k + 1)) y →
    ∀ v : Matrix (R.Reg × WordIdx R.letterDim ((pfx a (k + 1) ++ [a (k + 1)]).map V.base)) (R.Reg × Unit) L.K,
      R.RightLinVec laws v →
        R.RightLinVec laws (Wa.sAct (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)) * v)
  receiver : ∀ k (a' : Fin V.pieces) (k'' k₀ : Fin d) X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    renew laws ((pfx a (k + 1) ++ [a (k + 1)]).map V.base)
        (St.Pi (pfx a (k + 1) ++ [a (k + 1)]) a' k'' k₀ * chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂) =
      ∑ k', chainOn (pfx a (k + 1)) [a (k + 1)]
        (renew laws ((pfx a (k + 1)).map V.base) (St.Pi (pfx a (k + 1)) a' k' k₀ * X₁))
        (renew laws ([a (k + 1)].map V.base) (St.Pi [a (k + 1)] a' k'' k' * X₂))
  corner : ∀ k (a' : Fin V.pieces) (k' k'' : Fin d)
    (v : Matrix (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) (R.Reg × Unit) L.K),
    R.RightLinVec laws v → PhaseComp.stateMat (pfx a k) (Dn k) * v = v →
      PhaseComp.stateMat (pfx a k) (Dn k) * renew laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' k'' * v) =
        renew laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' k'' * v)
  proj : ∀ k g (y : A.St (pfx a k)), A.IsOE (pfx a k) y →
    Wa.sAct (pfx a (k + 1)) ((F.F i₀).elemT a (fun j => (Dn j).1) xs k g y) =
      PhaseComp.stateMat (pfx a (k + 1)) (Dn (k + 1)) * Wa.sAct (pfx a (k + 1)) (A.sTen y (xs (a k) g)) *
        PhaseComp.stateMat (pfx a (k + 1)) (Dn (k + 1))
  leaf : ∀ g : Fin d, PhaseComp.stateMat [a 0] (Dn 1) * Wa.sAct [a 0] (A.sTen (Dn 0).1 (xs (a 0) g)) *
      PhaseComp.stateMat [a 0] (Dn 1) =
        PhaseComp.stateMat [a 0] (Dn 1) * St.Xs (a 0) g * PhaseComp.stateMat [a 0] (Dn 1)
  isOE_xs : ∀ b g, A.IsOE [b] (xs b g)
  corner_one : ∀ k, ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a k)) ≠ 0 →
    (F.F i₀).CornerEl (pfx a k) (Dn k).1 (Dn k).1
  cornerT : ∀ k g (y : A.St (pfx a k)), A.IsOE (pfx a k) y →
    ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a (k + 1))) ≠ 0 →
    (F.F i₀).CornerEl (pfx a (k + 1)) (Dn (k + 1)).1 ((F.F i₀).elemT a (fun j => (Dn j).1) xs k g y)
  faith : ∀ k (y : A.St (pfx a k)), ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a k)) ≠ 0 →
    (F.F i₀).CornerEl (pfx a k) (Dn k).1 y →
    (∀ X, R.RightLinVec laws X → PhaseComp.stateMat (pfx a k) (Dn k) * X = X → Wa.sAct (pfx a k) y * X = 0) →
      y = 0

/-- **The invariant of the node over the prefix of length `k`** (Section 15): its record has `k`
entries satisfying the relations of the chain of the prefixes at every level below `k` whose next prefix keeps its
readers at the member, and the flag bounds at every level below `k`; its tables are those of a corner family of the
corner projection of the prefix at the static keys, the candidate keys `Cs`, the hatted passage keys and the derived
keys `zN · N(Π ·)` (the actions of the flagged members of the chain after the hatted passage coefficients), and its
record counts these keys; the table at the key after the static keys given by the flag of a flagged member is the
table of the action of that member. -/
def ElemInv (St : F.ElemStatic i₀ Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, (F.F i₀).NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (k : ℕ) (v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  v.2.2.2.length = k ∧
    (∀ j < k, ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a (j + 1))) ≠ 0 →
      CChain.LevelOK d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
        v.2.2.2 j) ∧
    (∀ j < k, CChain.FlagsOK d v.2.2.2 j) ∧
    ∃ (labs : List (List (ℕ × ℕ)))
      (Cs : List (Matrix (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base))
        (R.Reg × WordIdx R.letterDim ((pfx a k).map V.base)) L.K)) (n : ℕ),
      n = CChain.nAt v.2.2.2 k ∧ (∀ ℓ ∈ labs, ℓ.length = (pfx a k).length) ∧
      IsCornerFamily laws (PhaseComp.stateMat (pfx a k) (Dn k)) (PhaseComp.labelFamily (pfx a k) (Dn k) labs) ∧
      v.1 = (semTabC R (PhaseComp.labelFamily (pfx a k) (Dn k) labs)
          (CombExt.nodeList ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)) (Cs.map (mkey R))
            (fun a' k' g => hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R (Wa.sAct (pfx a k) (CChain.zN d
              ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)) *
                hatKey R laws ((pfx a k).map V.base) (St.Pi (pfx a k) a' k' g)) []),
        vTab R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (St.vops (pfx a k) (clsPfx cl a k)), labs) ∧
      v.2.1.1 = (St.ops (pfx a k) (clsPfx cl a k)).length ∧ v.2.1.2.1 = Cs.length ∧ v.2.2.1.length = n ∧
      ∀ c < n, v.1.1.getD (v.2.1.1 + v.2.2.1.getD c 0) [] =
        encBlk (blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (Wa.sAct (pfx a k)
          (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
            v.2.2.2 k c)))

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
