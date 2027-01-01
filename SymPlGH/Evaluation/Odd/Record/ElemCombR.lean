module

public import SymPlGH.Evaluation.Odd.Record.CombNodeR

@[expose] public section

attribute [local simp] Function.swap

/-!
# The fold along a comb over a representation computes the chain of open-end elements

See Section 15.

Over a representation `ρ` of the elements at a member `C` (the left multiplications on the neutral
words: Lemma 15.24: the compressed neutral objects `C_I`, which make sense for a reordered neutral list without
forming a reordered physical word), the comb over the prefixes of a letter function, read at `C`:

* `PhaseComp.ElemStaticR`, `PhaseComp.ElemLawsR`, `PhaseComp.ElemInvR`, `PhaseComp.combTreeKR`: the static data of the
  combs on the columns of the word map of `ρ`, the element laws along the comb, the invariant of a node, and the comb.
* `PhaseComp.ElemRep.blocksOf_derived`, `PhaseComp.ElemRep.blocksOf_derivedC`, `PhaseComp.ElemRep.flagTab_eqC`,
  `PhaseComp.ElemRep.getD_candIdx_of_hops`: the derived keys of a join and the tables of its flagged members.
* `PhaseComp.ElemRep.levelOK_new`: the relations of a new level of the record, from faithfulness on corner elements.
* `PhaseComp.isOE_zN_nmor`: the flagged members of the chain are open-end elements cut by the member.
* `PhaseComp.elemInvR_step`, `PhaseComp.elemInvR_base`, `PhaseComp.elemInvR_combTreeKR`: **the fold computes the
  invariant at every prefix**: the relations of the chain at every level whose prefix satisfies the guard, the flag
  bounds, and the tables of a corner family of the corner projection on columns.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

/-! ## The comb over a representation -/

section Comb

open VerificationData (classThreeCycles)
open VerShared (letterCls)
open VerShared (opCoords classAverageOp permOp clsR clsL blockAverageOp)

variable (C : PhaseComp A) (ρ : ElemRep A) (Rch : List (Fin V.pieces) → Prop)

/-- **The static data of the combs over a representation** (the fields of `PhaseFamily.ElemStatic`, on the columns of
the word map of `ρ`, read at the member `C`): the right letter after a prefix `A'` carries the corner element
`letCor A' b`, and the schemes and tests are given at the joins whose words satisfy `Rch`. -/
structure ElemStaticR (Cl : Type) [Fintype Cl] [DecidableEq Cl] (d : ℕ) where
  Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) L.K
  Pi : (A' : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A')) (R.Reg × WordIdx R.letterDim (ρ.wm.w A')) L.K
  letCor : List (Fin V.pieces) → (b : Fin V.pieces) → A.St [b]
  ops : (A' : List (Fin V.pieces)) → (Fin A'.length → Cl) →
    List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A')) (R.Reg × WordIdx R.letterDim (ρ.wm.w A')) L.K)
  vops : (A' : List (Fin V.pieces)) → (Fin A'.length → Cl) →
    List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w A')) (R.Reg × Unit) L.K)
  rops : List (Fin V.pieces) → (b : Fin V.pieces) → Cl →
    List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) L.K)
  rvops : List (Fin V.pieces) → (b : Fin V.pieces) → Cl →
    List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w [b])) (R.Reg × Unit) L.K)
  rval : List (Fin V.pieces) → Fin V.pieces → Cl → NodeVal L.K × CombExt.CombE L.K
  rval_spec : ∀ A' b c, ∃ (ℓ₂ : List (List (ℕ × ℕ))) (n₂ : ℕ) (Dr₂ : Fin n₂ → Fin V.pieces → Fin d → Fin d →
      ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w [b]))),
    (∀ ℓ ∈ ℓ₂, ℓ.length = (ρ.wm.w [b]).length) ∧
    IsCornerFamily laws (ρ.cor [b] (letCor A' b)) (ρ.labelFamily [b] (letCor A' b) ℓ₂) ∧
    (rval A' b c).1 = (semTabC R (ρ.labelFamily [b] (letCor A' b) ℓ₂)
        (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s'))) ((rops A' b c).map (mkey R))
          (fun g => mkey R (Xs b g)) (fun a' k'' k' => hatKey R laws (ρ.wm.w [b]) (Pi [b] a' k'' k')) Dr₂),
      vTab R (ρ.labelFamily [b] (letCor A' b) ℓ₂) (rvops A' b c), ℓ₂) ∧
    (rval A' b c).2.1.1 = (rops A' b c).length ∧ (rval A' b c).2.1.2.1 = d ∧ (rval A' b c).2.2.1.length = n₂ ∧
    (rval A' b c).2.1.2.2 = b.val
  fval : Fin V.pieces → Cl → NodeVal L.K × CombExt.CombE L.K
  fval_spec : ∀ a c (D : C.NMor [] [a]), D.ω = opCoords (V := V) [a] (V.classAverageOp [a] fun _ => c) →
    ∃ labs : List (List (ℕ × ℕ)), (∀ ℓ ∈ labs, ℓ.length = (ρ.wm.w [a]).length) ∧
      IsCornerFamily laws (ρ.cor [a] D.1) (ρ.labelFamily [a] D.1 labs) ∧
      (fval a c).1 = (semTabC R (ρ.labelFamily [a] D.1 labs)
          (CombExt.nodeList ((ops [a] fun _ => c).map (mkey R)) ((List.ofFn (Xs a)).map (mkey R))
            (fun a' k' g => hatKey R laws (ρ.wm.w [a]) (Pi [a] a' k' g)) (fun c' a' k' g =>
            mkey R ((1 :: List.ofFn fun g => ρ.rep [a] D.1 * Xs a g * ρ.rep [a] D.1).get
              ((CombExt.opSel (ρ.labelFamily [a] D.1 labs) (1 :: List.ofFn fun g =>
                ρ.rep [a] D.1 * Xs a g * ρ.rep [a] D.1)).get c')) *
              hatKey R laws (ρ.wm.w [a]) (Pi [a] a' k' g)) []),
        vTab R (ρ.labelFamily [a] D.1 labs) (vops [a] fun _ => c), labs) ∧
      (fval a c).2 = CombExt.letterRec (ρ.labelFamily [a] D.1 labs) (ops [a] fun _ => c).length a.val
        (fun g => ρ.rep [a] D.1 * Xs a g * ρ.rep [a] D.1)
  sch : (A' : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A' ++ [b]).length → Cl) → List (List Term)
  vsch : (A' : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A' ++ [b]).length → Cl) → List (List (VTerm L.K))
  tests : (A' : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A' ++ [b]).length → Cl) → List ℕ
  gram : (A' : List (Fin V.pieces)) → (b : Fin V.pieces) → (Fin (A' ++ [b]).length → Cl) → ℕ
  sch_spec : ∀ A' b cls c, Rch A' → letterCls (clsR A' [b] cls) = c →
    ρ.wm.SchemeSplitsC A' [b] ((ops (A' ++ [b]) cls).map (mkey R)) ((ops A' (clsL A' [b] cls)).map (mkey R))
      ((rops A' b c).map (mkey R)) (sch A' b cls) ∧
    ∀ s ∈ sch A' b cls, ∀ e ∈ s, e.1 < (ops A' (clsL A' [b] cls)).length ∧ e.2.2.2 < (rops A' b c).length
  vsch_spec : ∀ A' b cls c, Rch A' → letterCls (clsR A' [b] cls) = c →
    ρ.wm.VSchemeSplits A' [b] (vops (A' ++ [b]) cls) (vops A' (clsL A' [b] cls)) (rvops A' b c) (vsch A' b cls)
  tests_spec : ∀ A' b cls, Rch (A' ++ [b]) → (∀ x y, cls x = cls y → (A' ++ [b]).get x = (A' ++ [b]).get y) →
    C.LiveWord (A' ++ [b]) →
    ∃ (ts : List (Fin (ops (A' ++ [b]) cls).length)) (gm : Fin (ops (A' ++ [b]) cls).length),
    ts.map Fin.val = tests A' b cls ∧ gm.val = gram A' b cls ∧ (ops (A' ++ [b]) cls).get gm = 1 ∧
    (∀ g ∈ classThreeCycles cls, ∀ S : C.NMor [] (A' ++ [b]),
      S.ω = opCoords (V := V) (A' ++ [b]) (V.permOp (A' ++ [b]) g) →
        (∃ q, ρ.rep (A' ++ [b]) S.1 = (ops (A' ++ [b]) cls).get (ts.get q)) ∧
        (∃ q, ρ.repR (A' ++ [b]) S.1 = (ops (A' ++ [b]) cls).get (ts.get q))) ∧
    (∀ q, (ops (A' ++ [b]) cls).get (ts.get q) = 1 ∨ ∃ g ∈ classThreeCycles cls, ∃ S : C.NMor [] (A' ++ [b]),
      S.ω = opCoords (V := V) (A' ++ [b]) (V.permOp (A' ++ [b]) g) ∧
        (ρ.rep (A' ++ [b]) S.1 = (ops (A' ++ [b]) cls).get (ts.get q) ∨
          ρ.repR (A' ++ [b]) S.1 = (ops (A' ++ [b]) cls).get (ts.get q)))

variable {ρ C Rch} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

/-- **The element laws along a comb over a representation** (the fields of `PhaseWire.ElemLaws` with the matrices of
`ρ`, the chain composites of its word map and the guard `G` of faithfulness): the laws of `ρ` at `C`; the words of
the prefixes satisfy `Rch`; the split of the representation of `y ⊗ x_g` over chain composites through `Pi` and `Xs`;
the receiver split of the hatted passage keys on the columns cut by `C` and by the cut `letCut A'` of the letter; the
corner projection of the corner element of the letter is cut by `letCut`; the corner rule for the corner projections;
the corner projection of the node absorbing those of the halves (`juxt`, with the block average of Lemma 15.24); the
projected tensors; the first letter; and, on the prefixes satisfying `G`, the corner elements. -/
structure ElemLawsR (G : List (Fin V.pieces) → Prop) (letCut : List (Fin V.pieces) → R.Reg → L.K)
    (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) (Dn : ∀ k, C.NMor [] (pfx a k))
    (xs : (b : Fin V.pieces) → ℕ → A.St [b]) : Prop where
  hcl : ∀ i j, cl i = cl j → a i = a j
  hD : ∀ k, (Dn k).ω = opCoords (pfx a k) (V.classAverageOp (pfx a k) (clsPfx cl a k))
  hA : A.Laws
  hρ : ρ.Laws C G
  liveP : ∀ k, C.LiveWord (pfx a k)
  rch : ∀ k, Rch (pfx a (k + 1))
  split : ∀ k (y : A.St (pfx a (k + 1))) (g : Fin d), A.IsOE (pfx a (k + 1)) y →
    ocut R C.comp y = y → ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen y (xs (a (k + 1)) g)) *
          ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂ =
        ∑ k', ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)]
          (ρ.rep (pfx a (k + 1)) y *
            renew laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) (a (k + 1)) k' g * X₁))
          (St.Xs (a (k + 1)) k' * X₂)
  receiver : ∀ k (a' : Fin V.pieces) (k'' k₀ : Fin d) X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
    renew laws (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))
        (St.Pi (pfx a (k + 1) ++ [a (k + 1)]) a' k'' k₀ *
          (PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) *
            ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂)) =
      ∑ k', ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)]
        (renew laws (ρ.wm.w (pfx a (k + 1)))
          (St.Pi (pfx a (k + 1)) a' k' k₀ * (PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1))) * X₁)))
        (renew laws (ρ.wm.w [a (k + 1)])
          (St.Pi [a (k + 1)] a' k'' k' * (PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)]) * X₂)))
  letCorCut : ∀ k, PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)]) *
      ρ.cor [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) =
    ρ.cor [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1)))
  corner : ∀ k (a' : Fin V.pieces) (k' k'' : Fin d)
    (v : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a k))) (R.Reg × Unit) L.K),
    R.RightLinVec laws v → ρ.cor (pfx a k) (Dn k).1 * v = v →
      ρ.cor (pfx a k) (Dn k).1 * renew laws (ρ.wm.w (pfx a k)) (St.Pi (pfx a k) a' k' k'' * v) =
        renew laws (ρ.wm.w (pfx a k)) (St.Pi (pfx a k) a' k' k'' * v)
  juxt : ∀ k, ∃ y : C.NMor [] (pfx a (k + 1) ++ [a (k + 1)]),
    y.ω = opCoords (pfx a (k + 1) ++ [a (k + 1)])
      (blockAverageOp (V := V) (pfx a (k + 1)) [a (k + 1)] (clsPfx cl a (k + 2))) ∧
    ∀ X₁ X₂, R.RightLinVec laws X₁ → R.RightLinVec laws X₂ →
      ρ.cor (pfx a (k + 1) ++ [a (k + 1)]) y.1 * ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)] X₁ X₂ =
        ρ.wm.chainOn (pfx a (k + 1)) [a (k + 1)] (ρ.cor (pfx a (k + 1)) (Dn (k + 1)).1 * X₁)
          (ρ.cor [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) * X₂)
  proj : ∀ k g (y : A.St (pfx a k)), A.IsOE (pfx a k) y →
    ρ.rep (pfx a (k + 1)) (C.elemT a (fun j => (Dn j).1) xs k g y) =
      ρ.rep (pfx a (k + 1)) (Dn (k + 1)).1 * ρ.rep (pfx a (k + 1)) (A.sTen y (xs (a k) g)) *
        ρ.rep (pfx a (k + 1)) (Dn (k + 1)).1
  leaf : ∀ g : Fin d, ρ.rep [a 0] (Dn 1).1 * ρ.rep [a 0] (A.sTen (Dn 0).1 (xs (a 0) g)) * ρ.rep [a 0] (Dn 1).1 =
    ρ.rep [a 0] (Dn 1).1 * St.Xs (a 0) g * ρ.rep [a 0] (Dn 1).1
  isOE_xs : ∀ b g, A.IsOE [b] (xs b g)
  corner_one : ∀ k, G (pfx a k) → C.CornerEl (pfx a k) (Dn k).1 (Dn k).1
  cornerT : ∀ k g (y : A.St (pfx a k)), A.IsOE (pfx a k) y → G (pfx a (k + 1)) →
    C.CornerEl (pfx a (k + 1)) (Dn (k + 1)).1 (C.elemT a (fun j => (Dn j).1) xs k g y)

/-- **The invariant of a node of the comb over a representation** (`PhaseWire.ElemInv` with the matrices of `ρ`): the
relations of the chain at every level whose prefix satisfies the guard, the flag bounds at every level, and the
tables of a corner family of the corner projection on columns. -/
def ElemInvR (G : List (Fin V.pieces) → Prop) (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl)
    (Dn : ∀ k, C.NMor [] (pfx a k)) (xs : (b : Fin V.pieces) → ℕ → A.St [b]) (k : ℕ)
    (v : NodeVal L.K × CombExt.CombE L.K) : Prop :=
  v.2.2.2.length = k ∧
    (∀ j < k, G (pfx a (j + 1)) →
      CChain.LevelOK d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v.2.2.2 j) ∧
    (∀ j < k, CChain.FlagsOK d v.2.2.2 j) ∧
    ∃ (labs : List (List (ℕ × ℕ)))
      (Cs : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a k)))
        (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a k))) L.K)) (n : ℕ),
      n = CChain.nAt v.2.2.2 k ∧ (∀ ℓ ∈ labs, ℓ.length = (ρ.wm.w (pfx a k)).length) ∧
      IsCornerFamily laws (ρ.cor (pfx a k) (Dn k).1) (ρ.labelFamily (pfx a k) (Dn k).1 labs) ∧
      v.1 = (semTabC R (ρ.labelFamily (pfx a k) (Dn k).1 labs)
          (CombExt.nodeList ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)) (Cs.map (mkey R))
            (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a k)) (St.Pi (pfx a k) a' k' g))
            (fun (c : Fin n) a' k' g => mkey R (ρ.rep (pfx a k) (CChain.zN d
              (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)) *
                hatKey R laws (ρ.wm.w (pfx a k)) (St.Pi (pfx a k) a' k' g)) []),
        vTab R (ρ.labelFamily (pfx a k) (Dn k).1 labs) (St.vops (pfx a k) (clsPfx cl a k)), labs) ∧
      v.2.1.1 = (St.ops (pfx a k) (clsPfx cl a k)).length ∧ v.2.1.2.1 = Cs.length ∧ v.2.2.1.length = n ∧
      ∀ c < n, v.1.1.getD (v.2.1.1 + v.2.2.1.getD c 0) [] =
        encBlk (blocksOf R (ρ.labelFamily (pfx a k) (Dn k).1 labs) (ρ.rep (pfx a k)
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)))

/-- The comb over the prefix of length `k` (as `PhaseFamily.combTreeK`, the right letter after `A'` with the value
`rval A'`). -/
def combTreeKR (St : ElemStaticR C ρ Rch Cl d) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) :
    ℕ → JVTreeX (recPres L).K (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces).E
  | 0 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | 1 => .leaf (St.fval (a 0) (cl 0)).1 (St.fval (a 0) (cl 0)).2
  | k + 2 => .node (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
      (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) (combTreeKR St a cl (k + 1))
      (.leaf (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).1
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2)

end Comb

/-! ## The keys of a join over the chain of the prefixes -/

namespace ElemRep

variable {C : PhaseComp A} {G : List (Fin V.pieces) → Prop}

/-- **An actual state is represented by a matrix cut by its member.** -/
theorem colCut_rep_nmor {ρ : ElemRep A} (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (D : C.NMor [] U) :
    PhaseWire.colCut R C.comp (ρ.wm.w U) * ρ.rep U D.1 = ρ.rep U D.1 := by
  rw [← hρ.cut, C.actual_cut _ _ _ D.2]

/-- A matrix fixed by the corner projection of an actual state is cut by its member. -/
theorem colCut_mul_of_fixed_cor {ρ : ElemRep A} (hρ : ρ.Laws C G) {U : List (Fin V.pieces)} (D : C.NMor [] U)
    {κ : Type} {X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w U)) κ L.K} (hX : ρ.cor U D.1 * X = X) :
    PhaseWire.colCut R C.comp (ρ.wm.w U) * X = X := by
  rw [← hX, cor, ← Matrix.mul_assoc, ← Matrix.mul_assoc, colCut_rep_nmor hρ D]

section Derived

variable (ρ : ElemRep A) (C : PhaseComp A) (a : ℕ → Fin V.pieces) (Dc : ∀ k, A.St (pfx a k))
  (xs : (b : Fin V.pieces) → ℕ → A.St [b])

/-- **The derived key of a flagged operator** in the representation (Lemma 15.24): when the
operators `ops` of a join are
the identity and, at every later index `o`, the representation of the projected tensor of the flagged member
`(o - 1) / d` of the previous level with the letter member `(o - 1) % d`, the product of the flagged operator `c` with
any matrix has, on a family fixed by the self-adjoint corner, the tables of the product of the representation of the
flagged member `c` of the chain. -/
theorem blocksOf_derived (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (ρ.rep (pfx a (k + 1)) (Dc (k + 1))) = ρ.rep (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, ρ.rep (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = ρ.rep (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (M : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K) :
    blocksOf R f (ops.get ((CombExt.opSel f ops).get c) * M) =
      blocksOf R f (ρ.rep (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c) * M) := by
  have hget : (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]).getD k ([], []) =
      ((CombExt.opSel f ops).map Fin.val, Γ) := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hc : (c : ℕ) < CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) := by
    rw [CChain.nAt, hget, List.length_map]
    exact c.isLt
  have hsig : (CChain.sigAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) k).getD c 0 =
      ((CombExt.opSel f ops).get c).val := by
    rw [CChain.sigAt, hget, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (elemOne a Dc) hist _ k (by omega)
  have hgetops : ops.get ((CombExt.opSel f ops).get c) = ops.getD ((CombExt.opSel f ops).get c).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get c).isLt]
  rw [CChain.zN]
  simp only [hc, ↓reduceIte, hsig, hzk]
  rw [hgetops]
  by_cases hσ : ((CombExt.opSel f ops).get c).val = 0
  · simp only [hσ, ↓reduceIte]
    rw [h0, Matrix.one_mul]
    exact (blocksOf_proj_mul f _ M h𝔇 hf).symm
  · simp only [hσ, ↓reduceIte]
    rw [hops _ (Nat.pos_of_ne_zero hσ) ((CombExt.opSel f ops).get c).isLt]

/-- **The derived key on columns of a flagged operator** in the representation (Lemma 15.24): under the hypotheses of
`blocksOf_derived`, the product of the flagged operator `c` with a key on columns has, on a family fixed by the
self-adjoint corner, the tables of the product of the representation of the flagged member `c` of the chain with the
key. -/
theorem blocksOf_derivedC (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (ρ.rep (pfx a (k + 1)) (Dc (k + 1))) = ρ.rep (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, ρ.rep (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (h0 : ops.getD 0 0 = 1)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = ρ.rep (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k ((o - 1) / d))))
    (Γ : List (List L.K)) (c : Fin (CombExt.opSel f ops).length)
    (K : ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))) :
    blocksOfC R f (mkey R (ops.get ((CombExt.opSel f ops).get c)) * K) =
      blocksOfC R f (mkey R (ρ.rep (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c)) * K) := by
  have hget : (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]).getD k ([], []) =
      ((CombExt.opSel f ops).map Fin.val, Γ) := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hc : (c : ℕ) < CChain.nAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) := by
    rw [CChain.nAt, hget, List.length_map]
    exact c.isLt
  have hsig : (CChain.sigAt (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) k).getD c 0 =
      ((CombExt.opSel f ops).get c).val := by
    rw [CChain.sigAt, hget, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)])
      k e = CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (elemOne a Dc) hist _ k (by omega)
  have hgetops : ops.get ((CombExt.opSel f ops).get c) = ops.getD ((CombExt.opSel f ops).get c).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get c).isLt]
  rw [CChain.zN]
  simp only [hc, ↓reduceIte, hsig, hzk]
  rw [hgetops]
  by_cases hσ : ((CombExt.opSel f ops).get c).val = 0
  · simp only [hσ, ↓reduceIte]
    rw [h0, mkey_one, one_mul]
    exact (blocksOfC_proj_mul f _ K h𝔇 hf).symm
  · simp only [hσ, ↓reduceIte]
    rw [hops _ (Nat.pos_of_ne_zero hσ) ((CombExt.opSel f ops).get c).isLt]

/-- **The candidate keys of a join** in the representation are the representations of the projected tensors of the
flagged members of the previous level with the letter members, read from the operators at every later index. -/
theorem getD_candIdx_of_hops (d k : ℕ) (hd : 0 < d) (hist : List (CChain.Entry L.K))
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (hlen : ops.length = 1 + CChain.nAt hist k * d)
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = ρ.rep (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k ((o - 1) / d)))) :
    ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      ρ.rep (pfx a (k + 1)) (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e)) := by
  intro e he g hg
  have hsub : CChain.candIdx d e g - 1 = g + e * d := by
    unfold CChain.candIdx
    omega
  have h1 : (CChain.candIdx d e g - 1) / d = e := by
    rw [hsub, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hg, Nat.zero_add]
  have h2 : (CChain.candIdx d e g - 1) % d = g := by
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  have hlt : CChain.candIdx d e g < ops.length := by
    rw [hlen]
    unfold CChain.candIdx
    have : e * d + g < CChain.nAt hist k * d := by
      calc e * d + g < e * d + d := by omega
        _ = (e + 1) * d := by ring
        _ ≤ CChain.nAt hist k * d := Nat.mul_le_mul_right _ he
    omega
  rw [hops _ (by unfold CChain.candIdx; omega) hlt, h1, h2]

/-- **The tables of the flagged members of a join, at keys on columns**, in the representation (Lemma 15.24): when the
operators of the join are the identity followed by the projections of the candidate keys `Cs`, and at every later
index the representation of the projected tensor of the chain, the table of the node at the key after the static keys
given by the flag of the member `c` is the table of the representation of the flagged member `c` of the chain. -/
theorem flagTab_eqC (d k : ℕ) (hist : List (CChain.Entry L.K)) (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K)
    (h𝔇 : R.adj (ρ.rep (pfx a (k + 1)) (Dc (k + 1))) = ρ.rep (pfx a (k + 1)) (Dc (k + 1)))
    (hf : ∀ i, ρ.rep (pfx a (k + 1)) (Dc (k + 1)) * f i = f i)
    (ops Cs : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (hCs : ops = 1 :: Cs.map fun X => ρ.rep (pfx a (k + 1)) (Dc (k + 1)) * X * ρ.rep (pfx a (k + 1)) (Dc (k + 1)))
    (hops : ∀ o, 0 < o → o < ops.length → ops.getD o 0 = ρ.rep (pfx a (k + 1))
      (C.elemT a Dc xs k ((o - 1) % d) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k ((o - 1) / d))))
    {p d' n : ℕ} (S : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (C' : List (ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))))) (hC' : C' = Cs.map (mkey R))
    (Pi : Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))))
    (Dr : Fin n → Fin p → Fin d' → Fin d' → ColKey R (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))))
    (Γ : List (List L.K)) (c : ℕ) (hc : c < (CombExt.opSel f ops).length) :
    (semTabC R f (CombExt.nodeList (S.map (mkey R)) C' Pi Dr [])).getD
        (S.length + ((CombExt.opSel f ops).map Fin.val).getD c 0) [] =
      encBlk (blocksOf R f (ρ.rep (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, Γ)]) (k + 1) c))) := by
  subst hC'
  have hσc : ((CombExt.opSel f ops).map Fin.val).getD c 0 = ((CombExt.opSel f ops).get ⟨c, hc⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
    rfl
  have hlen' : ops.length = 1 + Cs.length := by
    rw [hCs, List.length_cons, List.length_map]
    omega
  have hlt : ((CombExt.opSel f ops).get ⟨c, hc⟩).val < 1 + Cs.length := by
    have := ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt
    omega
  have hnl : S.length + ((CombExt.opSel f ops).get ⟨c, hc⟩).val <
      (CombExt.nodeList (S.map (mkey R)) (Cs.map (mkey R)) Pi Dr []).length := by
    simp only [CombExt.nodeList, List.length_append, List.length_cons, List.length_map]
    omega
  have h0 : ops.getD 0 0 = 1 := by rw [hCs]; rfl
  have hder := blocksOf_derived ρ C a Dc xs d k hist hlen f h𝔇 hf ops h0 hops Γ ⟨c, hc⟩ 1
  rw [Matrix.mul_one, Matrix.mul_one] at hder
  have hgetops : ops.get ((CombExt.opSel f ops).get ⟨c, hc⟩) =
      ops.getD ((CombExt.opSel f ops).get ⟨c, hc⟩).val 0 := by
    rw [List.get_eq_getElem, List.getD_eq_getElem _ _ ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt]
  have hhead := getD_nodeList_head (S.map (mkey R)) (Cs.map (mkey R)) Pi Dr []
    (o := ((CombExt.opSel f ops).get ⟨c, hc⟩).val) (by rw [List.length_map]; exact hlt)
  rw [List.length_map] at hhead
  rw [hσc, semTabC_getD f _ hnl, hhead, blocksOfC_getD_cons_map, ← hder, hgetops,
    ← blocksOf_getD_proj f _ h𝔇 hf Cs, ← hCs]

/-- **The relations of a new level of the record** in the representation (Section 15): when the new entry
consists of the flags and coordinates of operators `ops` on a corner family `f` of the representation of the corner
projection of the prefix of length `k + 1` (`opSel`, `opCoordL`), with the identity first and the candidate `(e, g)`
represented as the projected tensor of the flagged member `e` of level `k` with the member `g` of the letter, and the
representation is faithful on corner elements, then the record with the new entry satisfies the relations of level `k`
and its flags index the candidates. -/
theorem levelOK_new (hρ : ρ.Laws C G) (d k : ℕ) (hd : 0 < d) (hist : List (CChain.Entry L.K))
    (hlen : hist.length = k) {m : ℕ}
    (f : Fin m → Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K)
    (hf : IsCornerFamily laws (ρ.cor (pfx a (k + 1)) (Dc (k + 1))) f)
    (hDfix : ∀ X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K,
      ρ.cor (pfx a (k + 1)) (Dc (k + 1)) * X = X → ρ.rep (pfx a (k + 1)) (Dc (k + 1)) * X = X)
    (ops : List (Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1))))
      (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) L.K))
    (hops : ops.length = 1 + CChain.nAt hist k * d) (h0 : ops.getD 0 0 = 1)
    (hcand : ∀ e < CChain.nAt hist k, ∀ g < d, ops.getD (CChain.candIdx d e g) 0 =
      ρ.rep (pfx a (k + 1)) (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e)))
    (hone : C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (Dc (k + 1)))
    (hT : ∀ e < CChain.nAt hist k, ∀ g < d, C.CornerEl (pfx a (k + 1)) (Dc (k + 1))
      (C.elemT a Dc xs k g (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e)))
    (hfaith : ∀ y, C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ X, R.RightLinVec laws X → ρ.cor (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        ρ.rep (pfx a (k + 1)) y * X = 0) → y = 0) :
    CChain.LevelOK d (C.elemT a Dc xs) (elemOne a Dc)
        (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k ∧
      CChain.FlagsOK d (hist ++ [((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops)]) k := by
  classical
  obtain ⟨new, hnew⟩ : ∃ e : CChain.Entry L.K, e = ((CombExt.opSel f ops).map Fin.val, CombExt.opCoordL f ops) :=
    ⟨_, rfl⟩
  rw [← hnew]
  have hget : (hist ++ [new]).getD k ([], []) = new := by
    rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
    rfl
  have hsig : CChain.sigAt (hist ++ [new]) k = (CombExt.opSel f ops).map Fin.val := by
    rw [CChain.sigAt, hget, hnew]
  have hgam : CChain.gamAt (hist ++ [new]) k = CombExt.opCoordL f ops := by
    rw [CChain.gamAt, hget, hnew]
  have hn1 : CChain.nAt (hist ++ [new]) (k + 1) = (CombExt.opSel f ops).length := by
    rw [CChain.nAt, hget, hnew, List.length_map]
  have hn0 : CChain.nAt (hist ++ [new]) k = CChain.nAt hist k := CChain.nAt_append hist [new] k (by omega)
  have hzk : ∀ e, CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) k e =
      CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k e :=
    CChain.zN_append d (C.elemT a Dc xs) (elemOne a Dc) hist [new] k (by omega)
  -- the flags index the identity and the candidates
  have hflag : ∀ c (hc : c < (CombExt.opSel f ops).length), ((CombExt.opSel f ops).get ⟨c, hc⟩).val < ops.length :=
    fun c hc => ((CombExt.opSel f ops).get ⟨c, hc⟩).isLt
  have hsigc : ∀ c (hc : c < (CombExt.opSel f ops).length),
      ((CombExt.opSel f ops).map Fin.val).getD c 0 = ((CombExt.opSel f ops).get ⟨c, hc⟩).val := by
    intro c hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map]
    rfl
  refine ⟨?_, ?_⟩
  swap
  · intro c hc
    rw [hn1] at hc
    rw [hsig, hsigc c hc, hn0]
    have := hflag c hc
    omega
  -- the flagged elements of the new level and their representations on the corner range
  have hz : ∀ c (hc : c < (CombExt.opSel f ops).length),
      C.CornerEl (pfx a (k + 1)) (Dc (k + 1))
        (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) (k + 1) c) ∧
      ∀ (X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K),
        ρ.cor (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        ρ.rep (pfx a (k + 1)) (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) (k + 1) c) *
            X = ops.get ⟨((CombExt.opSel f ops).get ⟨c, hc⟩).val, hflag c hc⟩ * X := by
    intro c hc
    have hc' : c < CChain.nAt (hist ++ [new]) (k + 1) := by rw [hn1]; exact hc
    have hzc : CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) (k + 1) c =
        if ((CombExt.opSel f ops).get ⟨c, hc⟩).val = 0 then Dc (k + 1)
        else C.elemT a Dc xs k ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) % d)
          (CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) hist k
            ((((CombExt.opSel f ops).get ⟨c, hc⟩).val - 1) / d)) := by
      rw [CChain.zN]
      simp only [hc', ↓reduceIte]
      rw [hsig, hsigc c hc, hzk]
      rfl
    have hlt := hflag c hc
    by_cases h0' : ((CombExt.opSel f ops).get ⟨c, hc⟩).val = 0
    · rw [hzc]
      simp only [h0', ↓reduceIte]
      refine ⟨hone, fun X hX => ?_⟩
      have hg0 : ∀ h : 0 < ops.length, ops.get ⟨0, h⟩ = 1 := fun h => by
        rw [← h0, List.get_eq_getElem, List.getD_eq_getElem _ _ h]
      rw [hg0, Matrix.one_mul, hDfix X hX]
    · set o := ((CombExt.opSel f ops).get ⟨c, hc⟩).val with ho
      have he : (o - 1) / d < CChain.nAt hist k := by
        rw [Nat.div_lt_iff_lt_mul hd]
        omega
      have hg : (o - 1) % d < d := Nat.mod_lt _ hd
      have hoc : o = CChain.candIdx d ((o - 1) / d) ((o - 1) % d) := by
        unfold CChain.candIdx
        have := Nat.div_add_mod (o - 1) d
        rw [Nat.mul_comm] at this
        omega
      rw [hzc]
      simp only [h0', ↓reduceIte]
      refine ⟨hT _ he _ hg, fun X _ => ?_⟩
      have hgc : ops.get ⟨o, hlt⟩ = ops.getD (CChain.candIdx d ((o - 1) / d) ((o - 1) % d)) 0 := by
        rw [← hoc, List.get_eq_getElem, List.getD_eq_getElem _ _ hlt]
      rw [hgc, hcand _ he _ hg]
  -- the corner range lies in the span of the flagged members
  have hspan : ∀ X, R.RightLinVec laws X → ρ.cor (pfx a (k + 1)) (Dc (k + 1)) * X = X →
      X ∈ Submodule.span L.K (Set.range (VerificationData.selFam f)) := by
    intro X hX hfix
    rw [VerificationData.span_selFam (laws := laws)]
    have := hf.2 X hX
    exact hfix ▸ this
  -- the coordinates
  have hcoord : ∀ (o : Fin ops.length) (c : ℕ) (hc : c < (CombExt.opSel f ops).length),
      ((CombExt.opCoordL f ops).getD o.val []).getD c 0 =
        ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
          fun k' => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k')
            (opStack R (VerificationData.selFam f) (ops.get o))) ⟨c, hc⟩ := by
    intro o c hc
    have hrow : (CombExt.opCoordL f ops).getD o.val [] = List.ofFn
        ((gramMat R (VerificationData.selFam fun o => opStack R (VerificationData.selFam f) (ops.get o)))⁻¹ *ᵥ
          fun k' => trForm R (VerificationData.selFam (fun o => opStack R (VerificationData.selFam f) (ops.get o)) k')
            (opStack R (VerificationData.selFam f) (ops.get o))) := by
      rw [List.getD_eq_getElem _ _ (by simp [CombExt.opCoordL])]
      simp [CombExt.opCoordL]
    rw [hrow, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn]
  -- one relation of the level from the flagged identity of `mul_eq_sum_flagged`
  have hrel : ∀ (o : Fin ops.length) (y : A.St (pfx a (k + 1))), C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) y →
      (∀ (X : Matrix (R.Reg × WordIdx R.letterDim (ρ.wm.w (pfx a (k + 1)))) (R.Reg × Unit) L.K),
        ρ.cor (pfx a (k + 1)) (Dc (k + 1)) * X = X →
        ρ.rep (pfx a (k + 1)) y * X = ops.get o * X) →
      y = ∑ c ∈ Finset.range (CombExt.opSel f ops).length, ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
        CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) (k + 1) c := by
    intro o y hy hact
    have hsumc : C.CornerEl (pfx a (k + 1)) (Dc (k + 1)) (∑ c ∈ Finset.range (CombExt.opSel f ops).length,
        ((CombExt.opCoordL f ops).getD o.val []).getD c 0 •
          CChain.zN d (C.elemT a Dc xs) (elemOne a Dc) (hist ++ [new]) (k + 1) c) :=
      cornerEl_sum _ _ _ fun c hc => (hz c (Finset.mem_range.mp hc)).1
    refine sub_eq_zero.mp (hfaith _ (cornerEl_sub hy hsumc) fun X hX hfix => ?_)
    have hfl := mul_eq_sum_flagged laws (VerificationData.selFam f) (fun o => ops.get o) o X (hspan X hX hfix)
    rw [← repL_apply hρ, map_sub, map_sum, Matrix.sub_mul, Matrix.sum_mul, repL_apply, hact X hfix, hfl,
      Finset.sum_range, sub_eq_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, repL_apply, Matrix.smul_mul, (hz c c.isLt).2 X hfix, hcoord o c c.isLt]
  constructor
  · rw [hn1, hgam]
    have h0lt : 0 < ops.length := by omega
    have h := hrel ⟨0, h0lt⟩ (Dc (k + 1)) hone fun X hX => by
      have hg0 : ops.get ⟨0, h0lt⟩ = 1 := by
        rw [← h0, List.get_eq_getElem, List.getD_eq_getElem _ _ h0lt]
      rw [hg0, Matrix.one_mul, hDfix X hX]
    exact h
  · intro e he g hg
    rw [hn0] at he
    rw [hn1, hgam, hzk]
    have hlt : CChain.candIdx d e g < ops.length := by
      rw [hops]
      unfold CChain.candIdx
      have : e * d + g < CChain.nAt hist k * d := by
        calc e * d + g < e * d + d := by omega
          _ = (e + 1) * d := by ring
          _ ≤ CChain.nAt hist k * d := Nat.mul_le_mul_right _ he
      omega
    exact hrel ⟨CChain.candIdx d e g, hlt⟩ _ (hT e he g hg) fun X _ => by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ 0 hlt, hcand e he g hg]

end Derived

end ElemRep

/-! ## The fold -/

variable {C : PhaseComp A} {ρ : ElemRep A} {Rch : List (Fin V.pieces) → Prop} {Cl : Type} [Fintype Cl]
  [DecidableEq Cl] {d : ℕ}

open VerShared (letterCls letterCls_clsR_clsPfx)
open VerShared (opCoords classAverageOp clsL clsR)

local notation "c₀" => Fintype.card R.Reg

/-- **The flagged members of the chain of the prefixes are open-end elements cut by the member.** -/
theorem isOE_zN_nmor (hA : A.Laws) {a : ℕ → Fin V.pieces} (Dn : ∀ k, C.NMor [] (pfx a k))
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (hxs : ∀ b g, A.IsOE [b] (xs b g)) (hist : List (CChain.Entry L.K)) :
    ∀ k c, A.IsOE (pfx a k)
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) hist k c) ∧
      ocut R C.comp (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) hist k c) =
        CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) hist k c
  | 0, c => by
    simp only [CChain.zN]
    split_ifs
    · exact ⟨isOE_nmor hA (Dn 0), C.actual_cut _ _ _ (Dn 0).2⟩
    · exact ⟨PhaseAction.isOE_zero _, ocut_zero _⟩
  | k + 1, c => by
    simp only [CChain.zN]
    split_ifs
    · exact ⟨isOE_nmor hA (Dn (k + 1)), C.actual_cut _ _ _ (Dn (k + 1)).2⟩
    · refine ⟨?_, PhaseWire.ocut_sMul _ _ _⟩
      exact isOE_sMul hA _ (isOE_sMul hA _ (isOE_nmor hA (Dn (k + 1)))
        (PhaseAction.isOE_sTen hA (isOE_zN_nmor hA Dn hxs hist k _).1 (hxs _ _))) (isOE_nmor hA (Dn (k + 1)))
    · exact ⟨PhaseAction.isOE_zero _, ocut_zero _⟩

/-- **One join of the comb over a representation** (Section 15): from the invariant of the prefix
of length `k + 1`, the join with the letter `a (k + 1)` gives the invariant of the prefix of length `k + 2`. The
passage keys are cut by the member and by the cut of the letter, where their receiver split holds (Lemma 15.24: the
passage coefficients); on the corner families they have the tables of the passage keys. -/
theorem elemInvR_step {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) (k : ℕ)
    (v₁ : NodeVal L.K × CombExt.CombE L.K) (h₁ : ElemInvR G St a cl Dn xs (k + 1) v₁) :
    ElemInvR G St a cl Dn xs (k + 2)
      (JoinProg.joinValX R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces)
        (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.tests (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)))
        (St.gram (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) v₁
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)))) := by
  classical
  obtain ⟨hlen₁, hlev₁, hfl₁, labs₁, Cs₁, n₁, hn₁, hℓ₁, hf₁, hv₁, he₁a, he₁b, he₁c, -⟩ := h₁
  obtain ⟨ℓ₂, n₂, Dr₂, hlen₂, hf₂, hv₂, he₂a, he₂b, he₂c, he₂d⟩ :=
    St.rval_spec (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))
  obtain ⟨ts, gm, hts, hgm, hgram, hW1, hW2⟩ := St.tests_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))
    (Λ.rch (k + 1)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2))
  have hsch := St.sch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.rch k)
    (letterCls_clsR_clsPfx cl a (k + 1))
  have hvs := St.vsch_spec (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2)) (cl (k + 1)) (Λ.rch k)
    (letterCls_clsR_clsPfx cl a (k + 1))
  obtain ⟨y, hy, hjoin⟩ := Λ.juxt k
  -- the keys of the children, on columns, with the passage keys cut at the two ends of the cut
  have hsS := ρ.wm.schemeSplitsC_layouts (pfx a (k + 1)) [a (k + 1)]
    ((St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))).map (mkey R))
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
      (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
    (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g))
    (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
    ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
      (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
    Dr₂ (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsch.1
    (fun s hs e he => by
      rw [List.length_map, List.length_map]
      exact hsch.2 s hs e he)
  have hcut₁ : ∀ j, PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1))) *
      ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁ j = ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁ j :=
    fun j => ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 1)) (hf₁.1 j).2
  have hcut₂ : ∀ j, PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)]) *
      ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂ j =
        ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂ j := fun j => by
    rw [← (hf₂.1 j).2, ← Matrix.mul_assoc, Λ.letCorCut k]
  have hv₁' : v₁ = ((((semTabC R (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁)
      (CombExt.nodeList ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R))
        (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
          (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
        (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g)) []),
      vTab R (ρ.labelFamily (pfx a (k + 1)) (Dn (k + 1)).1 labs₁) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1))),
      labs₁) : NodeVal (recPres L).K), v₁.2) :
        NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    refine Prod.ext (hv₁.trans ?_) rfl
    rw [PhaseWire.semTabC_nodeList_colCut _ _ hcut₁]
  have hv₂' : St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)) =
      ((((semTabC R (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂)
        (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
          ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
          (fun g => mkey R (St.Xs (a (k + 1)) g))
          (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
            (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
          Dr₂),
        vTab R (ρ.labelFamily [a (k + 1)] (St.letCor (pfx a (k + 1)) (a (k + 1))) ℓ₂)
          (St.rvops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))), ℓ₂) : NodeVal (recPres L).K),
        (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2) :
          NodeVal (recPres L).K × (CombExt.combX (recPres L) R.conj c₀ d V.pieces).E) := by
    refine Prod.ext (hv₂.trans ?_) rfl
    rw [PhaseWire.semTabC_letterOps_colCut _ _ hcut₂]
  have hDD : wordProd (Dn (k + 2)) (Dn (k + 2)) = Dn (k + 2) :=
    wordProd_corner_self (Λ.liveP (k + 2)) (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
      (Λ.hD (k + 2))
  have h𝔇 := ElemRep.rep_corner_adj Λ.hρ (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Dn (k + 2))
    (Λ.hD (k + 2))
  obtain ⟨labs, hlen, hfam, heq, -, -, -⟩ := ElemRep.combNode_evalC Λ.hA Λ.hρ (pfx a (k + 1)) (a (k + 1))
    (clsPfx cl a (k + 2)) (clsPfx_refines cl a Λ.hcl (k + 2)) (Λ.liveP (k + 2)) (Dn (k + 2)) (Λ.hD (k + 2))
    y hy (Dn (k + 1)).1 (St.letCor (pfx a (k + 1)) (a (k + 1))) hjoin labs₁ ℓ₂ hℓ₁ hlen₂ hf₁ hf₂
    ((St.ops (pfx a (k + 1)) (clsPfx cl a (k + 1))).map (mkey R)) (Cs₁.map (mkey R)) []
    (fun a' k' g => hatKey R laws (ρ.wm.w (pfx a (k + 1)))
      (St.Pi (pfx a (k + 1)) a' k' g * PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1)))))
    (fun (c : Fin n₁) a' k' g => mkey R (ρ.rep (pfx a (k + 1))
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) c)) * hatKey R laws (ρ.wm.w (pfx a (k + 1))) (St.Pi (pfx a (k + 1)) a' k' g))
    ((St.rops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).map (mkey R))
    (fun g => mkey R (St.Xs (a (k + 1)) g))
    (fun a' k'' k' => hatKey R laws (ρ.wm.w [a (k + 1)])
      (St.Pi [a (k + 1)] a' k'' k' * PhaseWire.colCut R (letCut (pfx a (k + 1))) (ρ.wm.w [a (k + 1)])))
    Dr₂ v₁.2 (St.rval (pfx a (k + 1)) (a (k + 1)) (cl (k + 1))).2
    ⟨by rw [List.length_map]; exact he₁a, by rw [List.length_map]; exact he₁b, he₁c⟩
    ⟨by rw [List.length_map]; exact he₂a, he₂b, he₂c, he₂d⟩
    (St.ops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.sch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hsS
    (St.vops (pfx a (k + 2)) (clsPfx cl a (k + 2))) (St.vops (pfx a (k + 1)) (clsPfx cl a (k + 1)))
    (St.rvops (pfx a (k + 1)) (a (k + 1)) (cl (k + 1)))
    (St.vsch (pfx a (k + 1)) (a (k + 1)) (clsPfx cl a (k + 2))) hvs ts gm hgram hW1 hW2
    (fun (e : Fin n₁) (g : Fin d) => ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g)))
    (fun a' k'' k₀ => hatKey R laws (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))
      (St.Pi (pfx a (k + 1) ++ [a (k + 1)]) a' k'' k₀ *
        PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)]))))
    (fun e g X₁ X₂ h1 h2 => Λ.split k _ g (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).2 X₁ X₂ h1 h2)
    (fun a' k'' k₀ X₁ X₂ h1 h2 => by
      simp only [hatKey_apply, Matrix.mul_assoc]
      exact Λ.receiver k a' k'' k₀ X₁ X₂ h1 h2)
    (fun e g v hv => Λ.hρ.rightLin _ _ (PhaseAction.isOE_sTen Λ.hA
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 (Λ.isOE_xs _ _)) v hv)
    (ρ.cor (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1) rfl
    (fun a' k' k₀ v hv hfix => by
      have hc : PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) * v = v :=
        ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 2)) hfix
      simp only [hatKey_apply, Matrix.mul_assoc, hc]
      exact ⟨rightLinVec_renew laws _ _, Λ.corner (k + 2) a' k' k₀ v hv hfix⟩)
    (ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1) h𝔇
    (fun v _ hv => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn (k + 2)) hDD v).mp hv).1)
    (fun v hv => ElemRep.rightLinVec_rep_nmor Λ.hA Λ.hρ (Dn (k + 2)) hv)
    (fun e g v _ hfix => ElemRep.cor_rep_mul_fixed Λ.hA Λ.hρ (Dn (k + 2)) hDD (PhaseAction.isOE_sTen Λ.hA
      (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 (Λ.isOE_xs _ _)) hfix)
  have hfW : ∀ i, ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 *
      ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs i =
        ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs i :=
    fun i => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn (k + 2)) hDD _).mp (hfam.1 i).2).1
  have hcutN : ∀ j, PhaseWire.colCut R C.comp (ρ.wm.w (pfx a (k + 1) ++ [a (k + 1)])) *
      ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs j =
        ρ.labelFamily (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 labs j :=
    fun j => ElemRep.colCut_mul_of_fixed_cor Λ.hρ (Dn (k + 2)) (hfam.1 j).2
  have hidem : C.sMul (pfx a (k + 2)) (Dn (k + 2)).1 (Dn (k + 2)).1 = (Dn (k + 2)).1 := congrArg Subtype.val hDD
  -- the operators of the join: the identity, then the projected candidates
  have hopsLen : (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 *
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1).length =
      1 + CChain.nAt v₁.2.2.2 (k + 1) * d := by
    rw [List.length_cons, CombExt.length_candList, hn₁]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1).length →
      (1 :: CombExt.candList fun (e : Fin n₁) (g : Fin d) =>
        ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
          (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
            (k + 1) e) (xs (a (k + 1)) g)) * ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1).getD o 0 =
      ρ.rep (pfx a (k + 1 + 1)) (C.elemT a (fun j => (Dn j).1) xs (k + 1) ((o - 1) % d)
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
          (k + 1) ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, CombExt.length_candList] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    rw [List.getD_cons_succ, Nat.add_sub_cancel]
    have he : o' / d < n₁ := by
      rw [Nat.div_lt_iff_lt_mul hd]
      omega
    have hg : o' % d < d := Nat.mod_lt _ hd
    have ho' : o' = ((⟨o' / d, he⟩ : Fin n₁) : ℕ) * d + ((⟨o' % d, hg⟩ : Fin d) : ℕ) := by
      show o' = o' / d * d + o' % d
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod o' d).symm
    conv_lhs => rw [ho']
    rw [getD_candList]
    exact (Λ.proj (k + 1) (o' % d) _ (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) (o' / d)).1).symm
  have hcm := CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
    ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))) (mkey R)
  have hCs := congrArg (List.cons 1) (CombExt.candList_map (fun (e : Fin n₁) (g : Fin d) =>
      ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs)
        (elemOne a (fun j => (Dn j).1)) v₁.2.2.2 (k + 1) e) (xs (a (k + 1)) g)))
      (fun X => ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1 * X *
        ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (Dn (k + 2)).1)).symm
  rw [hv₁', hv₂', ← hts, ← hgm]
  refine (congrArg (ElemInvR G St a cl Dn xs (k + 2)) heq).mpr ?_
  have hcand := ElemRep.getD_candIdx_of_hops ρ C a (fun j => (Dn j).1) xs d (k + 1) hd v₁.2.2.2 _ hopsLen hops
  refine ⟨?_, fun j hj hg => ?_, fun j hj => ?_, labs, CombExt.candList (fun (e : Fin n₁) (g : Fin d) =>
    ρ.rep (pfx a (k + 1) ++ [a (k + 1)]) (A.sTen
      (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) v₁.2.2.2
        (k + 1) e) (xs (a (k + 1)) g))), _, ?_, hlen, hfam, ?_, rfl, (CombExt.length_candList _).symm,
    List.length_map _, ?_⟩
  · dsimp only
    rw [List.length_append, hlen₁, List.length_singleton]
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.levelOK_append d _ _ v₁.2.2.2 _ (by omega) (hlev₁ j hjk hg)
    · obtain rfl : j = k + 1 := by omega
      exact (ElemRep.levelOK_new ρ C a (fun j => (Dn j).1) xs Λ.hρ d (k + 1) hd v₁.2.2.2 hlen₁ _ hfam
        (fun X hX => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn (k + 2)) hDD X).mp hX).1) _ hopsLen
        List.getD_cons_zero hcand (Λ.corner_one (k + 2) hg)
        (fun e _ g _ => Λ.cornerT (k + 1) g _ (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs v₁.2.2.2 (k + 1) e).1 hg)
        (fun y hy hX => Λ.hρ.faith _ (Dn (k + 2)) y hg hidem hy hX)).1
  · dsimp only
    by_cases hjk : j < k + 1
    · exact CChain.flagsOK_append d v₁.2.2.2 _ (by omega) (hfl₁ j hjk)
    · obtain rfl : j = k + 1 := by omega
      exact PhaseWire.flagsOK_new d (k + 1) v₁.2.2.2 hlen₁ _ _ hopsLen
  · dsimp only
    rw [CChain.nAt, List.getD_append_right _ _ _ _ (by omega), hlen₁, Nat.sub_self]
    simp
  · dsimp only
    refine Prod.ext ?_ rfl
    rw [← hcm]
    refine Eq.trans (PhaseWire.semTabC_nodeList_colCut₂ _ C.comp hcutN _ _ _ _ _) ?_
    exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
      ElemRep.blocksOf_derivedC ρ C a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 hfW _
        List.getD_cons_zero hops _ c _
  · dsimp only
    intro c hc
    exact ElemRep.flagTab_eqC ρ C a (fun j => (Dn j).1) xs d (k + 1) v₁.2.2.2 hlen₁ _ h𝔇 hfW _ _ hCs hops _ _
      hcm.symm _ _ _ c hc

/-- **The first letter of the comb over a representation** (Section 15): the value of the first letter is the
invariant of the prefix of length one. -/
theorem elemInvR_base {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) :
    ElemInvR G St a cl Dn xs 1 (St.fval (a 0) (cl 0)) := by
  classical
  have hcls1 : clsPfx cl a 1 = fun _ => cl 0 := by
    funext i
    have h1 : (pfx a 1).length = 1 := length_pfx a 1
    have hi := i.isLt
    show cl i.val = cl 0
    rw [show i.val = 0 by omega]
  have hD1 : (Dn 1).ω = opCoords (V := V) [a 0] (V.classAverageOp [a 0] fun _ => cl 0) := by
    have h := Λ.hD 1
    rw [hcls1] at h
    exact h
  obtain ⟨labs, hℓ, hf, hv1, hv2⟩ := St.fval_spec (a 0) (cl 0) (Dn 1) hD1
  generalize St.fval (a 0) (cl 0) = v at hv1 hv2 ⊢
  obtain ⟨x, e⟩ := v
  dsimp only at hv1 hv2
  subst hv1 hv2
  have h𝔇 := ElemRep.rep_corner_adj Λ.hρ (clsPfx cl a 1) (clsPfx_refines cl a Λ.hcl 1) (Dn 1) (Λ.hD 1)
  have hDD : wordProd (Dn 1) (Dn 1) = Dn 1 :=
    wordProd_corner_self (Λ.liveP 1) (clsPfx cl a 1) (clsPfx_refines cl a Λ.hcl 1) (Dn 1) (Λ.hD 1)
  have hfW : ∀ i, ρ.rep [a 0] (Dn 1).1 * ρ.labelFamily [a 0] (Dn 1).1 labs i = ρ.labelFamily [a 0] (Dn 1).1 labs i :=
    fun i => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn 1) hDD _).mp (hf.1 i).2).1
  have hidem : C.sMul (pfx a 1) (Dn 1).1 (Dn 1).1 = (Dn 1).1 := congrArg Subtype.val hDD
  have hopsLen : (1 :: List.ofFn fun g => ρ.rep [a 0] (Dn 1).1 * St.Xs (a 0) g * ρ.rep [a 0] (Dn 1).1).length =
      1 + CChain.nAt ([] : List (CChain.Entry L.K)) 0 * d := by
    rw [List.length_cons, List.length_ofFn]
    simp only [CChain.nAt]
    omega
  have hops : ∀ o, 0 < o → o < (1 :: List.ofFn fun g => ρ.rep [a 0] (Dn 1).1 * St.Xs (a 0) g *
      ρ.rep [a 0] (Dn 1).1).length →
      (1 :: List.ofFn fun g => ρ.rep [a 0] (Dn 1).1 * St.Xs (a 0) g * ρ.rep [a 0] (Dn 1).1).getD o 0 =
      ρ.rep (pfx a (0 + 1)) (C.elemT a (fun j => (Dn j).1) xs 0 ((o - 1) % d)
        (CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1)) [] 0
          ((o - 1) / d))) := by
    intro o ho hlt
    rw [List.length_cons, List.length_ofFn] at hlt
    obtain ⟨o', rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    have hg : o' < d := by omega
    rw [List.getD_cons_succ, Nat.add_sub_cancel, Nat.div_eq_of_lt hg, Nat.mod_eq_of_lt hg,
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hg), List.getElem_ofFn]
    have hz : CChain.zN d (C.elemT a (fun j => (Dn j).1) xs) (elemOne a (fun j => (Dn j).1))
        ([] : List (CChain.Entry L.K)) 0 0 = (Dn 0).1 := by
      simp only [CChain.zN, ↓reduceIte]
      rfl
    rw [hz]
    exact ((Λ.proj 0 o' _ (isOE_nmor Λ.hA (Dn 0))).trans (Λ.leaf ⟨o', hg⟩)).symm
  have hcand := ElemRep.getD_candIdx_of_hops ρ C a (fun j => (Dn j).1) xs d 0 hd [] _ hopsLen hops
  have hCs := congrArg (List.cons 1) (List.map_ofFn (f := St.Xs (a 0))
      (g := fun X => ρ.rep [a 0] (Dn 1).1 * X * ρ.rep [a 0] (Dn 1).1)).symm
  refine ⟨?_, fun j hj hg => ?_, fun j hj => ?_, labs, List.ofFn (St.Xs (a 0)), _, ?_, hℓ, hf, ?_, ?_, ?_,
    List.length_map _, ?_⟩
  · rfl
  · obtain rfl : j = 0 := by omega
    have hnew := ElemRep.levelOK_new ρ C a (fun j => (Dn j).1) xs Λ.hρ d 0 hd [] rfl _ hf
      (fun X hX => ((ElemRep.cor_fixed_iff_both Λ.hA Λ.hρ (Dn 1) hDD X).mp hX).1) _ hopsLen
      List.getD_cons_zero hcand (Λ.corner_one 1 hg)
      (fun e _ g _ => Λ.cornerT 0 g _ (isOE_zN_nmor Λ.hA Dn Λ.isOE_xs [] 0 e).1 hg)
      (fun y hy hX => Λ.hρ.faith _ (Dn 1) y hg hidem hy hX)
    rw [List.nil_append] at hnew
    exact hnew.1
  · obtain rfl : j = 0 := by omega
    have hnew := PhaseWire.flagsOK_new d 0 [] rfl (ρ.labelFamily [a 0] (Dn 1).1 labs) _ hopsLen
    rw [List.nil_append] at hnew
    exact hnew
  · dsimp only [CombExt.letterRec]
    simp [CChain.nAt]
  · refine Prod.ext ?_ ?_
    · rw [hcls1]
      exact semTabC_nodeList_congr _ _ _ _ _ _ _ fun c a' k' g =>
        ElemRep.blocksOf_derivedC ρ C a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇 hfW _ List.getD_cons_zero
          hops _ c _
    · rw [hcls1]
      rfl
  · dsimp only [CombExt.letterRec]
    rw [hcls1]
    rfl
  · dsimp only [CombExt.letterRec]
    exact List.length_ofFn.symm
  · dsimp only [CombExt.letterRec]
    intro c hc
    exact ElemRep.flagTab_eqC ρ C a (fun j => (Dn j).1) xs d 0 [] rfl _ h𝔇 hfW _ _ hCs hops _ _ rfl _ _ _ c hc

/-- **The fold along the comb over a representation computes the chain of elements** (Section 15):
at every prefix of the letter function, the value of the comb is the invariant `ElemInvR`. -/
theorem elemInvR_combTreeKR {G : List (Fin V.pieces) → Prop} {letCut : List (Fin V.pieces) → R.Reg → L.K}
    {St : ElemStaticR C ρ Rch Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl} {Dn : ∀ k, C.NMor [] (pfx a k)}
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} (Λ : ElemLawsR G letCut St a cl Dn xs) (hd : 0 < d) :
    ∀ k, ElemInvR G St a cl Dn xs (k + 1)
      ((combTreeKR St a cl (k + 1)).eval R.conj c₀ (CombExt.combX (recPres L) R.conj c₀ d V.pieces))
  | 0 => elemInvR_base Λ hd
  | k + 1 => elemInvR_step Λ hd k _ (elemInvR_combTreeKR Λ hd k)

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
