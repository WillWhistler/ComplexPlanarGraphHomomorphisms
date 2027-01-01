module

public import SymPlGH.Evaluation.Odd.Record.NeutralKeysLRAt
public import SymPlGH.Evaluation.Odd.Record.NeutralLeafAt
public import SymPlGH.Evaluation.Odd.Record.ElemCombR
public import SymPlGH.Evaluation.Odd.Record.NeutralRepAt

/-!
# The static data of the neutral combs at a member

Lemma 15.24 (for each interval of a tree of intervals a basis of `D_I T_I` is kept; the compressed neutral
objects `C_I = D_I H_I D_I`; the keys and the schemes of a join on a neutral list; right multiplication uses the
reversed direction and the other order of multiplication; a left-associated tree adds one letter on the right).

The static data of the combs over the neutral representation at a member `C` (`PhaseComp.combStaticN`, an
`ElemStaticR` at `neutralRep C`), for an opened representation `N` of the left multiplications and an opened
representation `NR` of the right multiplications of the neutral words with their laws, actions `Xs` of the letter
families and passage coefficients `Pi`:

* the keys of the comb of a word are the keys of the two actions of its comb tree on the neutral word
  (`NeutralWire.combKeysLR`), the keys of a letter those of its leaf (`NeutralWire.leafKeysLR`); the schemes of the
  two blocks `schOfLR` split the keys of the comb of a word extended by a letter into those of the comb of the word
  and those of the letter (`NeutralWire.combKeysLR_schemeSplits`), also on the chain composites of the neutral word
  map (`NeutralWire.nschemeSplitsC_mkey`);
* on a word read at the member, for a class map refining the letters, the test codes of the two blocks index the keys
  of the class three-cycle states, which are their neutral left and right multiplications
  (`NeutralWire.combKeysLR_tests`, `NeutralWire.atUnit_nrep`, `NeutralWire.atUnit_nrepR`), and the first key is the
  Gram key `1`;
* the corner of every letter is its unit state, whose corner projection is idempotent
  (`PhaseComp.ElemRep.cor_unitWord_idem`), with the family of all labels of its neutral word
  (`PhaseComp.ElemRep.isCornerFamily_unitWord`); the neutral combs carry no vectors.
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

namespace NeutralWire

open VerificationData (finsOf finsOf_val classCodes classThreeCycles)
open VerShared (testCodesOf)
open VerShared (opCoords permOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **The neutral schemes split on the chain composites of the neutral word map**, for the column keys of the
operators. -/
theorem nschemeSplitsC_mkey (K₁ K₂ : List (Fin V.pieces))
    {ops : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂)))
      (R.Reg × WordIdx R.letterDim (A.nw (K₁ ++ K₂))) L.K)}
    {ops₁ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × WordIdx R.letterDim (A.nw K₁)) L.K)}
    {ops₂ : List (Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × WordIdx R.letterDim (A.nw K₂)) L.K)}
    {sch : List (List Term)} (hs : NSchemeSplits A K₁ K₂ ops ops₁ ops₂ sch) :
    (WordMap.neut A).SchemeSplitsC K₁ K₂ (ops.map (mkey R)) (ops₁.map (mkey R)) (ops₂.map (mkey R)) sch := by
  show sch.length = (ops.map (mkey R)).length ∧
    ∀ (o : ℕ) (X₁ X₁' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₁)) (R.Reg × Unit) L.K)
      (X₂ X₂' : Matrix (R.Reg × WordIdx R.letterDim (A.nw K₂)) (R.Reg × Unit) L.K),
      R.RightLinVec laws X₁ → R.RightLinVec laws X₂ → ∀ t t' : ℕ,
        linePairC R (nchainOn A K₁ K₂ X₁' X₂') ((ops.map (mkey R)).getD o 0) (nchainOn A K₁ K₂ X₁ X₂) t t' =
          ((sch.getD o []).map fun e => linePairC R X₁' ((ops₁.map (mkey R)).getD e.1 0) X₁ e.2.1 e.2.2.1 *
            linePairC R X₂' ((ops₂.map (mkey R)).getD e.2.2.2 0) X₂ t t').sum
  refine ⟨by rw [List.length_map]; exact hs.1, fun o X₁ X₁' X₂ X₂' h1 h2 t t' => ?_⟩
  rw [getD_map_mkey, linePairC_mkey]
  refine (hs.2 o X₁ X₁' X₂ X₂' h1 h2 t t').trans ?_
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [getD_map_mkey, getD_map_mkey, linePairC_mkey, linePairC_mkey]

variable {N : C.NeutralWire}

/-- **The representation of a state through an opened representation of the left multiplications with its laws is
its neutral left multiplication.** -/
theorem atUnit_nrep (hN : N.Laws) (U : List (Fin V.pieces)) (Y : A.St U) :
    atUnit (R.regAlgebra laws) (N.nrep U Y) = C.nAct U Y := by
  rw [nrep_eq hN]
  rfl

/-- **The representation of a state through an opened representation of the right multiplications with its laws is
its neutral right multiplication.** -/
theorem atUnit_nrepR (hN : N.LawsR) (U : List (Fin V.pieces)) (Y : A.St U) :
    atUnit (R.regAlgebra laws) (N.nrep U Y) = C.nActR U Y :=
  (congrArg (atUnit (R.regAlgebra laws)) (nrep_eqR hN U Y)).trans rfl

end NeutralWire

/-! ## The letters at their unit states -/

open VerificationData (classCodes)
open VerShared (testCodesOf)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

namespace ElemRep

variable {ρ : ElemRep A} {G : List (Fin V.pieces) → Prop}

/-- **The corner projection by the unit state of a letter is idempotent.** -/
theorem cor_unitWord_idem (hA : A.Laws) (hρ : ρ.Laws C G) (b : Fin V.pieces) :
    ρ.cor [b] (NMor.unitWord C [b]).1 * ρ.cor [b] (NMor.unitWord C [b]).1 = ρ.cor [b] (NMor.unitWord C [b]).1 :=
  cor_mul_cor hA hρ (wordProd_unitWord_single b) (wordProd_unitWord_single b)

/-- **The unit state of a letter has the family of all labels of its word as a corner family** (Section 15), on a
nonempty word: the corner projection by the unit state keeps right-linear columns right-linear and is idempotent. -/
theorem isCornerFamily_unitWord (hA : A.Laws) (hρ : ρ.Laws C G) (b : Fin V.pieces) (hw : ρ.wm.w [b] ≠ []) :
    IsCornerFamily laws (ρ.cor [b] (NMor.unitWord C [b]).1)
      (ρ.labelFamily [b] (NMor.unitWord C [b]).1 (R.allLabelsW (ρ.wm.w [b]))) :=
  isCornerFamily_allLabelsW hw (ρ.cor [b] (NMor.unitWord C [b]).1)
    (fun _ hX => rightLinVec_cor_nmor hA hρ (NMor.unitWord C [b]) hX) (cor_unitWord_idem hA hρ b)

end ElemRep

/-! ## The values of the letters and the static data -/

variable (N NR : C.NeutralWire) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw [b])) (R.Reg × WordIdx R.letterDim (A.nw [b])) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (A.nw W)) (R.Reg × WordIdx R.letterDim (A.nw W)) L.K)

/-- **The value of a letter as a right child** on its neutral word: the tables of all labels cut by the corner
projection of the unit state at the keys of the two actions of the letter, the actions of the letter families, the
passage coefficients and their line insertions (`letterOps`, no flagged products), no vectors; its record. -/
def combRvalN (b : Fin V.pieces) : NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R ((neutralRep C).labelFamily [b] (NMor.unitWord C [b]).1 (R.allLabelsW (A.nw [b])))
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
        ((NeutralWire.leafKeysLR N NR b).map (mkey R)) (fun g : Fin d => mkey R (Xs b g))
        (fun a' k'' k' => hatKey R laws (A.nw [b]) (Pi [b] a' k'' k'))
        (fun e : Fin 0 => e.elim0)),
    vTab R ((neutralRep C).labelFamily [b] (NMor.unitWord C [b]).1 (R.allLabelsW (A.nw [b]))) [],
    R.allLabelsW (A.nw [b])),
   (((NeutralWire.leafKeysLR N NR b).length, d, b.val), ([], [])))

/-- **The value of the first letter** on its neutral word, at its unit state: the tables of all labels cut by the
corner projection of the unit state at the keys of the two actions of the comb, the actions of the letter families,
the passage coefficients and the products of the flagged projected actions with them (`nodeList`), no vectors; the
record of its flagged projected actions (`letterRec`). -/
def combFvalN (a : Fin V.pieces) : NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R ((neutralRep C).labelFamily [a] (NMor.unitWord C [a]).1 (R.allLabelsW (A.nw [a])))
      (CombExt.nodeList ((NeutralWire.combKeysLR N NR [a]).map (mkey R)) ((List.ofFn (Xs a)).map (mkey R))
        (fun a' (k' g : Fin d) => hatKey R laws (A.nw [a]) (Pi [a] a' k' g))
        (fun c' a' (k' g : Fin d) =>
        mkey R ((1 :: List.ofFn fun g : Fin d =>
            C.nAct [a] (NMor.unitWord C [a]).1 * Xs a g * C.nAct [a] (NMor.unitWord C [a]).1).get
          ((CombExt.opSel ((neutralRep C).labelFamily [a] (NMor.unitWord C [a]).1 (R.allLabelsW (A.nw [a])))
            (1 :: List.ofFn fun g : Fin d =>
              C.nAct [a] (NMor.unitWord C [a]).1 * Xs a g * C.nAct [a] (NMor.unitWord C [a]).1)).get c')) *
          hatKey R laws (A.nw [a]) (Pi [a] a' k' g)) []),
    vTab R ((neutralRep C).labelFamily [a] (NMor.unitWord C [a]).1 (R.allLabelsW (A.nw [a]))) [],
    R.allLabelsW (A.nw [a])),
   CombExt.letterRec ((neutralRep C).labelFamily [a] (NMor.unitWord C [a]).1 (R.allLabelsW (A.nw [a])))
     (NeutralWire.combKeysLR N NR [a]).length a.val
     (fun g : Fin d => C.nAct [a] (NMor.unitWord C [a]).1 * Xs a g * C.nAct [a] (NMor.unitWord C [a]).1))

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The static data of the neutral combs at a member** (Section 15), for opened
representations `N` of the left and `NR` of the right multiplications of the neutral words with their laws, the
actions `Xs` of the letter families, the passage coefficients `Pi` and the class codes `code`, on pieces with nonempty
neutral words: the keys of the two actions of the comb of a word and of a letter on their neutral words, no vectors,
the schemes of the two blocks `schOfLR`, the test codes of the two blocks and the Gram key `0`, and the values of the
letters at their unit states on all labels of their neutral words, cut by the corner projections. -/
def combStaticN (hA : A.Laws) (hN : N.Laws) (hNR : NR.LawsR) (hρ : (neutralRep C).Laws C fun _ => True)
    (hnw : ∀ b, A.nw [b] ≠ []) (code : Cl → ℕ) (hcode : Function.Injective code) :
    ElemStaticR C (neutralRep C) (fun _ => True) Cl d where
  Xs := Xs
  Pi := Pi
  letCor _ b := (NMor.unitWord C [b]).1
  ops W _ := NeutralWire.combKeysLR N NR W
  vops _ _ := []
  rops _ b _ := NeutralWire.leafKeysLR N NR b
  rvops _ _ _ := []
  rval _ b _ := combRvalN N NR Xs Pi b
  rval_spec := fun _ b _ => ⟨R.allLabelsW (A.nw [b]), 0, fun e => e.elim0,
    fun _ hℓ => length_of_mem_allLabelsW hℓ, ElemRep.isCornerFamily_unitWord hA hρ b (hnw b), rfl, rfl, rfl, rfl,
    rfl⟩
  fval a _ := combFvalN N NR Xs Pi a
  fval_spec := by
    intro a c D hD
    obtain rfl := eq_unitWord_single c D hD
    exact ⟨R.allLabelsW (A.nw [a]), fun _ hℓ => length_of_mem_allLabelsW hℓ,
      ElemRep.isCornerFamily_unitWord hA hρ a (hnw a), rfl, rfl⟩
  sch W _ _ := A.schOfLR W.length 1
  vsch _ _ _ := []
  tests W b cls := A.testCodesLR (W ++ [b]) (classCodes cls code)
  gram _ _ _ := 0
  sch_spec := fun W b _ _ _ _ =>
    ⟨NeutralWire.nschemeSplitsC_mkey W [b]
        (NeutralWire.combKeysLR_schemeSplits hA hN.toCutLaw hNR.toCutLaw W b),
      NeutralWire.combKeysLR_sch_lt W b⟩
  vsch_spec := fun _ _ _ _ _ _ => ⟨rfl, fun _ _ _ _ _ => by
    simp only [List.getD_nil, List.map_nil, List.sum_nil, VerificationData.vlinePair_zero_right]⟩
  tests_spec := fun W b cls _ hcls hlw => by
    obtain ⟨ts, gm, h1, h2, h3, h4, h5⟩ :=
      NeutralWire.combKeysLR_tests (N := N) (NR := NR) hA (W ++ [b]) hlw cls code hcode hcls
    refine ⟨ts, gm, h1, h2, h3, fun g hg S hS => ?_, fun q => Or.inr ?_⟩
    · obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩⟩ := h4 g hg S hS
      exact ⟨⟨q, (NeutralWire.atUnit_nrep hN _ _).symm.trans hq⟩,
        ⟨q', (NeutralWire.atUnit_nrepR hNR _ _).symm.trans hq'⟩⟩
    · obtain ⟨g, hg, S, hS, hq⟩ := h5 q
      exact ⟨g, hg, S, hS, hq.imp (fun h => (NeutralWire.atUnit_nrep hN _ _).symm.trans h)
        (fun h => (NeutralWire.atUnit_nrepR hNR _ _).symm.trans h)⟩

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
