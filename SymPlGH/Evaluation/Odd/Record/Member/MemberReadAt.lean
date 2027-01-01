module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberRead
public import SymPlGH.Evaluation.Odd.Record.ElemCombStepAt
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerRankAt

/-!
# The tables of an element read at the root of a comb, at a family of members

See Section 15.

At the root of the comb over a prefix read at the member `i₀` of a family of the phase calculation over an abstract
action, the tables read for coordinates `ζ` over the flagged members of the prefix (`memberRead`) are the tables of the
corner family of the node at any matrix whose tables are the combination with the coefficients `ζ` of the tables of
the actions of the flagged members, and at the identity (`PhaseWire.memberRead_eq_blocks`). The cut member `D m D` is
the product of the values (`PhaseComp.cornerCut_val`); when the member keeps the readers of the prefix and the cut
member has the coordinates `ζ` over the flagged members, the readout of `ζ` gives its tables. When the member does not
keep the readers of the prefix, every actual state acts as zero there (`PhaseComp.stateMat_eq_zero_of_readers`), the
corner family is zero and every table vanishes (`PhaseComp.blocksOf_labelFamily_zero`), so the readout of any `ζ`
gives the tables of the cut member (`PhaseWire.memberReadP_cutMember`).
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

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerShared R laws} {A : PhaseAction V}

namespace PhaseComp

variable {C : PhaseComp A} {U : List (Fin V.pieces)}

/-- **The cut member `D m D`** is the product `D m D` of the values. -/
theorem cornerCut_val (D m : C.NMor [] U) : (cornerCut D m).1 = C.sMul U (C.sMul U D.1 m.1) D.1 := rfl

/-- **On the corner family of a state acting as zero, every table vanishes.** -/
theorem blocksOf_labelFamily_zero {D : C.NMor [] U} (h : stateMat U D = 0) (labs : List (List (ℕ × ℕ)))
    (X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × WordIdx R.letterDim (U.map V.base)) L.K) :
    blocksOf R (labelFamily U D labs) X = 0 := by
  funext j j' t t'
  simp [blocksOf, labelFamily, h]

end PhaseComp

namespace PhaseWire

variable (Wa : PhaseWire A) {F : PhaseFamily A} {i₀ : F.ι} {Cl : Type} [Fintype Cl] [DecidableEq Cl] {d : ℕ}

variable {Wa} in
/-- **The tables of an element read at the node of a prefix** (Lemma 15.24, the restricted actions at the output): when
the value `v` of the prefix of length `k` satisfies the invariant of the comb, the tables read from `v` for the
coordinates `ζ` are the tables of the corner family of the node at any matrix `M` whose tables are the combination
with the coefficients `ζ` of the tables of the actions of the flagged members, and at the identity; the node carries
the labels and the vector tables of that family. -/
theorem memberRead_eq_blocks {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {k : ℕ}
    {v : NodeVal L.K × CombExt.CombE L.K} (hv : ElemInv Wa St a cl Dn xs k v) (ζ : List L.K)
    (hζ : ζ.length = CChain.nAt v.2.2.2 k) :
    ∃ labs : List (List (ℕ × ℕ)), (∀ ℓ ∈ labs, ℓ.length = (pfx a k).length) ∧
      IsCornerFamily laws (PhaseComp.stateMat (pfx a k) (Dn k)) (PhaseComp.labelFamily (pfx a k) (Dn k) labs) ∧
      v.1.2.2 = labs ∧
      v.1.2.1 = vTab R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (St.vops (pfx a k) (clsPfx cl a k)) ∧
      ∀ M, blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) M =
          ∑ c ∈ Finset.range (CChain.nAt v.2.2.2 k), ζ.getD c 0 •
            blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (Wa.sAct (pfx a k)
              (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
                v.2.2.2 k c)) →
        memberRead labs.length (Fintype.card R.Reg) v.1.1 v.2.1.1 v.2.2.1 ζ =
          semTab R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) [M, 1] := by
  obtain ⟨-, -, -, labs, Cs, n, hn, hℓ, hfam, hv1, hs, -, -, hflag⟩ := hv
  refine ⟨labs, hℓ, hfam, by rw [hv1], by rw [hv1], fun M hM => ?_⟩
  have hmem : memberTab labs.length (Fintype.card R.Reg) v.1.1 v.2.1.1 v.2.2.1 ζ =
      encBlk (blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) M) := by
    rw [memberTab_encBlk _ _ _ _ (fun c => blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs)
      (Wa.sAct (pfx a k) (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs)
        (PhaseComp.elemOne a (fun j => (Dn j).1)) v.2.2.2 k c)))
      fun i hi => hflag i (by rw [hn, ← hζ]; exact hi), hζ, hM]
  have hid : v.1.1.getD v.2.1.1 [] = encBlk (blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) 1) := by
    have hlenS : ((St.ops (pfx a k) (clsPfx cl a k)).map (mkey R)).length =
        (St.ops (pfx a k) (clsPfx cl a k)).length := List.length_map _
    rw [hv1, hs]
    dsimp only
    rw [← hlenS, semTabC_getD _ _ (by simp [CombExt.nodeList]), CombExt.getD_nodeList_one, blocksOfC_one]
  simp only [memberRead, semTab, List.map_cons, List.map_nil, hmem, hid]

variable {Wa} in
/-- **The entry of a cut member** (Section 15): at the node of a prefix satisfying the invariant of the
comb whose static vectors are the ambient vectors of a list of labels, when, if the member keeps the readers of the
prefix, the cut member `D m D` has the coordinates `ζ` over the flagged members, the readout of `ζ` is the table of the
corner family of the node at the action of the cut member and the identity, the index of the identity, and the vector
tables of that family at the ambient vectors of the labels; the labels of the family are those of the value. -/
theorem memberReadP_cutMember (hA : A.Laws) (hW : Wa.Laws) {St : F.ElemStatic i₀ Cl d} {a : ℕ → Fin V.pieces}
    {cl : ℕ → Cl} {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {k : ℕ}
    {v : NodeVal L.K × CombExt.CombE L.K} (hv : ElemInv Wa St a cl Dn xs k v) (labsIn : List (List (ℕ × ℕ)))
    (hvops : St.vops (pfx a k) (clsPfx cl a k) = labsIn.map (ambVec laws ((pfx a k).map V.base)))
    (m : (F.F i₀).NMor [] (pfx a k)) (ζ : List L.K) (hζ : ζ.length = CChain.nAt v.2.2.2 k)
    (hy : ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a k)) ≠ 0 →
      ((F.F i₀).cornerCut (Dn k) m).1 = ∑ c ∈ Finset.range (CChain.nAt v.2.2.2 k), ζ.getD c 0 •
        CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1)) v.2.2.2 k c) :
    ∃ labs : List (List (ℕ × ℕ)),
      IsCornerFamily laws (PhaseComp.stateMat (pfx a k) (Dn k)) (PhaseComp.labelFamily (pfx a k) (Dn k) labs) ∧
      v.1.2.2 = labs ∧
      (CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run (v, ζ) =
        ((semTab R (PhaseComp.labelFamily (pfx a k) (Dn k) labs)
            [PhaseComp.stateMat (pfx a k) ((F.F i₀).cornerCut (Dn k) m), 1], 1),
          vTab R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (labsIn.map (ambVec laws ((pfx a k).map V.base)))) := by
  obtain ⟨labs, -, hfam, hlabs, hVT, hread⟩ := memberRead_eq_blocks hv ζ hζ
  have hB : blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs)
      (PhaseComp.stateMat (pfx a k) ((F.F i₀).cornerCut (Dn k) m)) =
        ∑ c ∈ Finset.range (CChain.nAt v.2.2.2 k), ζ.getD c 0 •
          blocksOf R (PhaseComp.labelFamily (pfx a k) (Dn k) labs) (Wa.sAct (pfx a k)
            (CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
              v.2.2.2 k c)) := by
    by_cases hlive : ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a k)) = 0
    · have h0 := PhaseComp.stateMat_eq_zero_of_readers hA (Dn k) hlive
      simp only [PhaseComp.blocksOf_labelFamily_zero h0, smul_zero, Finset.sum_const_zero]
    · rw [← Wa.sAct_nmor hW, hy hlive, ← Wa.sActL_apply, map_sum]
      simp only [map_smul]
      rw [blocksOf_sum_smul]
      rfl
  refine ⟨labs, hfam, hlabs, ?_⟩
  have hv' : v = ((v.1.1, v.1.2.1, v.1.2.2), v.2) := rfl
  rw [hv', CapRead.memberReadProgram_run, hlabs, hread _ hB, hVT, hvops]

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
