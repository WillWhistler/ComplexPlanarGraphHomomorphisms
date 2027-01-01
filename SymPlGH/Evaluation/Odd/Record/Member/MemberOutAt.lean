module

public import SymPlGH.Evaluation.Odd.Record.Member.MemberLabelsAt
public import SymPlGH.Evaluation.Odd.Record.Member.MemberReadAt

/-!
# The entry of a member at the comb of the target word, at a member

Lemma 15.24 (the coordinate of a projected ambient vector is `G⁻¹ B^* e_i`; the readout of the coordinates of
an element at the root of the comb).

At a member of a family over an abstract action, the value of the root of the comb of a word with a list of labels is
`PhaseWire.combValAt`. When the corners of the prefixes satisfy the laws of the chain at every list of at most one
label and, on a word whose readers the member keeps, the cut member `D m D` has the coordinates `ζ` over the flagged
members of the comb without labels, the readout of `ζ` there is the table of one corner family of the root at the cut
member and the identity, and the vector tables of the combs with one label each are its vector tables at the labels
(`PhaseWire.member_outAt`, from `memberReadP_cutMember`, `PhaseFamily.forgetV_combTreeKAt` and
`flatten_vTab_singleton`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum JoinProg
open CombExt (pfx clsPfx length_pfx)
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseWire

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)
  {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The value of the root of the comb of a word** at the member `i₀`, with the labels `labs`, over the prefix of
length `N` of the letter function. -/
def combValAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    (hAL : ∀ i, (F.F i).ActionLaws) (labs : List (List (ℕ × ℕ))) (N : ℕ) (i₀ : F.ι) (code : Cl → ℕ)
    (hcode : Function.Injective code) (a : ℕ → Fin V.pieces) (cl : ℕ → Cl) : NodeVal L.K × CombExt.CombE L.K :=
  (PhaseFamily.combTreeK (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs N i₀ code hcode) a cl N).eval
    R.conj (Fintype.card R.Reg) (CombExt.combX (recPres L) R.conj (Fintype.card R.Reg) d V.pieces)

variable {Wa F Xs Pi}

/-- **The entry of a member at the comb of the target word** (Section 15): for corners satisfying the
laws of the chain at every list of at most one label, when, on a word whose readers the member keeps, `D m D` has the
coordinates `ζ` over the flagged members of the comb without labels, the readout of `ζ` there and the vector tables of
the combs with one label each are the tables of one corner family of the root at the cut member and the identity, and
its vector tables at the labels. -/
theorem member_outAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    (hAL : ∀ i, (F.F i).ActionLaws) {i₀ : F.ι} (code : Cl → ℕ) (hcode : Function.Injective code)
    {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {a : ℕ → Fin V.pieces} {cl : ℕ → Cl}
    {Dn : ∀ k, (F.F i₀).NMor [] (pfx a k)} {k : ℕ}
    (Λ : ∀ labs : List (List (ℕ × ℕ)), labs.length ≤ 1 →
      ElemLaws Wa (PhaseFamily.combStaticAt Wa F Xs Pi hA hF hW hC hlive hAL labs (k + 1) i₀ code hcode) a cl Dn xs)
    (hd : 0 < d) (m : (F.F i₀).NMor [] (pfx a (k + 1))) (ζ : List L.K)
    (hζ : ζ.length =
      CChain.nAt (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode a cl).2.2.2 (k + 1))
    (hy : ocut R (F.F i₀).comp (readerWord laws V.reader (pfx a (k + 1))) ≠ 0 →
      ((F.F i₀).cornerCut (Dn (k + 1)) m).1 =
        ∑ c ∈ Finset.range
            (CChain.nAt (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode a cl).2.2.2 (k + 1)),
          ζ.getD c 0 • CChain.zN d ((F.F i₀).elemT a (fun j => (Dn j).1) xs) (PhaseComp.elemOne a (fun j => (Dn j).1))
            (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode a cl).2.2.2 (k + 1) c)
    (labs : List (List (ℕ × ℕ))) :
    ∃ labs₀ : List (List (ℕ × ℕ)),
      IsCornerFamily laws (PhaseComp.stateMat (pfx a (k + 1)) (Dn (k + 1)))
        (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₀) ∧
      ((CapRead.memberReadProgram (recPres L) (Fintype.card R.Reg)).run
          (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode a cl, ζ)).1 =
        (semTab R (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₀)
          [PhaseComp.stateMat (pfx a (k + 1)) ((F.F i₀).cornerCut (Dn (k + 1)) m), 1], 1) ∧
      (labs.map fun ℓ => (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [ℓ] (k + 1) i₀ code hcode a cl).1.2.1).flatten =
        vTab R (PhaseComp.labelFamily (pfx a (k + 1)) (Dn (k + 1)) labs₀)
          (labs.map (ambVec laws ((pfx a (k + 1)).map V.base))) := by
  have hv₀ := elemInv_combTreeK (Λ [] (Nat.zero_le _)) hd k
  obtain ⟨labs₀, hfam, hlabs, hread⟩ := memberReadP_cutMember hA hW hv₀ []
    (V.combVops_full [] (length_pfx a (k + 1))) m ζ hζ hy
  refine ⟨labs₀, hfam, congrArg Prod.fst hread, ?_⟩
  rw [← flatten_vTab_singleton]
  congr 1
  refine List.map_congr_left fun ℓ _ => ?_
  have hvℓ := elemInv_combTreeK (Λ [ℓ] (by simp)) hd k
  obtain ⟨-, -, -, labsℓ, Cs, n, -, -, -, hv1, -⟩ := hvℓ
  have h1 : (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [ℓ] (k + 1) i₀ code hcode a cl).1.2.2 = labsℓ := by
    show ((PhaseFamily.combTreeK _ a cl (k + 1)).eval _ _ _).1.2.2 = labsℓ
    rw [hv1]
  have h2 : (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [ℓ] (k + 1) i₀ code hcode a cl).1.2.2 =
      (combValAt Wa F Xs Pi hA hF hW hC hlive hAL [] (k + 1) i₀ code hcode a cl).1.2.2 :=
    congrArg (fun x => x.2.1) (PhaseFamily.forgetV_combTreeKAt Wa F Xs Pi hA hF hW hC hlive hAL [ℓ] [] (k + 1)
      (k + 1) i₀ code hcode a cl (k + 1))
  have hlab : labsℓ = labs₀ := by
    rw [← h1, h2]
    exact hlabs
  show ((PhaseFamily.combTreeK _ a cl (k + 1)).eval _ _ _).1.2.1 = _
  rw [hv1, hlab]
  show vTab R _ (V.combVops [ℓ] (k + 1) (pfx a (k + 1))) = _
  rw [V.combVops_full [ℓ] (length_pfx a (k + 1))]
  rfl

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
