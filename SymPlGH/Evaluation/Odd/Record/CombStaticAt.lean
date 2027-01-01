module

public import SymPlGH.Evaluation.Odd.Record.CombStaticKeysAt
public import SymPlGH.Evaluation.Odd.Record.LeafFamiliesAt
public import SymPlGH.Evaluation.Odd.Record.CombElemAt
public import SymPlGH.Evaluation.Odd.Record.CombStaticVecs
public import SymPlGH.Evaluation.Odd.Record.FamilyCodesAt

/-!
# The static data of the combs over words at the members of a family

Lemma 15.24 (the comb of a word: the keys and the vectors of
its joins, the actions of the letter families, the passage coefficients of a letter across a word, the values of the
letters), Lemma 15.17 (a juxtaposition reads its second factor at the member reached at the right end of
the first).

The static data of the combs over words read at the member `i₀` of a family (`combStaticAt`, an `ElemStatic`), for
given actions `Xs` of the letter families and passage coefficients `Pi`: the keys of the comb of a prefix at `i₀`
(`combKeysAt`) and of a letter at the member reached after the prefix (`nextMember`), the vectors of the ambient labels
below the length `N` and at it (`combVops`), the schemes of the keys (`schOf`) and of the vectors (`combVsch`), the test
codes of the class codes and the Gram key `0`; the values of a letter as a right child at a member and as the first
letter at `i₀`, on the family of all its labels at the corner of the piece (`isCornerFamily_leafAll`). On one piece
every corner of the class map is the corner of the pieces, the actual maps into a piece not read at a member being zero
(`eq_pieceClassCorner_single`).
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

/-! ## The corner of one piece -/

namespace PhaseComp

open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **An actual map into a piece that is not read at the member is zero**: it is cut by the member and fixed by the
projection of the piece, which the member cuts to zero. -/
theorem eq_zero_of_not_live {U : List (Fin V.pieces)} {b : Fin V.pieces} (hb : ¬ C.Live b)
    {f : R.OMap (A.nw U) (A.nw [b])} (hf : f ∈ C.actual U [b]) : f = 0 := by
  have h1 := C.actual_cut U [b] f hf
  have h2 := C.actual_proj U [b] f hf
  calc f = ocut R C.comp (ocomp laws (A.projWord [b]) (ocomp laws f (A.projWord U))) := by rw [h2, h1]
    _ = 0 := by rw [ocut_ocomp, C.dead_zero b hb, ocomp_zero_left]

/-- **On one piece every corner of a class map is the corner of the pieces**, whether the piece is read at the member
or not. -/
theorem eq_pieceClassCorner_single {b : Fin V.pieces} {Cl : Type} [DecidableEq Cl] (c : Cl) (D : C.NMor [] [b])
    (hD : D.ω = opCoords [b] (V.classAverageOp [b] fun _ => c)) : D = C.pieceClassCorner [b] := by
  by_cases hb : C.Live b
  · refine eq_pieceClassCorner (by simp) (fun p hp => ?_) (fun _ => c) D hD
    rw [List.mem_singleton] at hp
    rw [hp]
    exact hb
  · have hl : ¬ C.LiveWord [b] := fun h => hb (h b (List.mem_singleton_self b))
    apply Subtype.ext
    rw [eq_zero_of_not_live hb D.2]
    simp only [pieceClassCorner, hl, ↓reduceDIte]

end PhaseComp

/-! ## The values of the letters -/

namespace PhaseFamily

open VerificationData (classCodes)
open VerShared (length_of_mem_leafAllLabels testCodesOf)
open VerShared (opCoords classAverageOp)

variable {V : VerShared R laws} {A : PhaseAction V} (Wa : PhaseWire A) (F : PhaseFamily A) {d : ℕ}
  (Xs : (b : Fin V.pieces) → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim ([b].map V.base)) (R.Reg × WordIdx R.letterDim ([b].map V.base)) L.K)
  (Pi : (W : List (Fin V.pieces)) → Fin V.pieces → Fin d → Fin d →
    Matrix (R.Reg × WordIdx R.letterDim (W.map V.base)) (R.Reg × WordIdx R.letterDim (W.map V.base)) L.K)

/-- **The value of a letter as a right child** at the member `j`: the tables of all its labels at the corner of the
piece at the keys of the letter at `j`, the actions of the letter families, the passage coefficients and their line
insertions (`letterOps`, no flagged products), the vector tables at the vectors of its position; its record. -/
def combRvalAt (j : F.ι) (b : Fin V.pieces) : NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R (PhaseComp.labelFamily [b] ((F.F j).pieceClassCorner [b]) (V.leafAllLabels [b]))
      (CombExt.letterOps (fun s s' => mkey R (R.lineInsert (lineUnit R s s')))
        ((Wa.keysAt F j (.leaf [b])).map (mkey R)) (fun g : Fin d => mkey R (Xs b g))
        (fun a' k'' k' => hatKey R laws ([b].map V.base) (Pi [b] a' k'' k'))
        (fun e : Fin 0 => e.elim0)),
    vTab R (PhaseComp.labelFamily [b] ((F.F j).pieceClassCorner [b]) (V.leafAllLabels [b])) (V.letterVops b),
    V.leafAllLabels [b]),
   (((Wa.keysAt F j (.leaf [b])).length, d, b.val), ([], [])))

/-- **The value of the first letter** at the member `i₀`, for its corner `D` and labels `ls`, with the vectors of the
labels `labs` at the length `N`: the tables at the keys of the comb, the actions of the letter families, the passage
coefficients and the products of the flagged projected actions with them (`nodeList`), the vector tables; the record of
its flagged projected actions (`letterRec`). -/
def fvalOfAt (labs : List (List (ℕ × ℕ))) (N : ℕ) (i₀ : F.ι) (a : Fin V.pieces) (D : (F.F i₀).NMor [] [a])
    (ls : List (List (ℕ × ℕ))) : NodeVal L.K × CombExt.CombE L.K :=
  ((semTabC R (PhaseComp.labelFamily [a] D ls)
      (CombExt.nodeList ((Wa.combKeysAt F i₀ [a]).map (mkey R)) ((List.ofFn (Xs a)).map (mkey R))
        (fun a' (k' g : Fin d) => hatKey R laws ([a].map V.base) (Pi [a] a' k' g))
        (fun c' a' (k' g : Fin d) =>
        mkey R ((1 :: List.ofFn fun g : Fin d => PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D).get
          ((CombExt.opSel (PhaseComp.labelFamily [a] D ls)
            (1 :: List.ofFn fun g : Fin d => PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D)).get c')) *
          hatKey R laws ([a].map V.base) (Pi [a] a' k' g)) []),
    vTab R (PhaseComp.labelFamily [a] D ls) (V.combVops labs N [a]), ls),
   CombExt.letterRec (PhaseComp.labelFamily [a] D ls) (Wa.combKeysAt F i₀ [a]).length a.val
     (fun g : Fin d => PhaseComp.stateMat [a] D * Xs a g * PhaseComp.stateMat [a] D))

/-- **The value of the first letter** at the member `i₀`, on all its labels at the corner of the piece. -/
def combFvalAt (labs : List (List (ℕ × ℕ))) (N : ℕ) (i₀ : F.ι) (a : Fin V.pieces) :
    NodeVal L.K × CombExt.CombE L.K :=
  fvalOfAt Wa F Xs Pi labs N i₀ a ((F.F i₀).pieceClassCorner [a]) (V.leafAllLabels [a])

/-! ## The static data -/

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The static data of the combs over words** read at the member `i₀` (Lemma 15.24), for the actions
`Xs` of the letter families, the passage coefficients `Pi`, the labels `labs`, the length `N` and the class codes
`code`: the keys of the comb of a prefix at `i₀` and of a letter at the member reached after the prefix, the vectors of
the labels, the schemes, the test codes and the Gram key `0`, and the values of the letters on all their labels at the
corner of the piece. -/
def combStaticAt (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) (hlive : F.LivePropagates)
    (hAL : ∀ i, (F.F i).ActionLaws) (labs : List (List (ℕ × ℕ))) (N : ℕ) (i₀ : F.ι) (code : Cl → ℕ)
    (hcode : Function.Injective code) : F.ElemStatic i₀ Cl d where
  Xs := Xs
  Pi := Pi
  jOf W := F.nextMember i₀ W
  ops W _ := Wa.combKeysAt F i₀ W
  vops W _ := V.combVops labs N W
  rops j b _ := Wa.keysAt F j (.leaf [b])
  rvops _ b _ := V.letterVops b
  rval j b _ := combRvalAt Wa F Xs Pi j b
  rval_spec := by
    intro j b c D₂ hD₂
    obtain rfl := PhaseComp.eq_pieceClassCorner_single c D₂ hD₂
    exact ⟨V.leafAllLabels [b], 0, fun e => e.elim0, fun ℓ hℓ => length_of_mem_leafAllLabels hℓ,
      PhaseComp.isCornerFamily_leafAll hA (hAL j) b, rfl, rfl, rfl, rfl, rfl⟩
  fval a _ := combFvalAt Wa F Xs Pi labs N i₀ a
  fval_spec := by
    intro a c D hD
    obtain rfl := PhaseComp.eq_pieceClassCorner_single c D hD
    exact ⟨V.leafAllLabels [a], fun ℓ hℓ => length_of_mem_leafAllLabels hℓ,
      PhaseComp.isCornerFamily_leafAll hA (hAL i₀) a, rfl, rfl⟩
  sch W _ _ := A.schOf W.length 1
  vsch W b _ := V.combVsch labs N W b
  tests W b cls := V.testCodesOf ((W ++ [b]).map Fin.val) (classCodes cls code)
  gram _ _ _ := 0
  sch_spec := by
    intro W b cls c htr _
    exact ⟨Wa.combKeysAt_schemeSplits hA hF hW hC W b htr, PhaseWire.combKeysAt_sch_lt i₀ _ W b⟩
  vsch_spec := fun W b _ _ _ _ => V.combVsch_splits labs N W b
  tests_spec := fun W b cls htr hcls hlw =>
    PhaseWire.combKeysAt_tests hA hF hlive i₀ (W ++ [b]) (by rw [htr]; rfl) hlw cls code hcode hcls

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
