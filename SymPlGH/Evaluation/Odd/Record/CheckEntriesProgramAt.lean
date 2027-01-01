module

public import SymPlGH.Evaluation.Odd.Record.CheckEntriesNatAt
public import SymPlGH.Evaluation.Odd.Record.PhaseTargetAssembly

/-!
# The checking entries of the cut members as a program, at a member

Lemma 15.24 (for the fixed `x, y` the projections act
trivially, and these formulas give the three checking entries of its proof).

At a member `C` of the phase calculation over an abstract action and any realization of it:

* `Realization.exists_checkEntriesProgram`: one polynomial-time program prints, from the word of pieces, the class
  codes and the two index lists, the checking entries of all members of the canonical family on words of read pieces,
  in the order of `familyIndex` (`CheckProgram.entriesProgram` over the tables `checkTablesOf`);
* `Realization.ofFn_chkAt_cutMembers`: at tuples constant on the classes the checking entries of the cut members are
  those of the members (the corner projection fixes the basis vectors there, `Realization.chkAt_cornerCut`);
* `Realization.checkEntriesProgram_cutMembers`: so the program prints the checking entries of the cut members of the
  canonical family at the colour alphabet at every pair of tuples constant on the classes of the colour class map.

The same statements at the realization of realization data are `RealizationData.exists_checkEntriesProgram`,
`RealizationData.ofFn_chkAt_cutMembers` and `RealizationData.checkEntriesProgram_cutMembers`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NL" => listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A} {P : PhaseRecipe R laws}

/-- **The checking entry of a member is `chkAt` of its realized image** at the member (zero when the class counts do
not fit). -/
theorem checkEntry_eq_chkAt (Rz : C.Realization P) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf)) (U : List (Fin V.pieces))
    (cls : Fin U.length → Cl) (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (s s' : WordIdx V.spin U) :
    checkEntry Rz gens U cls nb s s' =
      chkAt s s' (Rz.omega' [] U (((canonicalPlacement C U cls gens nb).map fun m => m.1).getD 0)) := by
  unfold checkEntry
  cases canonicalPlacement C U cls gens nb with
  | none => simp
  | some m => rfl

namespace Realization

variable (Rz : C.Realization P)

/-- **The checking entries of the canonical family as a program** at the member (Lemma 15.24 end):
from the word of pieces, the class codes and the two index lists, one polynomial-time program prints the checking
entries of all members of the canonical family at `(s, s')` on a word of read pieces, in the order of `familyIndex`, at
any realization of the member. -/
theorem exists_checkEntriesProgram {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (code : Cl → ℕ)
    (hcode : Function.Injective code) (bs : List (Cl → Bool)) :
    ∃ prog : Program (List ℕ × List ℕ × List ℕ × List ℕ) (List P.L'.K)
        (prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding NL NL)))
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
      ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (_hcls : ∀ i, letterOf (cls i) = U.get i)
        (_hU : C.LiveWord U) (s s' : WordIdx V.spin U),
        prog.run (U.map Fin.val, List.ofFn (fun i => code (cls i)), wordIdxNats s, wordIdxNats s') =
          (familyIndex gens.length U.length bs).map fun nb => checkEntry Rz gens U cls nb s s' := by
  refine ⟨CheckProgram.entriesProgram P.L'.toValueCodecPresentation
    (checkTablesOf Rz gens code) (bs.map (swCodes code)) gens.length,
    fun U cls hcls hU s s' => ?_⟩
  refine (CheckProgram.entriesProgram_run _ _ _ _ _).trans ?_
  simp only [List.length_map]
  unfold familyIndex
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun n hn => ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun b _ => ?_
  simp only [Function.comp_apply]
  refine (CheckProgram.memberProgram_run _ _ _ _ _ _ _ _ (by simp [checkTablesOf])
      (fun k hk => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
        simpa using CheckProgram.mem_expVectors hn i)).trans ?_
  rw [Rz.checkEntry_eq_checkNat gens hgens code hcode U hU cls hcls (n, b) s s', List.map_ofFn]
  rfl

/-- **The checking entries of the cut members are those of the uncut members** at tuples constant on the classes
(Lemma 15.24 end: for the fixed `x, y` the projections act trivially), on a word of read pieces, at any
realization of the member. -/
theorem ofFn_chkAt_cutMembers {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (bs : List (Cl → Bool)) (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : C.NMor [] U)
    (hD : Dst.ω = VerShared.opCoords U (V.classAverageOp U cls)) (s s' : WordIdx V.spin U)
    (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (hs' : ∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) :
    (cutMembers C gens bs U cls Dst).map (fun y => chkAt s s' (Rz.omega' [] U y)) =
      (familyIndex gens.length U.length bs).map fun nb => checkEntry Rz gens U cls nb s s' := by
  unfold cutMembers
  rw [List.map_map]
  refine List.map_congr_left fun nb _ => ?_
  simp only [Function.comp_apply]
  rw [checkEntry_eq_chkAt]
  cases h : canonicalPlacement C U cls gens nb with
  | none => rfl
  | some m =>
    exact Rz.chkAt_cornerCut hU cls hcls s s' hs hs' Dst m hD (Rz.placement_mem gens hgens cls nb m h)

/-- **The checking entries program of the cut members** at the member (Lemma 15.24 end): for the
canonical family at the colour alphabet, one program prints, from the word of pieces, the codes of the colour class map
of two tuples `sx`, `sy` and two index lists `s`, `s'` constant on the classes, the checking entries at `(s, s')` of
the realized readings of the cut members, on a word of read pieces and for every corner projection of the colour class
map, at any realization of the member. -/
theorem checkEntriesProgram_cutMembers (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (bs : List (V.Colour → Bool)) :
    ∃ chk : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List P.L'.K)
        (prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding NL NL)))
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
      ∀ (U : List (Fin V.pieces)) (sx sy s s' : WordIdx V.spin U) (Dst : C.NMor [] U), C.LiveWord U →
        Dst.ω = V.opCoords U (V.classAverageOp U (V.colourOf U sx sy)) →
        (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s i).val = (V.wordFun U s j).val) →
        (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) →
          chk.run (U.map Fin.val, (List.ofFn fun i => V.colourCode (V.colourOf U sx sy i),
              (wordIdxNats s, wordIdxNats s'))) =
            (cutMembers C gens bs U (V.colourOf U sx sy) Dst).map fun m => chkAt s s' (Rz.omega' [] U m) := by
  obtain ⟨prog, hprog⟩ := Rz.exists_checkEntriesProgram gens hgens V.colourCode V.colourCode_injective bs
  refine ⟨prog, fun U sx sy s s' Dst hU hD hs hs' => ?_⟩
  have hcls : ∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → U.get i = U.get j := fun i j h =>
    (V.colourOf_const U sx sy i j h).1
  rw [hprog U (V.colourOf U sx sy) (fun i => V.colourLetter_colourOf U sx sy i) hU s s']
  exact (Rz.ofFn_chkAt_cutMembers hU gens hgens bs _ hcls Dst hD s s' hs hs').symm

end Realization

namespace RealizationData

variable (D : C.RealizationData P)

/-- **The checking entries of the canonical family as a program** at the member (Lemma 15.24 end),
at the realization of realization data (`Realization.exists_checkEntriesProgram`). -/
theorem exists_checkEntriesProgram {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (code : Cl → ℕ)
    (hcode : Function.Injective code) (bs : List (Cl → Bool)) :
    ∃ prog : Program (List ℕ × List ℕ × List ℕ × List ℕ) (List P.L'.K)
        (prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding NL NL)))
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
      ∀ (U : List (Fin V.pieces)) (cls : Fin U.length → Cl) (_hcls : ∀ i, letterOf (cls i) = U.get i)
        (_hU : C.LiveWord U) (s s' : WordIdx V.spin U),
        prog.run (U.map Fin.val, List.ofFn (fun i => code (cls i)), wordIdxNats s, wordIdxNats s') =
          (familyIndex gens.length U.length bs).map fun nb => checkEntry D.toRealization gens U cls nb s s' :=
  D.toRealization.exists_checkEntriesProgram gens hgens code hcode bs

/-- **The checking entries of the cut members are those of the uncut members** at tuples constant on the classes
(Lemma 15.24 end), on a word of read pieces, at the realization of realization data
(`Realization.ofFn_chkAt_cutMembers`). -/
theorem ofFn_chkAt_cutMembers {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (bs : List (Cl → Bool)) (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : C.NMor [] U)
    (hD : Dst.ω = VerShared.opCoords U (V.classAverageOp U cls)) (s s' : WordIdx V.spin U)
    (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (hs' : ∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) :
    (cutMembers C gens bs U cls Dst).map (fun y => chkAt s s' (D.omega' [] U y)) =
      (familyIndex gens.length U.length bs).map fun nb => checkEntry D.toRealization gens U cls nb s s' :=
  D.toRealization.ofFn_chkAt_cutMembers hU gens hgens bs cls hcls Dst hD s s' hs hs'

/-- **The checking entries program of the cut members** at the member (Lemma 15.24 end), at the
realization of realization data (`Realization.checkEntriesProgram_cutMembers`). -/
theorem checkEntriesProgram_cutMembers (gens : List (C.ColouredGen V.Colour V.colourLetter))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ D.dom [] g.word) (bs : List (V.Colour → Bool)) :
    ∃ chk : Program (List ℕ × (List ℕ × (List ℕ × List ℕ))) (List P.L'.K)
        (prodBitEncoding NL (prodBitEncoding NL (prodBitEncoding NL NL)))
        (listBitEncoding P.L'.toValueCodecPresentation.bitEncoding),
      ∀ (U : List (Fin V.pieces)) (sx sy s s' : WordIdx V.spin U) (Dst : C.NMor [] U), C.LiveWord U →
        Dst.ω = V.opCoords U (V.classAverageOp U (V.colourOf U sx sy)) →
        (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s i).val = (V.wordFun U s j).val) →
        (∀ i j, V.colourOf U sx sy i = V.colourOf U sx sy j → (V.wordFun U s' i).val = (V.wordFun U s' j).val) →
          chk.run (U.map Fin.val, (List.ofFn fun i => V.colourCode (V.colourOf U sx sy i),
              (wordIdxNats s, wordIdxNats s'))) =
            (cutMembers C gens bs U (V.colourOf U sx sy) Dst).map fun m =>
              chkAt s s' (D.toRealization.omega' [] U m) :=
  D.toRealization.checkEntriesProgram_cutMembers gens hgens bs

end RealizationData

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
