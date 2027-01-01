module

public import SymPlGH.Even.Direct.WordTabSegment

/-!
# The word tables at the labels of three segments

Lemma 14.36 with the quotient lemma of Section 12: the definitions of the word tables of the
typed program are placed after the fibres of the readings of three segments of labels, the first being the segment of
the word tables (`wordTabSegment`), at `L0 = labelsFibreLenProgram W K F`.

* `wordTabs_rdsW`, `labelsRds_wordTabs`: the readings of the word tables lead the readings of the three segments;
* `wordTabs_denotesAt`: **the definitions of the word tables denote their tables** at the labels of the three
  segments (`DenotesAt` at `L0`), from the laws of the word tables of the typed program (`typedTabLaws`);
* `wordTabDefsP_run`: **the program of the definitions** at `L0 = labelsFibreLenProgram W K F` (`typedTabDefsP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Summation (DenotesAt FoldRel)
open SymPlGH.Record.Direct.CompileProg (NB BB)
open PlanarCounting.Statement (ExactFieldPresentation)

section Wiring

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  [Fintype (RT.Perms ⋊[actHom hτ.act hτ.mul] H)] {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (PP PTP : Program Context DecoProgram bits decoProgramBits)
  (LTP : Program Letter (Fin RT.letters) (prodBitEncoding NB BB) (finBitEncoding RT.letters))
  (SNP : Program (((Context × (ℕ × ℕ)) × Fin R₀.letters) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters))
      (listBitEncoding (finBitEncoding q))) NB)
  {eA : BitEncoding (RT.Perms × H)} (PVP : Program ((Context × ℕ) × List (Fin q)) (RT.Perms × H)
    (labelTupleBits bits q) eA)
  (κ : Context → ℕ → H) (D₀ : ∀ x, (Fin (arity x) → Fin q) → DecoReading R₀)
  (pv : ∀ x, (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (ι : RT.Perms × H ≃ RT.Perms ⋊[actHom hτ.act hτ.mul] H) (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r)
  (dflt : Fin r) (hLT : ∀ y, LTP.run y = loT y)
  (hSN : ∀ x (z : Fin (arity x) → Fin q) lab a,
    ((D₀ x z).start lab a : ℕ) = SNP.run (((x, lab), a), List.ofFn z) % R₀.readerCount a)
  (hPV : ∀ x (z : Fin (arity x) → Fin q) g, PVP.run ((x, g), List.ofFn z) = ι.symm (pv x z g))
  (K F : LabelSegment bits q r arity)

/-- **The readings of the segment of the word tables** are the readings of the word tables of the typed program. -/
theorem wordTabs_rdsW {x : Context} (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x)) :
    (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN hPV).rdsProgram.run
        x =
      tabReadings (typedDecoProgram T lo tl (PP.run x))
        (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
        (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal := by
  show (rdsWP PTP _ _ slotVal pairVal).run x = _
  rw [rdsWP_run, hPT]

/-- **The readings of the word tables lead the readings of the three segments.** -/
theorem labelsRds_wordTabs {x : Context} (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x)) :
    labelsRds (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN hPV)
        K F x =
      tabReadings (typedDecoProgram T lo tl (PP.run x))
        (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
        (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal ++
        (shiftReadings ((wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
            hLT hSN hPV).lenP.run x) (K.rdsProgram.run x) ++
          shiftReadings ((wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
            hLT hSN hPV).lenP.run x + K.lenP.run x) (F.rdsProgram.run x)) := by
  rw [labelsRds, wordTabs_rdsW loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN hPV
    hPT, List.append_assoc]

variable (st : Context → ℕ × ℕ → H × Fin R₀.letters) (tw : Context → ℕ → H)
  (Γ : Context → Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {M : MoritaLines RT laws} (VC : WordClasses T M)
  (reached : H → Fin M.blocks → Prop) {nH nG : ℕ} (eH : H ≃ Fin nH) (eG : RT.Perms ⋊[actHom hτ.act hτ.mul] H ≃ Fin nG)
  (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)

/-- **The definitions of the word tables denote their tables at the labels of the three segments**
(Lemma 14.36); Section
14: placed at `L0 = labelsFibreLenProgram W K F` after the fibres of the readings of the three segments, the
segment of the word tables first, when the relation of the fold is the fibre relation below `L0` and the table of the
key at the index of every key, under the laws of the word tables of the typed program. -/
theorem wordTabs_denotesAt [RT.PrincipalReaders] (x : Context) (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal)
    {rel : ℕ → (Fin (arity x) → Fin q) → Prop}
    (hrel0 : ∀ j < (fibreDefs id (labelsRds (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv
        slotVal ι pairVal dflt hLT hSN hPV) K F x)).length,
      rel j = FoldRel (D x) (fun _ _ => False)
        (labelsLab (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
          hSN hPV) K F x)
        (fibreDefs id (labelsRds (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι
          pairVal dflt hLT hSN hPV) K F x)) j)
    (hrel : ∀ i < (typedDecoProgram T lo tl (PP.run x)).length, ∀ b l m c K',
      rel (tabIdx VC eH eG ((labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv
        slotVal ι pairVal dflt hLT hSN hPV) K F).run x) i b l m c K') = fun z =>
          typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached i b l m c = true ∧
            wordTab VC (typedDecoProgram T lo tl (PP.run x))
              (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x)) (D x)
              (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x))) i b l m.left c K' z)
    (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
    (hlo : ∀ y l, loT (tl y l) = T.lo l (lo y)) (hun : ∀ y l, untyped (loT (tl y l)) = lo y)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (hpos : ∀ a, 0 < readers a)
    (hpvr : ∀ z h, (pv x z h).right = tw x h)
    (hκ : ∀ i u, TypesNode T lo (st x) (tw x) (PP.run x) i u → TypesNode T lo (st x) (tw x) (PP.run x) i (κ x i))
    (hpvΓ : ∀ z h, D x z → pv x z h ∈ Γ x) (hrep : ∀ K', reached (VC.rep K').1 (VC.rep K').2)
    (hvis : ∀ l c, reached l c → (VC.classOf l c).isSome) :
    DenotesAt (D x)
      (labelsLab (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN
        hPV) K F x)
      ((labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
        hLT hSN hPV) K F).run x)
      (tabDefs VC eH eG (typedDecoProgram T lo tl (PP.run x))
        (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x)))
        (typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached) (fun m => m.left)
        (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
        (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
        ((labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
          hLT hSN hPV) K F).run x)) rel := by
  have hsplit := labelsRds_wordTabs loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
    hSN hPV K F hPT
  refine denotesAt_tabDefs VC eH eG (typedDecoProgram T lo tl (PP.run x))
    (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x)))
    (typedTabOk T lo (st x) (tw x) (PP.run x) (Γ x) reached) (fun m => m.left)
    (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
    (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
    (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x)) (fun h' z => pv x z (decoOfAddr H (PP.run x) h'))
    (D x)
    (shiftReadings ((wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
        hSN hPV).lenP.run x) (K.rdsProgram.run x) ++
      shiftReadings ((wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
        hSN hPV).lenP.run x + K.lenP.run x) (F.rdsProgram.run x))
    ((labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT
      hSN hPV) K F).run x)
    (typedTabLaws loT hτ (st x) (tw x) (PP.run x) (Γ x) VC reached untyped hcount (κ x) (D₀ x) (pv x) (D x) hmate
      hdual hlo hun hsd hpos hpvr hκ hpvΓ hrep hvis) dflt ?_ (fun s => Finset.mem_toList.mpr
      (Finset.mem_univ s)) (fun v => Finset.mem_toList.mpr (Finset.mem_univ v)) hslotVal hpairVal ?_ ?_ hrel
  · intro ℓ hℓ z _
    have hW : ℓ < (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN
        hPV).lenP.run x := by
      show ℓ < (lenWP PTP).run x
      rw [lenWP_run, hPT]
      exact hℓ
    rw [labelsLab_first _ K F x hW]
    change tabLab (PTP.run x) slotVal pairVal (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x))
      (fun h' z => pv x z (decoOfAddr H (PP.run x) h')) dflt ℓ z = _
    rw [hPT]
  · rw [← hsplit, length_fibreDefs_labels]
  · intro j hj
    rw [← hsplit] at hj ⊢
    exact hrel0 j hj

/-- **The program of the definitions of the word tables at the labels of the three segments**: `tabDefsProgram` with the
lifts and the condition of the typed program at `L0 = labelsFibreLenProgram W K F`. -/
theorem wordTabDefsP_run (eAk : BitEncoding (RT.Perms × H))
    (SP : Program Context (List (RT.Perms × H)) bits (listBitEncoding eAk))
    (TTP : Program Context (List (List Bool)) bits (listBitEncoding (listBitEncoding BB)))
    (WPT : Program Context (List (H × H)) bits (liftTableBits H))
    (LNP SFP : Program Context (List Bool) bits (listBitEncoding BB)) (x : Context)
    (hPT : PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (hTT : ∀ i < (PP.run x).length, ∀ u, rowAt (TTP.run x) i u = true ↔ TypesNode T lo (st x) (tw x) (PP.run x) i u)
    (hWP : ∀ i < (PP.run x).length, ((WPT.run x).getD i (1, 1)).1 = wordPerm T.σ (tabNodeLetters lo (PP.run x) i))
    (hLN : ∀ i < (PP.run x).length, (LNP.run x).getD i false = true ↔ TabNodeLines T lo (PP.run x) (M := M) i)
    (hSF : ∀ i < (PP.run x).length, (SFP.run x).getD i false = true ↔ TabNodeSorts T lo (st x) (PP.run x) i)
    (hmate : ∀ y, T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (hdual : ∀ y l, tl (dualLetter y) (T.σ (lo y) * l) = dualLetter (tl y l))
    (hun : ∀ y l, untyped (loT (tl y l)) = lo y) :
    (tabDefsProgram VC eH eG PTP (typedLiftProgram eH WPT) (typedTabOkP VC eH eG ι eAk SP TTP WPT LNP SFP) (fun m => m.left)
        (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
        (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
        (labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
          hLT hSN hPV) K F)).run x =
      tabDefs VC eH eG (typedDecoProgram T lo tl (PP.run x))
        (tabNodeLift T.σ (fun y => untyped (loT y)) (typedDecoProgram T lo tl (PP.run x)))
        (typedTabOk T lo (st x) (tw x) (PP.run x) (Subgroup.closure {y | y ∈ (SP.run x).map ι}) (T.Reached M))
        (fun m => m.left) (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
        (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
        ((labelsFibreLenProgram (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt
          hLT hSN hPV) K F).run x) :=
  typedTabDefsP_run VC eH eG ι eAk SP TTP WPT LNP SFP lo tl (st x) (tw x) (fun x => PP.run x)
    (fun y => untyped (loT y)) hmate hdual hun PTP _ _ _ _ _ x hPT hTT hWP hLN hSF _ rfl

end Wiring

end SymPlGH.Record.Direct
