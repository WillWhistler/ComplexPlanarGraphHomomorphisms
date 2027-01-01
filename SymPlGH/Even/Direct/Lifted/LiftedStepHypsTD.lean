module

public import SymPlGH.Even.Direct.Lifted.LiftedRotMoveTD
public import SymPlGH.Even.Direct.Lifted.LiftedElimCarriedTD
public import SymPlGH.Even.Direct.Lifted.LiftedElimRouteTD
public import SymPlGH.Even.Direct.Lifted.LiftedLiveLift

/-!
# The hypotheses of the steps at the lifts at the typed datum

Lemmas 14.23 and 14.34, read at the typed datum. A position carried at the lifts depends on its
expression only through the kinds and the lifts of its
variables, so it passes from the parts of a rotation, a cap and a tensor product to the whole
(`varCarriedL_of_same`, `varCarriedL_of_tensorL`, `varCarriedL_of_tensorR`). With the ports read from the left lifts
of their words, the readers of the cups and caps at their lifts (`tdWordReader`), the variables read by `VarReadTD`,
the admissible values `AdmTD` and the carried positions `SlotAtTD`, the laws of the reading at the typed datum, the
move law of the rotation (`rotMoveL_tdV`) and the carried slots at `tdCl` give the hypotheses of the steps
(`stepHypsL_td`) and of the live steps (`liveHypsL_td`) at the lifts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CarriedBack

variable {R₀ : RecordDatum L} {H : Type} [Group H] {outP : CExpr R₀.signature → H} {M : Type} {d : ℕ}
  {C : H → Option (Fin R₀.letters) → ℕ → (ℕ × ℕ × Bool) → M → Prop}

/-- A carried position passes back to an expression with the same kinds and lifts of variables. -/
theorem varCarriedL_of_same {ρ ρ' : H} {c c' : CExpr R₀.signature} {y : List (Fin d)} {t : ℕ × ℕ × Bool} {i : ℕ}
    {g : M} (hk : CExpr.varKinds c' = CExpr.varKinds c) (hl : varLiftsL outP ρ' c' = varLiftsL outP ρ c)
    (h : VarCarriedL outP C ρ c (y.take (nVars c)) t i g) : VarCarriedL outP C ρ' c' y t i g := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  have hi : i < nVars c := (List.getElem?_eq_some_iff.mp h1).1
  exact ⟨k, l, by rw [hk]; exact h1, by rw [hl]; exact h2, by rw [slotVal_take _ hi] at h3; exact h3⟩

/-- A carried position of the first arm passes to the tensor product. -/
theorem varCarriedL_of_tensorL (ρ : H) (f g : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ)
    (m : M) (hi : i < nVars f) (h : VarCarriedL outP C (permLift (outP g) ρ) f (y.take (nVars f)) t i m) :
    VarCarriedL outP C ρ (.tensor f g) y t i m := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  have hlf : (varLiftsL outP (permLift (outP g) ρ) f).length = nVars f := length_varLiftsL outP _ f
  refine ⟨k, l, ?_, ?_, by rw [slotVal_take _ hi] at h3; exact h3⟩
  · simpa [CExpr.varKinds, List.getElem?_append_left hi] using h1
  · simp only [varLiftsL]
    rwa [List.getElem?_append_left (by rw [hlf]; exact hi)]

/-- A carried position of the second arm passes to the tensor product. -/
theorem varCarriedL_of_tensorR (ρ : H) (f g : CExpr R₀.signature) (y : List (Fin d)) (t : ℕ × ℕ × Bool) (i : ℕ)
    (m : M) (h : VarCarriedL outP C ρ g (y.drop (nVars f)) t i m) :
    VarCarriedL outP C ρ (.tensor f g) y t (i + nVars f) m := by
  obtain ⟨k, l, h1, h2, h3⟩ := h
  have hlf : (varLiftsL outP (permLift (outP g) ρ) f).length = nVars f := length_varLiftsL outP _ f
  refine ⟨k, l, ?_, ?_, by rw [slotVal_drop, Nat.add_comm] at h3; exact h3⟩
  · simp only [CExpr.varKinds]
    rwa [List.getElem?_append_right (by simp [nVars]), show i + nVars f - (CExpr.varKinds f).length = i by
      simp [nVars]]
  · simp only [varLiftsL]
    rwa [List.getElem?_append_right (by rw [hlf]; omega), hlf, Nat.add_sub_cancel]

end CarriedBack

section StepsTD

variable {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
  {d : ℕ} (code : RT.Perms ↪ Fin d) (inProgram outP : CExpr R₀.signature → H) (X : CompressedExpansion R₀.signature)
  (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ) (ν : ℕ → H) (segs : ℕ → List (ℕ × Bool)) (e0 : ℕ)
  (addr : ℕ → ℕ)

local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

variable {T lo tl loT hτ pv D₀ untyped hcount P κ st inProgram outP X ws segs e0 addr}

/-- **The hypotheses of the steps at the lifts at the typed datum** (Lemmas 14.23 and 14.34): the members read by the
reading of the typed datum, the readers of the cups and caps at their lifts, the ports read from the left lifts of their
words, the variables read by `VarReadTD`, the admissible values `AdmTD` at the frame twists `ν`, the positions carried
at the typed datum at `tdCl`, when the input and output permutations are those of the words, the decorated reading `D₀`
reads the letters of the expansion and the runs of the ports their letters (`RunLetters`), the starts of the typed
reading are those of the dual letters, and the empty word sits at `e0`. -/
theorem stepHypsL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hD₀ : D₀.lo = lo) (HL₀ : RunLetters X ws P D₀ segs addr)
    (hact1 : ∀ t, act t 1 = 1)
    (hstart : ∀ lab y, ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab
      (loT (dualLetter y)) : ℕ) = (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab (loT y))
    (he0 : portWordAt ws (e0, false) = []) :
    StepHypsL T code act inProgram outP X ws P 𝓡 (AdmTD hτ outP ν)
      (tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP)
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr
      (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H)) (VarReadsL outP (VarReadTD hτ code))
      (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) := by
  have HL := runLettersL_td (T := T) (lo := lo) (tl := tl) (hreaders := hreaders) (outP := outP)
    (DT := tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) hτ pv I.lo_tl hD₀ HL₀
  exact {
    letters := HL
    ports := portLiftsL_td (T := T) (lo := lo) (tl := tl) (hreaders := hreaders) hτ pv hout hD₀ HL₀
    words := wordLiftsL_cupCapReader 𝓡 P (fun lam J => (cupCapLift outP lam J : H)) _ outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) addr
      (fun lam q => cupCapLift_ports outP addr lam q)
    wordsEmpty := cupCapReader_lit 𝓡 P _ _ (fun lam J => typedSlotReader_lit _ _ _ _ _ _ _ _ _ _ _ lam J)
    inPerm := hin
    outPerm := hout
    mate := fun x => by rw [hX]; exact I.mate x
    act1 := hact1
    dual := dualLaw_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.dual I.sortDual hstart
    stepDual := stepDual_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.mate
    move := rotMoveL_tdV hτ code ν pv I.lo_tl
      (start_tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ I.untyped_lo) hin hout HL
    rdRot := fun ρ leaf p row c y h => varReadsL_rot e0 addr ρ leaf p row c y h
    crRot := fun ρ p row c y j i g h => varCarriedL_rot e0 addr ρ p row c y j i g h
    admRot := fun ρ p row c leaf fr h => admTD_rot hτ e0 addr ν ρ p row c leaf fr h
    rdCap := fun ρ leaf p row c y h => varReadsL_cap e0 addr ρ leaf p row c y h
    crCap := fun ρ p row c y j i g h => varCarriedL_cap e0 addr ρ p row c y j i g h
    crSlot := carriedPairsL_td I outP
    rdTensor := fun ρ leaf f g y h => varReadsL_tensor ρ leaf f g y h
    crL := fun ρ f g y j i m hi h => varCarriedL_tensorL ρ f g y j i m hi h
    crR := fun ρ f g y j i m h => varCarriedL_tensorR ρ f g y j i m h
    admTensor := fun ρ f g leaf fr h => admTD_tensor hτ ν ρ f g leaf fr h
    empty := he0 }

/-- **The hypotheses of the live steps at the lifts at the typed datum** (as `stepHypsL_td`): with the entering flags
`ent` and the ranks `rr` of the runs, when the tags of the two ends of every ribbon mirror each other and their
entering flags are opposite. -/
theorem liveHypsL_td (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st)
    (hin : ∀ c, inProgram c = wordPerm T.σ (inLettersC X ws c)) (hout : ∀ c, outP c = wordPerm T.σ (outLettersC X ws c))
    (hX : X.letterOf = lo) (hD₀ : D₀.lo = lo) (HL₀ : RunLetters X ws P D₀ segs addr)
    (hact1 : ∀ t, act t 1 = 1)
    (hstart : ∀ lab y, ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab
      (loT (dualLetter y)) : ℕ) = (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab (loT y))
    (he0 : portWordAt ws (e0, false) = []) (ent : ℕ × Bool → List Bool) (rr : ℕ × Bool → ℕ → ℕ)
    (hmirror : TagsMirror P segs ent rr)
    (hflip : ∀ e b, ∀ i < (segs e).length,
      (ent (e, b)).getD ((segs e).length - 1 - i) false = !(ent (e, !b)).getD i false) :
    LiveHypsL T code act inProgram outP X ws P 𝓡 (AdmTD hτ outP ν)
      (fun (lam : H) (q : ℕ × Bool) => (permLift (portPermL outP addr q) lam : H)) segs e0 addr ent rr
      (VarReadsL outP (VarReadTD hτ code)) (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) := by
  have HL := runLettersL_td (T := T) (lo := lo) (tl := tl) (hreaders := hreaders) (outP := outP)
    (DT := tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) hτ pv I.lo_tl hD₀ HL₀
  exact {
    dual := dualLaw_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.dual I.sortDual hstart
    stepDual := stepDual_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv I.mate
    inPerm := hin
    outPerm := hout
    mate := fun x => by rw [hX]; exact I.mate x
    letters := HL
    ports := portLiftsL_td (T := T) (lo := lo) (tl := tl) (hreaders := hreaders) hτ pv hout hD₀ HL₀
    act1 := hact1
    move := rotMoveL_tdV hτ code ν pv I.lo_tl
      (start_tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ I.untyped_lo) hin hout HL
    rdRot := fun ρ leaf p row c y h => varReadsL_rot e0 addr ρ leaf p row c y h
    crRot := fun ρ p row c y j i g h => varCarriedL_of_same (varKinds_rotNode e0 addr p row c)
      (varLiftsL_rotNode outP e0 addr ρ p row c) h
    admRot := fun ρ p row c leaf fr h => admTD_rot hτ e0 addr ν ρ p row c leaf fr h
    rdCap := fun ρ leaf p row c y h => varReadsL_cap e0 addr ρ leaf p row c y h
    crCap := fun ρ p row c y j i g h => varCarriedL_of_same (varKinds_capNode e0 addr p row c)
      (varLiftsL_capNode outP e0 addr ρ p row c) h
    rdTensor := fun ρ leaf f g y h => varReadsL_tensor ρ leaf f g y h
    crL := fun ρ f g y j i m hi h => varCarriedL_of_tensorL ρ f g y j i m hi h
    crR := fun ρ f g y j i m h => varCarriedL_of_tensorR ρ f g y j i m h
    admTensor := fun ρ f g leaf fr h => admTD_tensor hτ ν ρ f g leaf fr h
    empty := he0
    mirror := hmirror
    entFlip := hflip }

end StepsTD

end SymPlGH.Record.Direct
