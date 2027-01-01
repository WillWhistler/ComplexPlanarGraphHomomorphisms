module

public import SymPlGH.Evaluation.Odd.Record.ChargedFrame
public import SymPlGH.Evaluation.Odd.Record.CompileBent
public import SymPlGH.Evaluation.Odd.Record.SnakeGenuine

/-!
# The bent record over the charged frame datum

See Section 15.

The degree letters `l(s, d)` are all letters of the charged frame datum and their duality
`l(s, d) ↦ l(s, −d)` is an involution (`Charged.ddual_ddual`); its cups and caps are the genuine
coordinate pairings, so the datum read in an exact field through a section of the complex
embedding satisfies the snake identities, on any resolved frame (`chargedResolvedLift_snake`) and on the resolved
frame of a slot resolution (`chargedLift_snake`). The bent record compilation over the charged frame datum
(`chargedBentRecordCompilation`) therefore takes neither hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.Geometry
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen

namespace Charged

variable (N : ℕ) [NeZero N]

/-- The identification of letters sends the letter of shore `s` and charge `u` to `(s, u)`. -/
theorem letterEquiv_letter (s : Bool) (u : ZMod N) : letterEquiv N (letter N s u) = (s, u) :=
  (letterEquiv N).apply_symm_apply _

/-- The letter of the shore and charge of a letter is the letter. -/
theorem letter_letterEquiv (x : Fin (2 * N)) :
    letter N (letterEquiv N x).1 (letterEquiv N x).2 = x :=
  (letterEquiv N).symm_apply_apply x

/-- **Every charged letter is `l(s, g)`, and the duality is an involution.** -/
theorem dual_dual (x : Fin (2 * N)) : dual N (dual N x) = x := by
  unfold dual
  rw [letterEquiv_letter, neg_neg, letter_letterEquiv]

end Charged

section Lift

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin q))
  (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ) (block : Bool → Fin q → Fin q → ℂ)
  (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)

section Resolved

variable {slots : σ → ℕ} (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
  (h e : Fin k → ℂ) (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The duality of the charged datum on a resolved frame read in `L` is an involution.** -/
theorem chargedResolvedLift_dual_dual (a : Fin (Charged.dLetters N)) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).dual
      (((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).dual a)
      = a :=
  Charged.ddual_ddual N a

/-- **The charged datum on a resolved frame read in `L` through a section of the complex embedding satisfies the
snake identities**: its cups and caps are the genuine coordinate pairings. -/
theorem chargedResolvedLift_snake
    (hf : ∀ z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries,
      L.complexEmbedding (f z) = z) :
    ((chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).lift L f conj).Snake := by
  set C := chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  have read : ∀ (z : ℂ) (t : L.K), z ∈ C.entries → L.complexEmbedding t = z → f z = t :=
    fun z t hz ht => L.complexEmbedding.injective ((hf z hz).trans ht.symm)
  refine RecordDatum.snake_of_genuine _ (fun _ => rfl) (fun a x y => ?_) (fun a y x => ?_)
  · have hm := C.cup_mem a (x, (y, ())) ()
    have hc : C.cup a (x, (y, ())) () =
        @ite _ ((x : Fin q) = (y : Fin q)) (Classical.propDecidable _) 1 0 := rfl
    change f (C.cup a (x, (y, ())) ()) = _
    refine read _ _ hm ?_
    rw [apply_ite L.complexEmbedding, map_one, map_zero, hc]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (congrArg Fin.val h1).symm) h2
    · exact absurd (Fin.ext (congrArg Fin.val h2).symm) h1
    · rfl
  · have hm := C.cap_mem a () (y, (x, ()))
    have hc : C.cap a () (y, (x, ())) =
        @ite _ ((y : Fin q) = (x : Fin q)) (Classical.propDecidable _) 1 0 := rfl
    change f (C.cap a () (y, (x, ()))) = _
    refine read _ _ hm ?_
    rw [apply_ite L.complexEmbedding, map_one, map_zero, hc]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (congrArg Fin.val h1)) h2
    · exact absurd (Fin.ext (congrArg Fin.val h2)) h1
    · rfl

end Resolved

variable (rd : ∀ a, F.Reader (chargedCarrier N V W a) (letterSort a)) (h e : Fin k → ℂ)
  (L : ExactFieldPresentation) (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The duality of the charged frame datum read in `L` is an involution.** -/
theorem chargedLift_dual_dual (a : Fin (Charged.dLetters N)) :
    ((chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).lift L f conj).dual
      (((chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).lift L f conj).dual a)
      = a :=
  Charged.ddual_ddual N a

/-- **The charged frame datum read in `L` through a section of the complex embedding satisfies
the snake identities** (the datum on the resolved frame of `R`, `chargedResolvedLift_snake`). -/
theorem chargedLift_snake
    (hf : ∀ z ∈ (chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).entries,
      L.complexEmbedding (f z) = z) :
    ((chargedFrameDatum N Pr Res R V W fields block invRoot seed letterSort rd h e).lift L f conj).Snake :=
  chargedResolvedLift_snake N Pr Res fields block invRoot seed letterSort R.resolvedFrame
    ((chargedCLetters N V W).resolvedLetters R)
    (fun a i => openedActionReader R (2 * N) (fun _ => q) (chargedCarrier N V W) a (rd a) i) h e L f conj hf

end Lift

section Record

variable {L : ExactFieldPresentation} {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P} {D : FramedProductData P Rp}
  {period : ℕ} [NeZero period] (ι : D.presentation.field.K →ₐ[ℚ] L.K)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) (V W : ℕ → F.Carrier (Fin qP))
  (fields : ∀ s, Fin (shoreFields (recordPresentation D ι) s).length → Fin qP → ℂ)
  (block : Bool → Fin qP → Fin qP → ℂ) (invRoot : ℂ) (seed : Bool → Fin qP → ℂ)
  (letterSort : Fin (2 * period) → σ)
  (rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)) (h e : Fin k → ℂ)

/-- The charged frame datum of the record, read in `L` through `f`. -/
abbrev chargedRecordDatum (f : ℂ → L.K) (conj : L.K →+* L.K) : RecordDatum L :=
  (chargedFrameDatum period (recordPresentation D ι) (recordPalette D period ι) R V W fields block
    invRoot seed letterSort rd h e).lift L f conj

end Record

end SymPlGH.Evaluation.Odd.Record
