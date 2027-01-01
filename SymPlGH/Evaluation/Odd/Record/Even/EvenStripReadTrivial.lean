module

public import SymPlGH.Evaluation.Odd.Record.LiftedStripRead
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# Word subdivisions read at their far and dual words, over the datum

Lemma 14.37 (a word subdivision, a node of the third kind, has the child `t : Q → Y`, a bent disk
whose old legs are read at their positions).

Over the datum the statements of the lifts hold at the trivial lifts (`R.trivialLetters`): the value of a node in typed
coordinates is its value at the unit after `α_h ⊗ I`, read along the words themselves (`typedVal_trivial`), so its
probe rows are the probe rows of the datum (`prow_eq_mrow_trivial`); the labels of the nested subdivision at the lifts
are the labels `nestLab` of the datum when the gates have the top label `1` (`nestLab_eq_nestLabL`). So the probe row of
a read word subdivision at an output selected word read from an input selected word is that of the nested subdivision
(`prow_readStrip_eq_nest_of_sel`, the case of the trivial lifts of `LiftedLetters.mrow_readStrip_eq_nest_of_sel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (castTarget readsOn)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L}

open RecordDatum

/-! ## The values in typed coordinates at the trivial lifts -/

/-- At the trivial lifts the coordinates of a typed word are those of the word. -/
theorem wordEquiv_trivial_heq : ∀ (u : List (Fin R.letters)) (l : Unit)
    (x : WordIdx R.letterDim (R.trivialLetters.word u l)), HEq (R.trivialLetters.wordEquiv u l x) x
  | [], _, _ => HEq.rfl
  | a :: u, l, ⟨i, x⟩ => by
      have ih := wordEquiv_trivial_heq u (R.trivialLetters.σ a * l) x
      change HEq ((i : Fin (R.letterDim a)), R.trivialLetters.wordEquiv u (R.trivialLetters.σ a * l) x) (i, x)
      have hp : ∀ {β β' : Type} {b : β} {b' : β'}, HEq b b' → HEq ((i : Fin (R.letterDim a)), b) (i, b') := by
        intro β β' b b' hb
        cases hb
        rfl
      exact hp ih

/-- At the trivial lifts the coordinates of a typed word are those of the word, read along `word u l = u`. -/
theorem wordEquiv_trivial (u : List (Fin R.letters)) (l : Unit) (x : WordIdx R.letterDim (R.trivialLetters.word u l)) :
    R.trivialLetters.wordEquiv u l x = cast (congrArg (WordIdx R.letterDim) (R.trivialLetters_word u l)) x :=
  eq_of_heq ((wordEquiv_trivial_heq u l x).trans (cast_heq _ x).symm)

variable (laws : R.Laws) {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize)

/-- **At the trivial lifts a value in typed coordinates is the value at the unit after `α_h ⊗ I`**, read on the words
themselves. -/
theorem typedVal_trivial {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) :
    R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1) R.readerCount RecordDatum.trivialLetters_readerCount
        () () e ℓ h () =
      MultLines.castWords (R.trivialLetters_word u ()).symm
        (R.trivialLetters_word v (leftLift R.trivialLetters.σ v ())).symm
        (R.unitOf laws e ℓ * (R.slotAction h ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) := by
  have e₁ : R.trivialLetters.wordEquiv v (leftLift R.trivialLetters.σ v ()) =
      Equiv.cast (congrArg (WordIdx R.letterDim) (R.trivialLetters_word v (leftLift R.trivialLetters.σ v ()))) :=
    Equiv.ext (wordEquiv_trivial v _)
  have e₂ : R.trivialLetters.wordEquiv u () =
      Equiv.cast (congrArg (WordIdx R.letterDim) (R.trivialLetters_word u ())) :=
    Equiv.ext (wordEquiv_trivial u ())
  unfold LiftedLetters.typedVal MultLines.castWords
  rw [Matrix.mul_one, ← R.unitOf_eq_unitL_trivial laws e ℓ, e₁, e₂]

/-- **At the trivial lifts the probe rows in typed coordinates are the probe rows of the datum.** -/
theorem prow_eq_mrow_trivial {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) (h : R.Perms) (sv : SelWord R) (ev : sv.letters = v)
    (ev' : sv.letters = R.trivialLetters.word v (leftLift R.trivialLetters.σ v ())) (c : Fin M.blocks) :
    ML.prow e ℓ h sv ev c =
      ML.mrow (R.trivialLetters.typedVal laws R.signatureMat (fun _ => 1) R.readerCount
        trivialLetters_readerCount () () e ℓ h ()) sv ev' c := by
  rw [typedVal_trivial laws e ℓ h, ML.mrow_castWords, ML.prow_eq_mrow]

/-! ## The labels of the nested subdivision over the datum -/

variable (far dualL : Fin R.letters → Fin R.letters)
  (nextPort : Fin R.letters → List (Fin R.letters) → List (Fin R.letters))
  (gate : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)),
    Expr R.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (gl : ∀ a Q, Expr.Labels R.Perms R.readerCount (gate a Q))

/-- **The labels of the nested subdivision of the datum are those of the lifts** when the fixed labels of the gates
have the top label `1`. -/
theorem nestLab_eq_nestLabL (hgl1 : ∀ a Q, R.topLabel (gate a Q) (gl a Q) = 1) :
    ∀ (W Q : List (Fin R.letters)) {Y : List (Fin R.letters)} (C : Expr R.signature (innerPort nextPort W Q) Y)
      (ℓC : Expr.Labels R.Perms R.readerCount C),
      nestLab far dualL nextPort gate gl W Q C ℓC = nestLabL far dualL nextPort gate gl W Q C ℓC
  | [], _, _, _, _ => rfl
  | a :: W, Q, _, C, ℓC => by
      have ih := nestLab_eq_nestLabL hgl1 W (nextPort a Q) C ℓC
      have ht : R.topLabel (nestStrip far dualL nextPort gate W (nextPort a Q) C)
          (nestLab far dualL nextPort gate gl W (nextPort a Q) C ℓC) = Expr.top C ℓC :=
        (R.topLabel_eq_top _ _).trans
          ((congrArg (Expr.top (nestStrip far dualL nextPort gate W (nextPort a Q) C)) ih).trans
            (top_nestLabL far dualL nextPort gate gl W (nextPort a Q) C ℓC))
      have ht' : Expr.top (nestStrip far dualL nextPort gate W (nextPort a Q) C)
          (nestLabL far dualL nextPort gate gl W (nextPort a Q) C ℓC) = Expr.top C ℓC :=
        top_nestLabL far dualL nextPort gate gl W (nextPort a Q) C ℓC
      exact Prod.ext ((congrArg (· * R.topLabel (gate a Q) (gl a Q)) ht).trans
          ((congrArg (Expr.top C ℓC * ·) (hgl1 a Q)).trans (mul_one _)))
        (Prod.ext rfl (Prod.ext (ht.trans ht'.symm) (Prod.ext rfl (Prod.ext (ht.trans ht'.symm) (Prod.ext ih rfl)))))

/-! ## The read word subdivision over the datum -/

variable (GT : ∀ (a : Fin R.letters) (Q : List (Fin R.letters)), R.OMap Q ([far a] ++ (nextPort a Q ++ [dualL a])))

end SymPlGH.Evaluation.Odd.Record
