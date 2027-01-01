module

public import SymPlGH.Even.Direct.Typed.TypedLetterSquare
public import SymPlGH.Even.Direct.Route.RouteRailSel
public import SymPlGH.Even.Direct.Route.RouteTypedClosure
public import SymPlGH.Even.Direct.Typed.TypedReaderDiag
public import SymPlGH.Even.Direct.Route.RouteTypedDatum
/-!
# The passages of the dual rails through the typed letters of the route carry the readers

Lemma 14.24 (the primary actions: at an `A` gate the reader square is that of the grade-zero product
at `a, a, b`. At a `B` gate it is the restriction to `θ(D)` of the cable identity for evaluation
(Section 13); on `M` the action
is right multiplication by `Q_s`, whose squares for physical strands come from Section 14; the gate equations and the
reader squares give equality of the two selections at a gate (Section 13)), Section 14 and Lemma 14.24 (the reader
squares are applied at each travelling argument, bent for the reverse orientation).

The **reader square of a key at the gate of a strand** (`RouteKeyGateSquare`): the reader of an orientation of the
labelled name of a key, read at its local code, has the square at the gate of the strand `s`, with the strand blocks
of the letter of the key in the table and the passage of the reading code through the dual rail read in the table.

From the reader squares of the keys, the passage of the dual rail of every shore through every letter of the route at
every right lift carries the code reader of the letter to the code reader passed through the rail
(`routeTD_rail_letterCode_of_keySquares`): at an old letter by `typedDatum_letterCode_of_squares`, the dual rail at the
left lift `l` passing the global sort `c` at the local code `l c` (the rail reads the strand with permutation one,
`railNameIdentified_both`) and the matrix of the passage having the strand blocks of the letter (the table reads the
passage of the dual rail from the right by the mates, `rotRailEntry`); off the old letters the passage vanishes
(`routeRot_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle
open scoped Matrix

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping)

/-- **The reader square of a key at the gate of a strand** (Lemma 14.24): the reader of the orientation
`o` of the labelled name of the key `k`, read at its local code, has the square at the gate of the strand `s`: the
strand blocks of the letter `(k, o)` in the table, and the passage of the reading code through the dual rail of `s`
read in the table. -/
def RouteKeyGateSquare (k : EntranceTableKey D period phasePeriod DL DR) (o s : Bool) : Prop :=
  match o with
  | false => ReaderSquareAt (routeKeyLabelledName X k).reader q q
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, true))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, false) i m a' a))
  | true => ReaderSquareAt (routeKeyLabelledName X k).readerDual q q
      (fun t => (routeLetters X).railTab s t ((routeTable X R).L.strand s, true))
      (fun c j => (routeLetters X).Ts.eZ c j)
      (fun i m a' a => (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass s (tableLetterIndex D DL DR k, true) i m a' a))

/-- The entries of the passage of the dual rail through an old letter at a lift are the strand blocks of the letter
(the table reads the passage of the dual rail from the right by the mates). -/
theorem routeRailSwap_entry (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hold : (canonLetter (routeKeyData X R).names z).1 ∈ (routeLetters X).oldLetters)
    (m : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, true) (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names
        z ρ)))))
    (a' a'' : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      (canonLetter (routeKeyData X R).names z) (railLineLift (tablePerm D DL DR C X.fixed X.finite)
        (routeKeyData X R).names z ρ)))))
    (i : Fin ((routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, true) ρ)))) :
    ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
      ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) (m, (a', ())) (a'', (i, ())) =
      (routeLetters X).K.complexEmbedding
        ((routeLetters X).pass sh (canonLetter (routeKeyData X R).names z) i m a' a'') := by
  have fit := (routeTableInputs X).replayTable_fit (route_fd X) R
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  simp only [railSwapMatrix, Matrix.map_apply, Matrix.of_apply, idxList]
  rw [← hcz, routeRotTable X R sh _ hzn]
  unfold rotRailEntry
  rw [fit.pass]
  exact congrArg (routeLetters X).K.complexEmbedding
    ((routeLetters X).mate sh (canonLetter (routeKeyData X R).names z) hold m i a'' a')

/-- The passage of the dual rail through a letter off the old letters vanishes. -/
theorem routeRailSwap_zero (sh : Bool) (z : Letter) (ρ : Equiv.Perm (ClassVariant D DL DR C))
    (hold : (canonLetter (routeKeyData X R).names z).1 ∉ (routeLetters X).oldLetters) :
    (railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
      ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding = 0 := by
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  have hcz : routeRotIdx X R sh (canonLetter (routeKeyData X R).names z) = routeRotIdx X R sh z := by
    unfold routeRotIdx
    congr 2
    exact canonLetter_idem (routeNames_pos X R) z
  ext o i
  simp only [railSwapMatrix, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
  rw [← hcz, routeRot_zero X R sh _ hzn hold, map_zero]

/-- **The passages of the dual rails carry the readers of the letters, from the reader squares of the keys**
(Section 13 and Lemma 14.24): if the reader of every orientation of the labelled name of every key has
the square at the gate of every strand, the passage of the dual rail of every shore through every letter at every
right lift carries the code reader of the letter to the code reader passed through the rail. -/
theorem routeTD_rail_letterCode_of_keySquares (hkey : ∀ k o s, RouteKeyGateSquare X R k o s) (sh : Bool) (z : Letter)
    (ρ : Equiv.Perm (ClassVariant D DL DR C)) :
    (routeTD X R).LetterCode
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) (canonLetter (routeKeyData X R).names z)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true) ρ))
      ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite) ((routeTable X R).L.strand sh, true)
        (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ)))
      ((railSwapMatrix (routeTD X R) (routeDatumAt X R) (tablePerm D DL DR C X.fixed X.finite) (routeRotIdx X R sh)
        ((routeTable X R).L.strand sh, true) z ρ).map (routeLetters X).K.complexEmbedding) := by
  have hzn : (canonLetter (routeKeyData X R).names z).1 ∈ (routeKeyData X R).names :=
    canonName_mem (routeNames_pos X R) z.1
  obtain ⟨hAn, hAold⟩ := routeStrand_names X R sh
  by_cases hold : (canonLetter (routeKeyData X R).names z).1 ∈ (routeLetters X).oldLetters
  case neg =>
    intro x'
    rw [routeRailSwap_zero X R sh z ρ hold, Matrix.zero_mul, Matrix.mul_zero]
  have hσr : ∀ w, tablePerm D DL DR C X.fixed X.finite ((routeTable X R).L.strand sh, false) w = w := fun w => by
    rw [tablePerm_of_not_old X hAold false]
    rfl
  have hR := routeLabelledName_railIdentified X R _ hAn sh (Or.inl rfl)
  have hdimR : ∀ μ, (routeTD X R).dim ((routeTD X R).lo (typedLetter (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, true) μ)) = q := fun μ =>
    (typedDatum_dim_typedLetter (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
      (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
      (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
      (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
      (routeLabelled_readerDual_algebraic X R)
      (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
      (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (fun c => typedCouponTable (routeDatumAt X R).couponTable
        (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
      (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite)
      ((routeTable X R).L.strand sh, true) hAn μ).trans ((routeTable X R).dim_strand sh)
  have hold' : (canonLetter (routeKeyData X R).names z).1 ∈ (routeTable X R).oldLetters := hold
  have hk := (routeLetters X).index_keyOf hold
  have hrn : routeLabelledName X R _ hzn = (routeKeyLabelledName X ((routeLetters X).keyOf
      (canonLetter (routeKeyData X R).names z).1)).cast (routeName_dim_key X R hold')
      ((tablePerm_index_routeKey X _).symm.trans
        (congrArg (fun m => tablePerm D DL DR C X.fixed X.finite (m, false)) ((routeLetters X).index_keyOf hold)))
      (routeNameSort_old X hold').symm := by
    unfold routeLabelledName
    rw [dite_eq_left hold']
  have hkz := hkey ((routeLetters X).keyOf (canonLetter (routeKeyData X R).names z).1)
    (canonLetter (routeKeyData X R).names z).2 sh
  have hy : canonLetter (routeKeyData X R).names z =
      (tableLetterIndex D DL DR ((routeLetters X).keyOf (canonLetter (routeKeyData X R).names z).1),
        (canonLetter (routeKeyData X R).names z).2) := Prod.ext hk.symm rfl
  refine typedDatum_letterCode_of_squares (fun n => tablePerm D DL DR C X.fixed X.finite (n, false))
    (routeNameSort X) (routeLabelledName X R) (routeNames_pos X R) (routeSort X) (routeResolution X)
    (routeSort_full X) (routeFamily_cross_algebraic X) (routeResolution_algebraic X)
    (routeLabelled_carrier_algebraic X R) (routeLabelled_reader_algebraic X R)
    (routeLabelled_readerDual_algebraic X R)
    (Fintype.card (TypedCoupon (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names))
    (fun c => typedCouponWords (tablePerm D DL DR C X.fixed X.finite) (routeDatumAt X R).couponWords
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (fun c => typedCouponTable (routeDatumAt X R).couponTable
      (typedCouponNumbering (ClassVariant D DL DR C) (routeDatumAt X R).coupons (routeKeyData X R).names c))
    (routeDatumAt X R).table_algebraic (routeActualsAt X) (tablePerm D DL DR C X.fixed X.finite) (fun _ => rfl)
    (tablePerm_dual D DL DR C X.fixed X.finite) (· = (routeTable X R).L.strand sh) ((routeLetters X).railTab sh)
    (fun c j => (routeLetters X).Ts.eZ c j)
    (fun n hn hnr => by
      subst hnr
      exact (routeLetters X).railNameIdentified_both X.ex X.opposite X.fixes X.probes X.M X.edge X.left X.right
        X.conjK X.keep X.finite sh (routeLabelledName X R _ hn) hσr hR _)
    ((routeTable X R).L.strand sh) hAn rfl (canonLetter (routeKeyData X R).names z) hzn
    (railLineLift (tablePerm D DL DR C X.fixed X.finite) (routeKeyData X R).names z ρ) ρ _
    (fun i m a' a => (routeLetters X).K.complexEmbedding ((routeLetters X).pass sh
      (tableLetterIndex D DL DR ((routeLetters X).keyOf (canonLetter (routeKeyData X R).names z).1),
        (canonLetter (routeKeyData X R).names z).2) i m a' a))
    (fun m a' a'' i => (routeRailSwap_entry X R sh z ρ hold m a' a'' i).trans
      (congrArg (fun y => (routeLetters X).K.complexEmbedding ((routeLetters X).pass sh y i m a' a'')) hy))
    (fun ho => ?_) (fun ho => ?_)
  · rw [hrn]
    refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).1
      (readerSquareAt_congr_dims (hdimR _) (hdimR _) ?_)
    revert hkz
    rw [ho]
    exact id
  · rw [hrn]
    refine ((routeKeyLabelledName X _).readerSquareAt_cast _ _ _ _ _ _ _ _).2
      (readerSquareAt_congr_dims (hdimR _) (hdimR _) ?_)
    revert hkz
    rw [ho]
    exact id

end SymPlGH.Record.Direct
