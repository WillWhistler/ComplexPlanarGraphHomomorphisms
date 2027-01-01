module

public import SymPlGH.Evaluation.Odd.Record.TwistMembership
public import SymPlGH.Even.Direct.LabelledRoute
public import SymPlGH.Even.Direct.Route.RouteTextFields

/-!
# The kinds of the variables of the text at the lifts and the support of the labelled record

Theorem 12.10, Lemmas 14.35 and 14.36 and Section 13, read in the labelled frame of Lemmas 14.34 and 14.37.

In the labelled frame a reader label reads the reader of the typed letter of its letter at its lift, so the kind of a
label is its kind at the lifts of the reference tree (`LiftedLetters.liftKindAt`): a slot permutation, or a reader of a
letter of the typed datum, with its kind index (`LabShape.kindIndex`). Its blocks are those of the code legs of the
typed datum (`RecordCodeLegs.kindBlocks`).

* `LiftedLetters.kindBlocks_liftKindAt_tupleRecord`, `LiftedLetters.kindBlocks_liftKindAt_marginal`: at a tuple where
  a record on tuples of the labels, or its marginal, does not vanish, every (selected) label is a block of its kind at
  the lifts, since the codes of the labels at the lifts are codes of their kinds (`LiftedLetters.liftCoding`).
* `labelledKindOf`, `labelledRecord_support`: the kinds of the variables of the text of the route at the lifts, and the
  support condition of the labelled record on them; `labelledKindOfC`, `labelledRecord_supportC` the same for the text
  of the route with the readers at the cuts of its circles (Lemma 14.34).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Evaluation.Summation
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The kind index of a shape**: a reader of a letter its successor, every other shape the slot permutations. -/
def LabShape.kindIndex {n : ℕ} : LabShape n → Fin (n + 1)
  | .reader a => a.succ
  | _ => 0

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]

namespace LiftedLetters

variable (T : LiftedLetters R n H)

/-- **The kind index of a kind at the lifts reads back as the kind**: the kinds at the lifts are slot permutations and
readers. -/
theorem kindShape_kindIndex_liftKinds : ∀ (ρ : H) {u v : List (Fin n)} (e : Expr S u v),
    ∀ x ∈ T.liftKinds ρ e, Expr.kindShape x.kindIndex = x
  | _, _, _, .coupon _ => by simp [liftKinds, LabShape.kindIndex]
  | _, _, _, .id _ => by simp [liftKinds, LabShape.kindIndex]
  | _, _, _, .read _ => by simp [liftKinds, LabShape.kindIndex]
  | ρ, _, _, .comp f g => by
      intro x hx
      simp only [liftKinds, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · rfl
      · exact kindShape_kindIndex_liftKinds ρ f x hx
      · exact kindShape_kindIndex_liftKinds ρ g x hx
  | ρ, _, _, .tensor (v' := v') f g => by
      intro x hx
      simp only [liftKinds, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · rfl
      · exact kindShape_kindIndex_liftKinds (leftLift T.σ v' ρ) f x hx
      · exact kindShape_kindIndex_liftKinds ρ g x hx

/-- **The kind of a label at the lifts of the reference tree**: the kind of its position in the coding of the labels
at the lifts (`liftCoding`). -/
def liftKindAt (ρ : H) (E : Expr S [] []) (j : Fin (Expr.arity E)) : LabShape R.letters :=
  (T.liftKinds ρ E).get (Fin.cast (T.length_liftKinds ρ E).symm j)

/-- The kind shape of the kind index of a lifted kind is the lifted kind. -/
theorem kindShape_kindIndex_liftKindAt (ρ : H) (E : Expr S [] []) (j : Fin (Expr.arity E)) :
    Expr.kindShape (T.liftKindAt ρ E j).kindIndex = T.liftKindAt ρ E j :=
  T.kindShape_kindIndex_liftKinds ρ E _ (List.get_mem _ _)

variable {laws : R.Laws} {q d : ℕ} (CL : RecordCodeLegs R laws q) (code : R.Perms ↪ Fin d) (readers : Fin n → ℕ)
  (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (hr : ∀ a, readers a ≤ d)

include hreaders hr in
/-- **At a nonzero entry of a record on tuples of the labels, every label is a block of its kind at the lifts**
(Theorem 12.10 in the labelled frame): the tuple is the tuple of the codes of a labelling, and the code of a
label at the lifts is a code of its kind. -/
theorem kindBlocks_liftKindAt_tupleRecord (ρ : H) (E : Expr S [] []) (F : Expr.Labels R.Perms readers E → L.K)
    (w : Fin (Expr.arity E) → Fin d) (hw : Expr.tupleRecord code F w ≠ 0) (i : Fin (Expr.arity E)) :
    ∃ t, CL.kindBlocks code (T.liftKindAt ρ E i).kindIndex (w i) = some t := by
  classical
  rw [Expr.tupleRecord_eq_sum code hr] at hw
  obtain ⟨ℓ, hℓ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hw' : Expr.codeTuple code hr E ℓ = w := (Finset.mem_filter.mp hℓ).2
  refine Option.isSome_iff_exists.mp ?_
  change (CL.atomBlock code (Expr.kindShape (T.liftKindAt ρ E i).kindIndex) (w i)).isSome
  rw [T.kindShape_kindIndex_liftKindAt ρ E, ← hw']
  exact (T.liftCoding CL code readers hreaders hr ρ E).isSome ℓ i

include hreaders hr in
/-- **At a nonzero entry of the marginal of a record on tuples of the labels, every selected label is a block of its
kind at the lifts**: the marginal is a sum over the tuples extending the selected labels. -/
theorem kindBlocks_liftKindAt_marginal (ρ : H) (E : Expr S [] []) {m : ℕ} (sel : Fin m ↪ Fin (Expr.arity E))
    (F : Expr.Labels R.Perms readers E → L.K) (z : Fin m → Fin d)
    (hz : marginal sel (Expr.tupleRecord code F) z ≠ 0) (j : Fin m) :
    ∃ t, CL.kindBlocks code (T.liftKindAt ρ E (sel j)).kindIndex (z j) = some t := by
  classical
  unfold marginal at hz
  obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  rw [← (Finset.mem_filter.mp hw).2]
  exact T.kindBlocks_liftKindAt_tupleRecord CL code readers hreaders hr ρ E F w hne (sel j)

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (TD : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf)) {L : ExactFieldPresentation}
  [StarRing L.K] {f : ℂ → L.K} {conj : L.K →+* L.K} (s : Letter → Equiv.Perm V)
  (C : EvenDatumCore K' e names dimOf) (T : ReplayTable L.K) (rail : Letter → Bool)
  (table : ℕ → (u v : Word) → Option (OExpr (C.datum f conj).signature (u.map C.lo) (v.map C.lo)))
  (NT : NodeTables (C.datum f conj).signature)

variable (cutsOf : MacroState → List (ℕ × ℕ))

/-- **The kinds of the variables of the text of the labelled route with the readers at the cuts**
(Lemmas 14.34 and 14.35): the kind of the label of every variable at the lifts of the reference tree of the compiled
expression with the readers at the cuts, from the root lift `1`. -/
def labelledKindOfC (p : MacroState) (j : Fin (C.routeTextArityC f conj T rail table NT cutsOf p)) :
    Fin ((TD.datum f conj).letters + 1) :=
  ((routeLifted TD f conj s).liftKindAt (S := routeSignature C f conj) 1
    (C.routeTerminalC f conj T rail table NT cutsOf p) (C.routeSelectC f conj T rail table NT cutsOf p j)).kindIndex

/-- **The support condition of the labelled record with the readers at the cuts** (Theorem 12.10 and Lemma 14.36): at a
tuple where the lifted record on the variables of the text does not vanish, every label is a block of the kind of its
variable at the lifts, on the code legs of the typed datum. -/
theorem labelledRecord_supportC (laws : (TD.datum f conj).Laws) {q : ℕ}
    (CL : RecordCodeLegs (TD.datum f conj) laws q)
    (Pi : Equiv.Perm V → (TD.datum f conj).Perms → Matrix ((TD.datum f conj).Reg × (TD.datum f conj).Reg)
      ((TD.datum f conj).Reg × (TD.datum f conj).Reg) L.K)
    (readers : Fin (2 * names.length) → ℕ)
    (hreaders : ∀ l a, (TD.datum f conj).readerCount ((routeLifted TD f conj s).lo l a) = readers a)
    {labels : ℕ} (code : (TD.datum f conj).Perms ↪ Fin labels) (hr : ∀ a, readers a ≤ labels) (p : MacroState)
    (z : Fin (C.routeTextArityC f conj T rail table NT cutsOf p) → Fin labels)
    (hz : liftedTextRecord TD s laws C Pi readers hreaders code (C.routeTerminalC f conj T rail table NT cutsOf p)
      (C.routeSelectC f conj T rail table NT cutsOf p) z ≠ 0)
    (j : Fin (C.routeTextArityC f conj T rail table NT cutsOf p)) :
    ∃ t, CL.kindBlocks code (labelledKindOfC TD s C T rail table NT cutsOf p j) (z j) = some t :=
  (routeLifted TD f conj s).kindBlocks_liftKindAt_marginal CL code readers hreaders hr 1
    (C.routeTerminalC f conj T rail table NT cutsOf p) (C.routeSelectC f conj T rail table NT cutsOf p) _ z hz j

end SymPlGH.Record.Direct
