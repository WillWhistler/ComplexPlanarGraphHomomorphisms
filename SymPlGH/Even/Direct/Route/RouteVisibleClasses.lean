module

public import SymPlGH.Even.Direct.Route.RouteLoopCaps
public import SymPlGH.Even.Direct.Route.RouteSortFrame
public import SymPlGH.Evaluation.Odd.Record.VisibleTests

/-!
# The visible classes at the route

Lemma 14.36 (the visible classes, their separating tests, and the set of the tuples at which a string carries a
column into a visible class, the set where a test positive exactly on that class, enclosed in the loop of the string,
is positive; the word tables), Section 14 (a selected letter is a total line), Lemma 14.32 (the lines are closed under
the dual), read on the lifted typed datum of the route.

For the route, the untyped datum `C₀` read through the lifted letters of the typed datum `C`, the line letters are
total lines closed under the dual when the Morita lines meet every block at both ends of every line, the dual of a line
is a line, and the letters have positive dimension (`routeTotalLines`; for the datum of the route
`routeTD_exists_moritaLines` gives the two totalities, `routeTD_isLine_dual_of` the dual and `routeTD_dim_pos` the
dimensions). The visible classes of the route are those of the kit of the loop transport of the route
(`routeVisibleClasses`). The class of the image of a block under a selected word is the support of native tests of the
family of the labelled frame (`routeWordClassTest_preserved`, the condition `htest` of `wordTab_preserved`): the
transported separating tests are records of the route, zero or scaled members by `liftRecordMem`.

* `routeTotalLines`: **the line letters of the route are total lines closed under the dual**;
* `routeVisibleClasses`: **the visible classes of the route**;
* `routeWordClassTest_preserved`: **the codes of the positions of a selected word carrying a block reached from the
  reading block into a visible class are preserved** by every Mal'tsev operation preserving the supports of the members
  of the family of the labelled frame on the slot legs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

variable {R : Type} [Fintype R] [DecidableEq R] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames R names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm R) (laws : (C.datum f conj).Laws)
  (A : Equiv.Perm R → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  (M : MoritaLines (C.datum f conj) laws)

/-- **The line letters of the route are total lines closed under the dual** (Section 14 and
Lemma 14.32): when the Morita
lines meet every block at both ends of every line, the dual of a line of the typed datum is a line, and the letters have
positive dimension. The dual letter is `dualAt`, and the typed letter of the dual at the lift after a letter is the dual
of its typed letter (`routeLifted_dual`). -/
theorem routeTotalLines (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hcol : ∀ x, M.isLine x → ∀ i c, ∃ b, 0 < M.mult x i b c)
    (hrow : ∀ x, M.isLine x → ∀ i b, ∃ c, 0 < M.mult x i b c)
    (hdual : ∀ x, M.isLine x → M.isLine ((C.datum f conj).dual x))
    (hdim : ∀ a, 0 < (routeLifted C f conj s).dim a) :
    (routeLifted C f conj s).TotalLines M dualAt where
  col _ _ h := hcol _ h
  row _ _ h := hrow _ h
  slot _ a _ := readerCount_pos_of_dim laws M _ (by rw [(routeLifted C f conj s).dim_lo]; exact hdim a)
  sigma_dual a := routeLifted_σ_mul_dualAt C f conj s mate a
  isLine_dual l a h := by
    rw [← routeLifted_dual C s mate l a]
    exact hdual _ h

/-- **The visible classes of the route** (Lemma 14.36): those of the kit of the loop transport of the
route, for line letters that are total lines closed under the dual. -/
abbrev routeVisibleClasses (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (hA1 : A 1 = 1)
    (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) {dual : Fin (2 * names.length) → Fin (2 * names.length)}
    (hL : (routeLifted C f conj s).TotalLines M dual) : WordClasses (routeLifted C f conj s) M :=
  (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).visibleClasses readers hreaders M hA hT hL

/-- **The class of the image of a block under a selected word is a preserved relation on the codes of the positions**
(Lemma 14.36; the condition `htest` of `wordTab_preserved`): for a word `W` of line letters
read from a block `c` at the lift `l`, `c` reached from the reading block by a selected word `U` of line letters, the
codes of the reader slots of `W` at which the word carries `c` into a visible class of the route are preserved by every
Mal'tsev operation preserving the supports of the members of the family of the labelled frame on the slot legs. -/
theorem routeWordClassTest_preserved {q d : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
    {act : Equiv.Perm R → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (code : (C.datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) {dual : Fin (2 * names.length) → Fin (2 * names.length)}
    (hL : (routeLifted C f conj s).TotalLines M dual) {op : Fin q → Fin q → Fin q → Fin q} (hmal : IsMalTsev op)
    (hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (U W : List (Fin (2 * names.length))) {l : Equiv.Perm R} (hl : leftLift (routeLifted C f conj s).σ U 1 = l)
    (posU : (i : Fin ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).length) →
      Fin ((C.datum f conj).readerCount
        (((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)).get i)))
    (hU : ∀ x ∈ (routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1), M.isLine x)
    {c : Fin M.blocks}
    (hUc : M.leftOf (selectedAt ((routeLifted C f conj s).word U (leftLift (routeLifted C f conj s).σ U 1)) posU)
      M.readingBlock = some c)
    (hW : ∀ x ∈ (routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W l), M.isLine x)
    (cl : Fin (routeVisibleClasses C C₀ f conj s laws A readers hreaders M mate hA1 hf₀ hf hA hT hL).classes) :
    PreservesRelation op (fun t => ∃ pos,
      t = posCode hq ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W l)) pos ∧
      (M.leftOf (selectedAt ((routeLifted C f conj s).word W (leftLift (routeLifted C f conj s).σ W l)) pos) c).bind
        ((routeVisibleClasses C C₀ f conj s laws A readers hreaders M mate hA1 hf₀ hf hA hT hL).classOf
          (leftLift (routeLifted C f conj s).σ W l)) = some cl) := by
  subst hl
  have hr : ∀ a, readers a ≤ d := fun a => by
    rw [← hreaders 1 a]
    exact hrd _
  exact (routeLoopCaps C C₀ f conj s laws A mate hA1 hf₀ hf).wordClassTest_preserved hreaders M code hr hq hA hT hL
    hop (fun v => hmal.1 v v) U W posU hU hUc hW
    (fun D => liftRecordMem C f conj s laws (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) C₀ A act hA mate hf₀ hf
      φ hφ H readers hreaders code hrd _ fun _ => false) cl

end SymPlGH.Record.Direct
