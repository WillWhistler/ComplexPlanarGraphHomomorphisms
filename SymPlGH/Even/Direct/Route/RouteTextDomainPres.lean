module

public import SymPlGH.Even.Direct.Route.RouteLiftedU
public import SymPlGH.Even.Direct.Route.RouteFrameAll
public import SymPlGH.Even.Direct.Route.RouteTextLayout

/-!
# The domain of the text of the route is preserved

Lemma 14.36 (the domain `Z_*` has a witness set for every operation in use; the pullbacks to `Z_*` are preserved) and
Lemma 14.34, read in the labelled frame of Lemmas 14.24 and 14.35: the permitted lists and their action graphs are
supports of positive tests at each input sort `c`, and a position computed from a start by successive lists or inverse
lists is a homomorphism on `Z`.

For the route, the untyped datum `C₀` read through the lifted letters of the typed datum `C` on the letters of `C₀`
(`routeLiftedU`), the domain of a text of `C₀` on the frame of all sorts, its occurrences permitted and twisted as the
coupons of the expansion at the classes of their nodes (`occPermitted`, `occTwist`) and its readers at the slots of the
sorts of their letters, is preserved by every Mal'tsev operation preserving the supports of the members of the family
of the labelled frame, when every sort is read by a read letter at some lift: such an operation is a slot operation of
the frame of all sorts (`routeSortFrame_twistOperation_all`), it preserves the slot blocks of the permitted lists
(`routePermitted_preserved`), their action graphs at every sort (`routeActionGraph_preserved_all`) and the slots of
every sort (`routeReadSorts_preserved_all`), which are the hypotheses of `LiftedLetters.textDomain_preserved`.

* `routeTextDomain_preserved`: **the domain of a text of the route is preserved**;
* `routeTD_textDomain_preserved`: the same at the typed datum of the route, with the old letters as the read letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Summation SymPlGH.Problem.CaiChen
open PlanarCounting.Statement (ExactFieldPresentation)

attribute [local instance] Classical.propDecidable

section Core

variable {V : Type} [Fintype V] [DecidableEq V] {K' : Type} [Field K'] {e : K' →+* ℂ} {names : List ℕ}
  {dimOf : ℕ → ℕ} (C : EvenDatumCore K' e (typedNames V names) (typedDimOf dimOf))
  (C₀ : EvenDatumCore K' e names dimOf) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
  (s : Letter → Equiv.Perm V) (laws : (C.datum f conj).Laws)
  (A : Equiv.Perm V → Matrix (C.datum f conj).Reg (C.datum f conj).Reg L.K)
  (readers : Fin (2 * names.length) → ℕ)
  (hreaders : ∀ l a, (C.datum f conj).readerCount ((routeLifted C f conj s).lo l a) = readers a)
  (M : MoritaLines (C.datum f conj) laws)

/-- **The domain of a text of the route is preserved** (Lemmas 14.35 and 14.36): with the
hypotheses of `routeSortFrame_closed_all` (the twists satisfying the twist laws and twisting the letters, the typed
datum carrying the typed coupons of the untyped datum, reader counts below the code size, a twist `τ` of the global
slots, the readers of the read letters with lines ending at every block, every sort read by a read letter at some
lift), every Mal'tsev operation preserving the supports of the members of the family of the labelled frame on the slot
legs preserves the domain of every text of the untyped datum on the frame of all sorts: its occurrence blocks slot
blocks of the permitted lists of their coupons at the classes of their nodes, twisted by the twists of the coupons
there, its reader legs slots of the sorts of their letters, for any sort maps `π` of the twists and any word program.
-/
theorem routeTextDomain_preserved (laws₀ : (C₀.datum f conj).Laws) {q d : ℕ} (hq : (C.datum f conj).slotWidth ≤ q)
    {act : Equiv.Perm V → (C.datum f conj).Perms → (C.datum f conj).Perms} (hA : TwistLaws (C.datum f conj) A act)
    (hT : TwistsLetters A (routeLifted C f conj s) laws) (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hA1 : A 1 = 1) (hf₀ : ∀ z ∈ C₀.complexData.entries, L.complexEmbedding (f z) = z)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z) (φ : K' →+* L.K)
    (hφ : ∀ x, L.complexEmbedding (φ x) = e x) (H : TypedCouponsOf C s C₀) (code : (C.datum f conj).Perms ↪ Fin d)
    (hrd : ∀ b, (C.datum f conj).readerCount b ≤ d) (hdim : ∀ a, 0 < (routeLifted C f conj s).dim a)
    {τ : Equiv.Perm V → Equiv.Perm (Σ x, Fin ((C.datum f conj).slots x))}
    (hτ : SlotTwist (routeLifted C f conj s) A act readers hreaders τ) {op : Fin q → Fin q → Fin q → Fin q}
    (hmal : SymPlGH.IsMalTsev op)
    (hop : ∀ m (F : (Fin m → Fin q) → L.K),
      F ∈ (twPlanarFamily (RecordCodeLegs.ofSlots (C.datum f conj) hq laws) A act).functions m →
        PreservesRelation op (fun a => F a ≠ 0))
    (readL : Fin (2 * names.length) → Prop)
    (hTotal : ∀ l a, readL a → ∀ (i : Fin (readers a)) (c : Fin M.blocks),
      ∃ b, 0 < M.mult ((routeLifted C f conj s).lo l a) (Fin.cast (hreaders l a).symm i) b c)
    (hread : ∀ x, ∃ l a, readL a ∧ (C.datum f conj).letterSort ((routeLifted C f conj s).lo l a) = x)
    (X : CompressedExpansion (C₀.datum f conj).signature) (ws : WordProgram)
    (outP : CExpr (C₀.datum f conj).signature → Equiv.Perm V) {c : CExpr (C₀.datum f conj).signature}
    {e₀ : OExpr (C₀.datum f conj).signature [] []} {ps : List ℕ}
    (hE : CExpr.expandVars X ws c = some (⟨[], [], e₀⟩, ps))
    (π : Fin (Fintype.card ((routeLiftedU C f conj s C₀).OccVar e₀ (CExpr.selectOf X ws hE))) →
      Equiv.Perm (C.datum f conj).sorts)
    (hτπ : ∀ g x, (τ (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M g) x).1 = π g x.1)
    (hπ : ∀ g t, π g t ∈ (Finset.univ : Finset (C.datum f conj).sorts) ↔
      t ∈ (Finset.univ : Finset (C.datum f conj).sorts))
    (words : List GroupWordNode) :
    PreservesRelation op ((routeLiftedU C f conj s C₀).TextDomain laws hq e₀ (CExpr.selectOf X ws hE) Finset.univ τ
      (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ
      (occPermitted (routeLiftedU C f conj s C₀) X ws outP hE M (routeMat C₀ f conj) A readers hreaders)
      (fun _ => Finset.mem_univ _) words) := by
  refine LiftedLetters.textDomain_preserved (routeLiftedU C f conj s C₀) laws hq e₀ (CExpr.selectOf X ws hE)
    Finset.univ τ (occTwist (routeLiftedU C f conj s C₀) X ws outP hE M) π hτπ hπ
    (occPermitted (routeLiftedU C f conj s C₀) X ws outP hE M (routeMat C₀ f conj) A readers hreaders)
    (fun _ => Finset.mem_univ _) words
    (routeSortFrame_twistOperation_all C C₀ f conj s laws A readers hreaders M hq hA hT mate hA1 hf₀ hf φ hφ H code
      hrd hdim hmal hop readL hTotal hread) (fun g => ?_) (fun g t _ => ?_) (fun r => ?_)
  · exact routePermitted_preserved C C₀ f conj s laws A readers hreaders M laws₀ hq hA hT mate hA1 hf₀ hf φ hφ H code
      hrd hop (occCoupon (routeLiftedU C f conj s C₀) X ws outP hE g)
      ((routeLiftedU C f conj s C₀).nodeClassAt M e₀
        (CExpr.selectOf X ws hE ((routeLiftedU C f conj s C₀).occIdx e₀ (CExpr.selectOf X ws hE) g) : ℕ))
  · exact routeActionGraph_preserved_all C C₀ f conj s laws A readers hreaders M laws₀ hq hA hT mate hA1 hf₀ hf φ hφ H
      code hrd hdim hτ hop readL hTotal hread (occCoupon (routeLiftedU C f conj s C₀) X ws outP hE g)
      ((routeLiftedU C f conj s C₀).nodeClassAt M e₀
        (CExpr.selectOf X ws hE ((routeLiftedU C f conj s C₀).occIdx e₀ (CExpr.selectOf X ws hE) g) : ℕ)) t
  · exact routeReadSorts_preserved_all C C₀ f conj s laws A readers hreaders M hq hA hT mate hA1 hf₀ hf φ hφ H code
      hrd hdim hop readL hTotal hread _

end Core

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle

end Route

end SymPlGH.Record.Direct
