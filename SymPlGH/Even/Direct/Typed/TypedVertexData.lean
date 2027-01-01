module

public import SymPlGH.Even.Direct.Typed.TypedNodeStrands
public import SymPlGH.Even.Direct.Typed.TypedAnchoring
public import SymPlGH.Even.Direct.BundleStrands

/-!
# The facts of the typed nodes for the anchoring

Lemma 14.34 (every strand `τ` of the expansion (Lemma 14.23) has a chosen start, at
an end or at a cut of a circle, with a variable `x_τ`), Lemma 14.23 (a strand is a path through the nodes with one
start), Lemma 14.34 (the reads at the strand starts); Lemma 13.25.

At ribbon lifts that type the nodes of a drawing, each typed node carries data: its owned sides, links and starts
(`VertexData`). The data are in order at a vertex (`VertexDataOK`) when the typed node satisfies the invariant of the
elimination with them over the typed datum, owns the typed sides of its ports, links the typed pieces of the two old
letters of every passage through it, joins every piece of an owned side off its ports to a start or to a typed port
piece, and has a start at the typed piece of every letter it reads. Data in order at every vertex, with disjoint owned
sides, give the invariant of the elimination at the typed nodes with the joined data, the passages linked, a start for
every label at a typed piece of one of its letters, and the internal pieces joined (`anchoring_of_vertexData`).

A node read through its reads, with turn slots joined to its outputs, has data in order from the strands of the
untyped node with its reads (`vertexDataOK_strands`): the typed sides of its ports, a link between the typed pieces of
every two related letters of its row and a start at every letter joined to a text variable; it reads its strand starts
at letters joined to their reader variables (`readsOf_varJoined`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The data of a typed node**: its owned sides, its links and its starts. -/
abbrev VertexData := List (Bool × ℕ) × List ((Bool × ℕ × ℕ) × (Bool × ℕ × ℕ)) × List (Bool × ℕ × ℕ)

section VertexData

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)
  (r : ℕ × Bool → ℕ × Bool)
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature)
  {d : ℕ} (lawsT : R.Laws) (codeT : R.Perms ↪ Fin d) (XT : CompressedExpansion R.signature) (wsT : WordProgram)
  (letterCupT : ∀ a : Letter, OExpr R.signature [] [XT.letterOf a, XT.letterOf (dualLetter a)])
  (couponOutT : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R)
  (carriesT : Fin R.signature.coupons → Bool) (isStripT : ℕ → Bool) (lenT : ℕ → ℕ)
  (readAt : MacroVertex → ℕ → Prop)

/-- Paths of links of a sublist are paths of links of the list. -/
theorem eqvGen_mem_mono {α : Type} {l l' : List (α × α)} (h : ∀ x ∈ l, x ∈ l') {a b : α}
    (hab : Relation.EqvGen (fun a b => (a, b) ∈ l) a b) : Relation.EqvGen (fun a b => (a, b) ∈ l') a b := by
  induction hab with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (h _ hxy)
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end VertexData

section Strands

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (I : T.CouponImage mat) (ws : WordProgram) (addr : ℕ → ℕ) (r : ℕ × Bool → ℕ × Bool)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {lo' : Letter → Fin R.letters} (hlo : ∀ x l, lo' (tl x l) = T.lo l (lo x))
  (hX : X.letterOf = lo) (hX' : X'.letterOf = lo')
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  {couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R} {isStrip : ℕ → Bool}
  (couponLetters' : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut' k g su).letters = R.signature.output k)
  {carries : Fin R₀.signature.coupons → Bool} {carries' : Fin R.signature.coupons → Bool}
  {tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc} {tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc)}
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature)

end Strands

end SymPlGH.Record.Direct
