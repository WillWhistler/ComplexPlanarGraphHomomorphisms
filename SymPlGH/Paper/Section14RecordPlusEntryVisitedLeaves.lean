module

public import SymPlGH.Paper.Section14RecordPlusEntryStrandInputs
public import SymPlGH.Paper.Section14RecordPlusEntryTablesLines
public import SymPlGH.Paper.Section14RecordPlusExpand
public import SymPlGH.Even.Direct.RouteWalk.RouteWalkRoute
public import SymPlGH.Even.Direct.Even.EvenRouteTableNatural

/-!
# The leaves reached by the walk of an entry of `D⁺` (Section 14.10)

The walk of an entry descends through every composite that is neither an island core nor an occurrence read at its
output by one reader layer, and through every tensor product. At the expansion `D⁺` (Section 14.10):

* the colour letters are lines at no lift (`plusML_not_line_colour`): their names are the strands, which are not old
  letters;
* a leaf reached by the walk whose port word holds a letter that is a line at no lift contradicts the root data of the
  entry (`false_of_visited_identity`); the expansion of a detached tree reaches the identity of the dual colour of its
  side (`routeWalkNode_detached_colour`);
* a local tensor with its legs (`PlusCatalogue.wrapOcc`) is never an occurrence read at its output, so the walk reaches
  its coupon (`routeWalkNode_wrapOcc_occ`), every occurrence the walk reaches must carry positions
  (`carries_of_occReadOI_wrapOcc`), and the root data then ask the coupon itself to keep the selected parts and to have
  output letters that are lines at every lift (`keeps_of_visited_occ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner

section Generic

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool)

/-- No composite whose second arm is a composite is an occurrence read at its output. -/
theorem occReadNode_comp (f g h : CExpr S) : occReadNode carries f (.comp g h) = false := by
  cases f <;> rfl

/-- No composite whose second arm is a tensor product is an occurrence read at its output. -/
theorem occReadNode_tensor (f g h : CExpr S) : occReadNode carries f (.tensor g h) = false := by
  cases f <;> rfl

/-- **The walk reaches the first identity of the second arm** of a composite `incl ; ((1_p ⊗ V) ; W)`, when neither
composite is an island core (the shape of the expansion of a detached tree). -/
theorem routeWalkNode_detached_colour {c incl V W : CExpr S} {p : ℕ × Bool}
    (hi₁ : island (.comp incl (.comp (.tensor (.identity p) V) W)) = false)
    (hi₂ : island (.comp (.tensor (.identity p) V) W) = false)
    (h : RouteWalkNode carries island c (.comp incl (.comp (.tensor (.identity p) V) W))) :
    RouteWalkNode carries island c (.identity p) := by
  have h₁ := RouteWalkNode.compR h (by rw [hi₁, occReadNode_comp]; rfl)
  have h₂ := RouteWalkNode.compL h₁ (by rw [hi₂]; cases V <;> rfl)
  exact RouteWalkNode.tensorL h₂

/-- **A leaf reached by the walk whose source word holds a letter off the line test contradicts the root data of an
entry**, in the form of their visit clause `hvis`: the identity of a port reached by the walk. -/
theorem false_of_visited_identity (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S)
    (Keep : (Σ u v, OExpr S u v) → Prop) (Line : Fin n → Prop)
    (hvis : ∀ g, RouteWalkNode carries island c g → IsEvalLeaf carries island g →
      ∀ {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
        (CExpr.OccReadOI carries island g → Keep E) ∧ (∀ a ∈ E.1, Line a) ∧ ∀ a ∈ E.2.1, Line a)
    {p : ℕ × Bool} (hp : RouteWalkNode carries island c (.identity p)) {a : Fin n}
    (ha : a ∈ (portWordAt ws p).map X.letterOf) (hn : ¬ Line a) : False :=
  hn ((hvis _ hp trivial rfl).2.1 a ha)

/-- **At an occurrence reached by the walk the root data ask the coupon to keep its selected parts**, when it carries
positions, **and its output letters to be lines.** -/
theorem keeps_of_visited_occ (X : CompressedExpansion S) (ws : WordProgram) (c : CExpr S)
    (Keep : (Σ u v, OExpr S u v) → Prop) (Line : Fin n → Prop)
    (hvis : ∀ g, RouteWalkNode carries island c g → IsEvalLeaf carries island g →
      ∀ {E : Σ u v, OExpr S u v} {qs : List ℕ}, CExpr.expandVars X ws g = some (E, qs) →
        (CExpr.OccReadOI carries island g → Keep E) ∧ (∀ a ∈ E.1, Line a) ∧ ∀ a ∈ E.2.1, Line a)
    {k : Fin S.coupons} (hk : RouteWalkNode carries island c (.occ k)) :
    (carries k = true → Keep ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon k⟩) ∧
      (∀ a ∈ S.input k, Line a) ∧ ∀ a ∈ S.output k, Line a := by
  obtain ⟨h₁, h₂, h₃⟩ := hvis _ hk trivial rfl
  exact ⟨h₁, h₂, h₃⟩

end Generic

section Catalogue

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- **The walk reaches the coupon of a local tensor with its legs** (`PlusCatalogue.wrapOcc`), when its two composites
are not island cores: the legs of a local tensor are never one reader layer. -/
theorem routeWalkNode_wrapOcc_occ (carries : Fin P.R.signature.coupons → Bool)
    (island : CExpr P.R.signature → Bool) {c : CExpr P.R.signature} (lg : ℕ → Letter → CExpr P.R.signature)
    (k : Fin P.R.signature.coupons) (u v : Word)
    (hi₁ : island (Cat.wrapOcc ws lg k u v) = false)
    (hi₂ : island (.comp (.occ k) (Cat.readsAt ws lg u.length v)) = false)
    (h : RouteWalkNode carries island c (Cat.wrapOcc ws lg k u v)) :
    RouteWalkNode carries island c (.occ k) := by
  have h₁ := RouteWalkNode.compR h (by
    show (island (Cat.wrapOcc ws lg k u v) || occReadNode carries _ _) = false
    rw [hi₁, occReadNode_comp]; rfl)
  refine RouteWalkNode.compL h₁ ?_
  rw [hi₂]
  cases v <;> rfl

/-- **An occurrence of a local tensor with its legs read by blocks carries positions**: its legs are never
one reader layer, so outside an island core the test `CExpr.OccReadOI` asks the occurrence itself to carry. -/
theorem carries_of_occReadOI_wrapOcc (carries : Fin P.R.signature.coupons → Bool)
    (island : CExpr P.R.signature → Bool) (lg : ℕ → Letter → CExpr P.R.signature)
    (k : Fin P.R.signature.coupons) (u v : Word)
    (hi₁ : island (Cat.wrapOcc ws lg k u v) = false)
    (hi₂ : island (.comp (.occ k) (Cat.readsAt ws lg u.length v)) = false)
    (h : CExpr.OccReadOI carries island (Cat.wrapOcc ws lg k u v)) : carries k = true := by
  have hR : CExpr.OccReadOI carries island (.comp (.occ k) (Cat.readsAt ws lg u.length v)) := by
    rcases h with h | h | h
    · have hi : island (.comp (Cat.readsAt ws lg 0 u) (.comp (.occ k) (Cat.readsAt ws lg u.length v))) = false := hi₁
      exact absurd h.1 (by simp [hi])
    · exact absurd h (by rw [occReadNode_comp]; simp)
    · exact h.2
  rcases hR with h | h | h
  · exact absurd h.1 (by simp [hi₂])
  · exact absurd h (by cases v <;> simp [PlusCatalogue.readsAt, occReadNode])
  · exact h.1

end Catalogue

section Plus

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

/-- **The colour letters of `D⁺` are lines at no lift**: the name of a colour is a strand, which is not an
old letter. -/
theorem plusML_not_line_colour (s o : Bool) (μ : Equiv.Perm (ClassVariant D DL DR C)) :
    ¬ (plusML X R ex).isLine ((routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)).lo μ (plusLo X R ex (colourAt X R s o))) := by
  rw [plusML_isLine]
  intro h
  have h' := (routeTD_isLine_iff X R _).mp h
  rw [show routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K)
    (routePerm X) (plusCore X R ex) = routeLifted (plusTD X R ex) (rangeSection (routeLetters X).K)
      (starRingEnd (routeLetters X).K.K) (routePerm X) from rfl] at h'
  rw [name_plusLifted_lo, (plusCore X R ex).names_nameOf_lo (routeStrand_names X R s).1] at h'
  exact (routeStrand_names X R s).2 h'

end Plus

end SymPlGH.Paper.Section14Record
