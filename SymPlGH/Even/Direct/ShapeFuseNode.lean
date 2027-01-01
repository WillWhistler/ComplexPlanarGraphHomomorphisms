module

public import SymPlGH.Even.Direct.White.WhitePetalFuseTyped
public import SymPlGH.Even.Direct.Route.RouteTyped
public import SymPlGH.Even.Direct.Route.RouteCatalogue

/-!
# The old nodes of a route-typed shape are nodes the fusion takes

Theorem 14.10 and Lemma 14.23. The fusion of a disk of old nodes
(`fuseWrite_spec`) takes coupons natural for both strands, vacua standing alone on one wire of their current, and
owners `J₀ (f_B ⊗ f_A)` in the owner form with typed `J₀` (`FuseNode`). In a shape whose occurrences are typed
(`MacroState.RouteTyped`, with the typing of the fusion `FuseRouteTyped`, the vacuum labels not of list `1` and typed at
their current only), every old node is of one of these kinds when every vacuum node reads one wire unflagged and every
cup factor of an owner is the cup of a word of old letters (`ReplayTable.FoldedExtraction.fuseNode_of_shape`): a coupon
natural for both strands that is not a vacuum, by the clause `oldNatural` of the shape; a vacuum on its wire, whose word
is its current by the typing; an owner in the owner form, typed by the typing of the owners, its vacuum factors at the
type of their currents. At the listed types of the route (`routeTypes`) the two assumptions on the typing hold: a vacuum
label is old and no label of list `1` is (`ReplayTable.vacOne_of_listOne`), and an old label has one listed type, which
the typing of the fusion fixes at the current (`ReplayTable.FoldedExtraction.vacTypes_of_routeTypes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)

/-- A coupon of a typed drawing whose label is a vacuum label not of list `1`, typed at its current only, reads the
empty word and its current. -/
theorem vacuumType_of_typed {R : RouteTyping} (vacOne : ∀ s, ∀ ω ∈ T.vacua s, R.listOne ω = false)
    (vacTypes : ∀ s, ∀ ω ∈ T.vacua s, ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    {s : MacroState} (typed : s.TypedOccurrences R.listOne R.types) {sh : Bool} {ω : ℕ} (hω : ω ∈ T.vacua sh)
    {t : Word × Word} (ht : (ω,t) ∈ macroTypedCoupons s.1) : t = (([] : Word), [(X.vacLetter ω,true)]) :=
  vacTypes sh ω hω t (typed (ω,t) ht (vacOne sh ω hω))

/-- **The old nodes of a route-typed shape are nodes the fusion takes** (for Lemma 14.13), when every vacuum
node reads one wire unflagged and every cup factor of an owner is the cup of a word of old letters. -/
theorem fuseNode_of_shape {R : RouteTyping} (vacOne : ∀ s, ∀ ω ∈ T.vacua s, R.listOne ω = false)
    (vacTypes : ∀ s, ∀ ω ∈ T.vacua s, ∀ t ∈ R.types ω, t = (([] : Word), [(X.vacLetter ω,true)]))
    {entrance : MacroState} {M : LiveMap} {s : MacroState} {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ}
    {detached : List (List ℕ)} {physical old : List MacroVertex}
    (shape : Shape T entrance M s hostIn legs detached physical old) (typed : s.RouteTyped T R)
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) :
    ∀ v ∈ old, X.FuseNode s.1.1 (macroWord s.1) v := by
  intro v hv
  have vm : v ∈ s.1.2.2 := shape.nodes.symm.subset (List.mem_append_right _ hv)
  obtain ⟨occ, -, owners, -⟩ := typed
  rcases hk : v.1 with l | recipe
  · by_cases hvac : l ∈ T.vacua true ∨ l ∈ T.vacua false
    · -- a vacuum standing alone on its wire
      obtain ⟨sh, hl⟩ : ∃ sh, l ∈ T.vacua sh := hvac.elim (fun h => ⟨true,h⟩) fun h => ⟨false,h⟩
      obtain ⟨ω, r, rfl⟩ := vacPorts v hv ⟨sh, l, hl, hk⟩
      simp only [Sum.inl.injEq] at hk
      subst hk
      have ht := vacuumType_of_typed X vacOne vacTypes occ hl (mem_macroTypedCoupons_node vm rfl)
      simp only [Prod.mk.injEq, true_and] at ht
      refine Or.inr (Or.inl ⟨sh, ω, r, rfl, hl, ?_⟩)
      simpa [portWord] using ht
    · -- a coupon natural for both strands
      rcases shape.oldNatural v hv ⟨l, hk⟩ with nat | ⟨sh, l', hl', hk'⟩
      · refine Or.inl ⟨l, hk, fun h => hvac (Or.inl h), fun h => hvac (Or.inr h), fun s' => ?_⟩
        have := nat s'
        unfold nodeState at this
        rw [hk] at this
        exact this
      · rw [hk] at hk'
        simp only [Sum.inl.injEq] at hk'
        subst hk'
        exact absurd (by cases sh; exacts [Or.inr hl', Or.inl hl']) hvac
  · -- an owner in the owner form
    obtain ⟨vb, va, J₀, rfl, ob, oa, nat⟩ := shape.normalForm v hv recipe hk
    obtain ⟨⟨⟨-, -⟩, tJ, hft⟩, -, htgt⟩ := owners v vm _ hk
    have coup : ∀ (f : Expr) (sh : Bool), T.OpenFactor s.1.1 sh f →
        (∀ c ∈ recipeTriples f, (c.1, (s.1.1.word c.2.1, s.1.1.word c.2.2)) ∈ macroTypedCoupons s.1) →
        ∀ l x y, f = .coupon l x y → s.1.1.word x = [] ∧ s.1.1.word y = [(X.vacLetter l,true)] := by
      intro f sh of hin l x y e
      subst e
      have hl : l ∈ T.vacua sh := by
        rcases of with (⟨w, hw, -⟩ | ⟨l', hl', x', y', e'⟩) | ⟨w, hw⟩
        · cases hw
        · simp only [Expr.coupon.injEq] at e'
          rw [e'.1]; exact hl'
        · cases hw
      have ht := vacuumType_of_typed X vacOne vacTypes occ hl (hin (l,x,y) (by simp [recipeTriples]))
      simp only [Prod.mk.injEq] at ht
      exact ht
    have inTyped : ∀ c ∈ recipeTriples (.comp (.tensor vb va) J₀),
        (c.1, (s.1.1.word c.2.1, s.1.1.word c.2.2)) ∈ macroTypedCoupons s.1 := by
      intro c hc
      unfold macroTypedCoupons
      refine List.mem_flatMap.mpr ⟨v, vm, ?_⟩
      rw [hk]
      exact List.mem_map_of_mem hc
    have cups := cupsOld v hv vb va J₀ hk
    refine Or.inr (Or.inr ⟨vb, va, J₀, hk, ob, oa,
      coup vb true ob (fun c hc => inTyped c (by simp [recipeTriples, hc])),
      coup va false oa (fun c hc => inTyped c (by simp [recipeTriples, hc])), cups.1, cups.2, hft.symm, htgt, tJ,
      nat⟩)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
