module

public import SymPlGH.Paper.Witnesses.PinnedAssemblyStatement
public import SymPlGH.Paper.Witnesses.PinnedAssemblyMath
public import SymPlGH.Paper.Witnesses.RankOneParse
public import SymPlGH.Paper.ListFacts

/-!
# Formula (5) with pins in one exact field, ordinary mode

The formula of Theorem 4.1, read in an exact field `L` containing the
field of the block and the field of the sheet. The vertex factor of (5) is
read from the colours pinned at a vertex (`pinVertexFactor`): `R(deg v)` at a
free vertex, the phase ratio `(φ_x / θ_{p x})^{deg v}` at a vertex pinned to
`x`, and `0` at a vertex pinned to two colours
(`pinVertexFactor_eq`, `exists_pinVertexFactor_eq_zero`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure SymPlGH.Structure.Grid
open SymPlGH.Assembly SymPlGH.Core SymPlGH.Problem SymPlGH.Paper.Formula
open scoped BigOperators

/-! ### The vertex factor -/

section Vertex

variable {K : Type} [Field K] {q : ℕ}

/-- The colours prescribed at the vertex `i` by a list of pins. -/
def pinColourList (pins : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (pins.filter fun p => decide (p.1 = i)).map Prod.snd

/-- The vertex factor of formula (5) at degree `d` with prescribed colours
`cs`: `R d` if `cs` is empty; `ratio x ^ d` if every colour in `cs` is `x`;
`0` if `cs` contains two different colours. -/
def pinVertexFactor (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) (cs : List ℕ) : K :=
  (∑ x : Fin q, ratio x ^ d * (cs.map fun c => if c = x.val then (1 : K) else 0).prod) +
    (cs.map fun _ => (0 : K)).prod * (R d - ∑ x : Fin q, ratio x ^ d)

theorem prod_zero_list (cs : List ℕ) :
    (cs.map fun _ => (0 : K)).prod = if cs = [] then 1 else 0 := by
  cases cs with
  | nil => simp
  | cons a cs => simp

theorem pinVertexFactor_nil (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) :
    pinVertexFactor ratio R d [] = R d := by
  simp [pinVertexFactor]

theorem pinVertexFactor_of_all_eq (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) {cs : List ℕ}
    (hne : cs ≠ []) (x : Fin q) (hall : ∀ c ∈ cs, c = x.val) :
    pinVertexFactor ratio R d cs = ratio x ^ d := by
  unfold pinVertexFactor
  rw [prod_zero_list, ite_eq_right hne, zero_mul, add_zero]
  simp_rw [prod_indicator_list]
  rw [Finset.sum_eq_single x]
  · rw [ite_eq_left hall, mul_one]
  · intro y _ hy
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs hne
    have hcy : ¬ ∀ c ∈ cs, c = y.val := fun h => hy (Fin.ext ((h c hc).symm.trans (hall c hc)))
    rw [ite_eq_right hcy, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x) h

theorem pinVertexFactor_of_ne (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) {cs : List ℕ} {c c' : ℕ}
    (hc : c ∈ cs) (hc' : c' ∈ cs) (hne : c ≠ c') : pinVertexFactor ratio R d cs = 0 := by
  unfold pinVertexFactor
  have hcs : cs ≠ [] := List.ne_nil_of_mem hc
  rw [prod_zero_list, ite_eq_right hcs, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [prod_indicator_list, ite_eq_right fun h => hne ((h c hc).trans (h c' hc').symm), mul_zero]

theorem mem_pinColourList (input : PinnedFaceInput q) (w : Fin input.graph.vertices) (c : ℕ) :
    c ∈ pinColourList input.pinPairs w.val ↔ ∃ p ∈ input.pins, p.1 = w ∧ p.2.val = c := by
  unfold pinColourList PinnedFaceInput.pinPairs
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hw⟩, rfl⟩
    exact ⟨p, hp, Fin.ext hw, rfl⟩
  · rintro ⟨p, hp, rfl, rfl⟩
    exact ⟨_, ⟨⟨p, hp, rfl⟩, rfl⟩, rfl⟩

theorem pinOfList_eq_none_iff {V X : Type} [DecidableEq V] (pins : List (V × X)) (v : V) :
    pinOfList pins v = none ↔ ∀ p ∈ pins, p.1 ≠ v := by
  unfold pinOfList
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  simp

theorem pinOfList_mem {V X : Type} [DecidableEq V] {pins : List (V × X)} {v : V} {x : X}
    (h : pinOfList pins v = some x) : ∃ p ∈ pins, p.1 = v ∧ p.2 = x := by
  unfold pinOfList at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have h₁ := List.find?_some hp
  simp only [decide_eq_true_eq] at h₁
  exact ⟨p, List.mem_of_find?_eq_some hp, h₁, rfl⟩

/-- At every vertex, for consistent pins, the vertex factor read from the
prescribed colours is `R` at a free vertex and the phase ratio at a pinned
vertex. -/
theorem pinVertexFactor_eq (input : PinnedFaceInput q) (consistent : PinsConsistent input.pins)
    (ratio : Fin q → K) (R : ℕ → K) (d : ℕ) (w : Fin input.graph.vertices) :
    pinVertexFactor ratio R d (pinColourList input.pinPairs w.val) =
      match pinOfList input.pins w with
      | none => R d
      | some x => ratio x ^ d := by
  cases hw : pinOfList input.pins w with
  | none =>
    have hfree := (pinOfList_eq_none_iff _ _).mp hw
    have hnil : pinColourList input.pinPairs w.val = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      obtain ⟨p, hp, hpw, -⟩ := (mem_pinColourList input w c).mp hc
      exact hfree p hp hpw
    rw [hnil, pinVertexFactor_nil]
  | some x =>
    obtain ⟨p₀, hp₀, hp₀w, hp₀x⟩ := pinOfList_mem hw
    refine pinVertexFactor_of_all_eq ratio R d ?_ x ?_
    · exact List.ne_nil_of_mem ((mem_pinColourList input w x.val).mpr ⟨p₀, hp₀, hp₀w, by rw [hp₀x]⟩)
    · intro c hc
      obtain ⟨p, hp, hpw, rfl⟩ := (mem_pinColourList input w c).mp hc
      rw [consistent p hp p₀ hp₀ (hpw.trans hp₀w.symm), hp₀x]

/-- For inconsistent pins some vertex factor vanishes. -/
theorem exists_pinVertexFactor_eq_zero (input : PinnedFaceInput q)
    (inconsistent : ¬ PinsConsistent input.pins) (ratio : Fin q → K) (R : ℕ → K)
    (d : Fin input.graph.vertices → ℕ) :
    ∃ w : Fin input.graph.vertices,
      pinVertexFactor ratio R (d w) (pinColourList input.pinPairs w.val) = 0 := by
  obtain ⟨p, hp, p', hp', he, hne⟩ :
      ∃ p ∈ input.pins, ∃ p' ∈ input.pins, p.1 = p'.1 ∧ p.2 ≠ p'.2 := by
    by_contra h
    apply inconsistent
    intro p hp p' hp' he
    by_contra hne
    exact h ⟨p, hp, p', hp', he, hne⟩
  refine ⟨p.1, pinVertexFactor_of_ne ratio R _ ((mem_pinColourList input p.1 p.2.val).mpr
    ⟨p, hp, rfl, rfl⟩) ((mem_pinColourList input p.1 p'.2.val).mpr ⟨p', hp', he.symm, rfl⟩)
    fun h => hne (Fin.ext h)⟩

end Vertex


/-! ### The closed form in one exact field -/

section ClosedForm

/-- The colours of word zero of a presentation of an ordinary edge as the
colours of its zero sheet. -/
def zeroRowsEquiv {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P))) :
    Fin (EdgeProblem.zeroRowCount (S := .ordinary P) G) ≃
      {y : Fin (EdgeProblem.ordinary P).rows // G.leftWord y = fun _ => false} :=
  Equiv.ofBijective (fun i => ⟨EdgeProblem.zeroRow (S := .ordinary P) G i,
      EdgeProblem.zeroRow_word (S := .ordinary P) G i⟩)
    ⟨fun i j h => EdgeProblem.zeroRow_injective (S := .ordinary P) G (congrArg Subtype.val h),
      fun x => by
        obtain ⟨i, hi⟩ := EdgeProblem.zeroRow_onto (S := .ordinary P) G x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩

variable {U : Type} [CommGroup U] {π : U →* ℚˣ} {γ : U →* ℂˣ}

/-- **Formula (5) with pins in one exact field, ordinary mode.** With the
constants of (5) read in an exact field `L` with maps `e`, `e₀` from the fields
of the block and of its sheet, the pinned value of the block in `L` is the
edge scalar to the number of edges, times the vertex factors read from the
prescribed colours, times the pinned value of the zero sheet on the input with
the pins recoloured by `p`, times one pinned Ising sum per bit. This holds for
every list of pins: for inconsistent pins both sides vanish. -/
theorem ordinary_pinnedValue_closedForm {q : ℕ} (P : Presentation q) (I : OrdinaryLift.Input q)
    (G : GridPresentation (EdgeProblem.ordinary I.lift).entry) (ordinary : G.IsOrdinary)
    (inj : Function.Injective π) (pos : ∀ u, 0 < ((π u : ℚˣ) : ℚ))
    (hco : ∀ x y, IsPurified π (I.A x y) ∧
      transport π γ (I.A x y) = P.field.complexEmbedding (P.interaction.table x y))
    (p : Fin q → {y : Fin (EdgeProblem.ordinary I.lift).rows // G.leftWord y = fun _ => false})
    (hp : ∀ x, G.leftCore (p x).1 = G.leftCore (Function.surjInv I.E_surjective x))
    (b : ℕ → G.Axis → Bool)
    (hb : ∀ a s d, classMoment G.leftCore G.leftWord G.leftPhase a s d =
      classMoment G.leftCore G.leftWord G.leftPhase a (fun _ => false) d * wordSign (b d) s)
    (L : ExactFieldPresentation) (e : P.field.K →+* L.K)
    (e₀ : (ordinaryZeroSheet I.lift G).field.K →+* L.K) (scalar : L.K) (coupling : G.Axis → L.K)
    (gauge : Fin (EdgeProblem.ordinary I.lift).rows → L.K) (phase : Fin q → L.K) (R : ℕ → L.K)
    (he : ∀ x, L.complexEmbedding (e x) = P.field.complexEmbedding x)
    (he₀ : ∀ x, L.complexEmbedding (e₀ x) = (ordinaryZeroSheet I.lift G).field.complexEmbedding x)
    (hscalar : L.complexEmbedding scalar = transport π γ G.scale / G.scale)
    (hcoupling : ∀ ν, L.complexEmbedding (coupling ν) = transport π γ (G.axis ν))
    (hgauge : ∀ y, L.complexEmbedding (gauge y) = G.leftPhase y)
    (hphase : ∀ x, L.complexEmbedding (phase x) =
      G.leftPhase (Function.surjInv I.E_surjective x) * (transport π γ (I.w x))⁻¹)
    (hR : ∀ d, L.complexEmbedding (R d) = ordinaryFactor π γ I d)
    (input : PinnedFaceInput q) :
    e (pinnedValue P input) =
      scalar ^ input.graph.edges.length *
        (∏ w : Fin input.graph.vertices, pinVertexFactor (fun x => phase x / gauge (p x).1) R
          ((input.graph.toGraph input.valid).degree w) (pinColourList input.pinPairs w.val)) *
        e₀ (pinnedValue (ordinaryZeroSheet I.lift G)
          (input.mapPins fun x => (zeroRowsEquiv I.lift G).symm (p x))) *
        ∏ ν, pinnedSiteIsingSum (input.graph.toGraph input.valid) (coupling ν)
          (fun v => b ((input.graph.toGraph input.valid).degree v) ν)
          (fun v => (pinOfList input.pins v).map fun x => G.leftWord
              (Function.surjInv I.E_surjective x) ν) := by
  classical
  by_cases hc : PinsConsistent input.pins
  · apply L.complexEmbedding.injective
    rw [he, complex_pinnedValue]
    have hf := pinned_ordinary_formula_of_character I G ordinary inj pos
      (fun x y => P.field.complexEmbedding (P.interaction.table x y)) hco p hp
      (input.graph.toGraph input.valid) input.pins hc b hb
    refine hf.trans ?_
    simp only [map_mul, map_pow, map_prod]
    have hsheet := complex_pinnedValue_zeroSheet I.lift G ordinary p input hc
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_
    · rw [hscalar, Fintype.card_fin]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [pinVertexFactor_eq input hc]
      unfold ordinaryPinFactor
      cases pinOfList input.pins w with
      | none => exact (hR _).symm
      | some x => rw [map_pow, map_div₀, hphase, hgauge]
    · rw [he₀]
      refine Eq.trans ?_ hsheet.symm
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> rfl
    · refine Finset.prod_congr rfl fun ν _ => ?_
      rw [map_pinnedSiteIsingSum, hcoupling]
  · rw [pinnedValue_eq_zero_of_inconsistent P input hc, map_zero]
    obtain ⟨w, hw⟩ := exists_pinVertexFactor_eq_zero input hc (fun x => phase x / gauge (p x).1) R
      fun w => (input.graph.toGraph input.valid).degree w
    rw [Finset.prod_eq_zero (Finset.mem_univ w) hw]
    ring

end ClosedForm

end SymPlGH.Paper.Witnesses
