module

public import SymPlGH.Evaluation.Parity.OpenCode

/-!
# The open class tensor as a paid block query

See Theorem 16.8: for the reverse implication take connected
ordinary gadgets with two distinct marks of degree `L`; the same
construction gives their open class tensor, since the marked sectors lie on the
white exterior.

`exists_openFaceQuery`: for a connected two-mark graph with an ordered
boundary drawing, all degrees even and an edge from the first mark to the
second, the class tensor `classTwoMark` (the moment `W(deg v)` at every
inner vertex) is a nonzero constant times the pure-block tensor of the paid
reverse query: a two-sorted plane input with the two marks as ordered
left-shore ports, every left vertex weighted by `1` or by an even moment
`W(2d)`, and weight `1` at the ports. The construction is the open
face comparison (`exists_reverseFaceOrderedTensor_atWhiteVisits`) at the white
face of the mark edge (`exists_whiteRoot_visits`); planarity enters through
the drawing of the graph (the code is plane) and through the ordered boundary
of the query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom PlanarHom.MultiGraph.Kasteleyn PlanarHom.PlanarityLRRealization
open PlanarCounting.Statement SymPlGH.ProjectingSpider SymPlGH.FiniteType
open SymPlGH SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
open scoped BigOperators Classical

variable {q : ℕ} {P : Presentation q} (L : OrdLift P)

/-- The vertex weights of the source: `1` at the marks, `W(deg v)` inside. -/
def sourceWeight {V E : Type} [Fintype E] (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) :
    Fin 2 ⊕ V → Fin L.order → ℂ
  | .inl _ => fun _ => 1
  | .inr v => fun i => liftMoment L i (Γ.degree (.inr v))

/-- The white face of the mark edge in the computed checkerboard rows of the
Eulerian source visits the two marks in order. -/
theorem exists_whiteVisits_source {V E : Type} [Fintype V] [Fintype E]
    (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (planar : Γ.Planar) (even : ∀ u, Even (Γ.degree u))
    (valid : (eulerInput Γ planar).val.Valid)
    (e₀ : E) (hsrc : Γ.src e₀ = .inl 0) (hdst : Γ.dst e₀ = .inl 1) :
    ∃ rN : Fin ((eulerInput Γ planar).val.computedMap valid).dartCount,
      (eulerInput Γ planar).val.computedTypedBlack valid
        (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN) = false ∧
      ∃ pick : Fin 2 → Fin (Function.minimalPeriod
          ((eulerInput Γ planar).val.computedCheckerboardRows valid).facePerm
          (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN)),
        StrictMono pick ∧
        ∀ i, whiteFaceVisitVertex (R := (eulerInput Γ planar).val.computedCheckerboardRows valid)
          (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN) (pick i) =
            vnum Γ (.inl i) := by
  have sound := publicComputedCheckerboardBit_sound (eulerInput Γ planar) valid
    (eulerInput_even Γ planar even valid)
  have dpair : ((mixedGraph Γ valid).dartPair (enum Γ e₀, true)) = (vnum Γ (.inl 0), vnum Γ (.inl 1)) := by
    change ((mixedGraph Γ valid).src (enum Γ e₀), (mixedGraph Γ valid).dst (enum Γ e₀)) = _
    rw [mixedGraph_src Γ valid, mixedGraph_dst Γ valid, hsrc, hdst]
    rfl
  have hne : ((mixedGraph Γ valid).dartPair (enum Γ e₀, true)).1 ≠
      ((mixedGraph Γ valid).dartPair (enum Γ e₀, true)).2 := by
    rw [dpair]
    intro h
    exact absurd (Sum.inl_injective ((vnum Γ).injective h)) (by decide)
  obtain ⟨root, white, pick, mono, h0, h1⟩ :=
    exists_whiteRoot_visits ((eulerInput Γ planar).val.computedCheckerboardRows valid)
      ((eulerInput Γ planar).val.computedTypedBlack valid)
      (fun a => by rw [Equiv.Perm.mul_apply]; exact sound.1 a) (fun a => sound.2 a) (enum Γ e₀, true) hne
  replace h0 := h0.trans (congrArg Prod.fst dpair)
  replace h1 := h1.trans (congrArg Prod.snd dpair)
  refine ⟨(eulerInput Γ planar).val.checkerboardDartNumber valid root, ?_⟩
  rw [Equiv.symm_apply_apply]
  refine ⟨white, pick, mono, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1

/-- **The open class tensor is a paid block query** (for Theorem 16.8). -/
theorem exists_openFaceQuery {G : Matrix (Fin L.order) (Fin L.order) ℂ}
    (X : ReverseSpiderData L.order L.core G) {V E : Type} [Fintype V] [Fintype E]
    (Γ : PlanarHom.MultiGraph (Fin 2 ⊕ V) E) (D : OrderedBoundaryDrawing Γ) (conn : GraphConnected Γ)
    (even : ∀ u, Even (Γ.degree u)) (e₀ : E) (hsrc : Γ.src e₀ = .inl 0) (hdst : Γ.dst e₀ = .inl 1) :
    ∃ (query : SymPlGH.TwoSorted.PlaneInput) (ports : Fin 2 ↪ Fin query.val.leftVertices)
      (paid : Fin query.val.leftVertices → Fin L.order → ℂ) (κ : ℂ),
      κ ≠ 0 ∧ query.HasOrderedBoundary (ports.trans Function.Embedding.inl) ∧
      (∀ a, paid a = (fun _ => 1) ∨ ∃ d : ℕ, paid a = fun i => liftMoment L i (2 * d)) ∧
      (∀ i, paid (ports i) = fun _ => 1) ∧
      ∀ pin, classTwoMark L Γ pin =
        κ * reverseFaceBlockTensor (X.P.scale • G) query ports paid pin := by
  have planar : Γ.Planar := ⟨D.drawing⟩
  have valid : (eulerInput Γ planar).val.Valid := eulerCode_valid Γ
  obtain ⟨rN, white, pick, mono, visits⟩ := exists_whiteVisits_source Γ planar even valid e₀ hsrc hdst
  have distinct : Function.Injective (whiteFaceVisitVertex
      (R := (eulerInput Γ planar).val.computedCheckerboardRows valid)
      (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN) ∘ pick) := by
    intro i j hij
    have h := (visits i).symm.trans (hij.trans (visits j))
    exact Sum.inl_injective ((vnum Γ).injective h)
  obtain ⟨left, paid, numbers, old, outside, ordered, exactValue, -⟩ :=
    exists_reverseFaceOrderedTensor_atWhiteVisits X.Q X.P G X.conjugate X.Q.field.complexEmbedding
      X.compatible X.H X.read_half X.triangle X.unitary X.readBlock X.period X.factor X.bundle
      (eulerSource Γ planar even) valid (eulerCode_connected Γ conn) rN white pick mono distinct
      (fun v => sourceWeight L Γ ((vnum Γ).symm v))
  have hports : ∀ i, whiteFaceSelectedPorts (R := (eulerInput Γ planar).val.computedCheckerboardRows valid)
      (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN) pick distinct i = vnum Γ (.inl i) :=
    visits
  have signed := signedTensor_eq Γ X.P planar even valid (sourceWeight L Γ) _ hports
  have hq : (L.order : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr L.order_pos.ne'
  have hpay : X.Q.field.complexEmbedding (X.factor : X.Q.field.K) ≠ 0 :=
    (map_ne_zero _).mpr (Units.ne_zero _)
  refine ⟨_, _, paid, (X.P.scale⁻¹ ^ ((reverseFacePublicEmitterProgram.run
      (eulerSource Γ planar even).val).2.2).2.1 * X.Q.field.complexEmbedding (X.factor : X.Q.field.K) ^
      ((reverseFacePublicEmitterProgram.run (eulerSource Γ planar even).val).2.2).2.2) /
      ((L.order : ℂ) / X.Q.field.complexEmbedding (X.factor : X.Q.field.K)) ^
        ((reverseFacePublicEmitterProgram.run (eulerSource Γ planar even).val).2.2).1,
    ?_, ordered, ?_, ?_, fun pin => ?_⟩
  rotate_left 1
  · intro a
    by_cases hit : ∃ v, left v = a
    · obtain ⟨v, rfl⟩ := hit
      rw [old]
      obtain ⟨u, rfl⟩ := (vnum Γ).surjective v
      rw [Equiv.symm_apply_apply]
      rcases u with i | v
      · exact Or.inl rfl
      · obtain ⟨d, hd⟩ := even (.inr v)
        refine Or.inr ⟨d, ?_⟩
        change (fun i => liftMoment L i (Γ.degree (.inr v))) = _
        rw [hd, two_mul]
    · exact Or.inl (outside a fun v h => hit ⟨v, h⟩)
  · intro i
    refine (old _).trans ?_
    refine (congrArg (fun v => sourceWeight L Γ ((vnum Γ).symm v)) (hports i)).trans ?_
    simp only [Equiv.symm_apply_apply]
    rfl
  · have value := congrFun exactValue pin
    simp only [Pi.smul_apply, smul_eq_mul] at value
    have e : classTwoMark L Γ pin = reverseFaceSignedTensor X.P (eulerSource Γ planar even) valid
        (whiteFaceSelectedPorts (R := (eulerInput Γ planar).val.computedCheckerboardRows valid)
          (((eulerInput Γ planar).val.checkerboardDartNumber valid).symm rN) pick distinct)
        (fun v => sourceWeight L Γ ((vnum Γ).symm v)) pin := by
      refine Eq.trans ?_ (signed pin).symm
      simp only [classTwoMark, sourceWeight, Finset.prod_const_one, one_mul, X.half]
    have c1 : ((L.order : ℂ) / X.Q.field.complexEmbedding (X.factor : X.Q.field.K)) ^
        ((reverseFacePublicEmitterProgram.run (eulerSource Γ planar even).val).2.2).1 ≠ 0 :=
      pow_ne_zero _ (div_ne_zero hq hpay)
    have key : ∀ (a b c d : ℂ), c ≠ 0 → c * a = b * d → a = b / c * d := fun a b c d hc h => by
      rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm, h]
    exact e.trans (key _ _ _ _ c1 value)
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero X.P.scale_ne_zero)) (pow_ne_zero _ hpay))
      (pow_ne_zero _ (div_ne_zero hq hpay))

end SymPlGH.Evaluation.Parity
