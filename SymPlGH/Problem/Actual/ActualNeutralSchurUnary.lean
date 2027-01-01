module

public import SymPlGH.Problem.NeutralSchurUnary
public import SymPlGH.Problem.BoundaryGraphValue
public import PlanarHom.RankOne
public import SymPlGH.Problem.Source.SourceTypedGadgetAppendBatch
public import SymPlGH.Problem.Marked.MarkedBoundaryReadout
public import PlanarHom.FisherLeafAttachments

/-!
# Actual rooted typed inputs to the neutral Schur test

A rooted graph can expose one extra isolated terminal without changing
its boundary value. The typed pendant writer sums out that terminal.
Its known domain cardinality is canceled by exact product recovery.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TypedGadgetAppend PlanarHom.PrescribedDomains
open SymPlGH.TypedPendant
open PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases PlanarHom.ProductCompatibility
open scoped Classical BigOperators

variable {K : Type} [Field K] {q bt dt p e : ℕ}

/-- Actual unary of a rooted occurrence-labelled graph with specified
private vertex domains. The root itself stays exposed. -/
def rootedDomainUnary (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (D : Fin dt → Set (Fin q)) (a : Fin q) : K :=
  ∑ η : Fin p → Fin q, (∏ j, indicator (D (privateTag j)) (η j)) *
    ∏ k, M (label k) (Sum.elim (fun _ => a) η (G.src k)) (Sum.elim (fun _ => a) η (G.dst k))

def dummyVertex (p : ℕ) : ((Unit ⊕ Fin p) ⊕ Unit) ≃ (Bool ⊕ Fin p) where
  toFun
    | .inl (.inl _) => .inl false
    | .inl (.inr i) => .inr i
    | .inr _ => .inl true
  invFun
    | .inl false => .inl (.inl ())
    | .inl true => .inr ()
    | .inr i => .inl (.inr i)
  left_inv := by rintro ((⟨⟩ | i) | ⟨⟩) <;> rfl
  right_inv := by rintro (b | i); cases b <;> rfl; rfl

theorem dummyVertex_extend {C : Type} (a b : C) (η : Fin p → C) (v : Unit ⊕ Fin p) :
    TwoTerminal.extend a b η (dummyVertex p (.inl v)) = Sum.elim (fun _ => a) η v := by
  cases v <;> rfl

def rootedDummyBinary (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) :
    TwoTerminal (Fin p) (Fin e) :=
  (addIsolatedVertex G).reindex (dummyVertex p) (Equiv.refl _)

theorem rootedDummyBinary_planar (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (hG : G.Planar) :
    TwoTerminal.PlanarEdgeGadget (rootedDummyBinary G) := by
  let root : Unit ⊕ Fin p := .inl ()
  have marker : (G.withEdge root root).Planar := hG.addIndexedLoops (fun _ : Unit => root)
  have edge := withEdge_planar_addIsolatedVertex G root root marker
  let transport : MultiGraph.IncidenceEquiv
      ((addIsolatedVertex G).withEdge (.inl root) (.inr ()))
      ((rootedDummyBinary G).withEdge (.inl false) (.inl true)) :=
    { vertex := dummyVertex p
      edge := Equiv.refl _
      src_eq := by rintro (k | ⟨⟩) <;> rfl
      dst_eq := by rintro (k | ⟨⟩) <;> rfl }
  exact planarEdgeGadget_of_withEdge_planar _ (transport.planar_iff.mp edge)

theorem coloredDomainInteraction_rootedDummyBinary
    (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (M : Fin bt → Matrix (Fin q) (Fin q) K)
    (D : Fin dt → Set (Fin q)) (x y : Fin q) :
    coloredDomainInteraction (rootedDummyBinary G) label privateTag M D x y =
      rootedDomainUnary G label privateTag M D x := by
  unfold coloredDomainInteraction rootedDomainUnary
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  change M (label k) (TwoTerminal.extend x y η (dummyVertex p (.inl (G.src k))))
      (TwoTerminal.extend x y η (dummyVertex p (.inl (G.dst k)))) = _
  rw [dummyVertex_extend, dummyVertex_extend]

variable {Q W : Type} [Algebra ℚ K] {dimension ut : ℕ}
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

set_option backward.isDefEq.respectTransparency false in
/-- A numbered rooted planar graph supplies its literal unary sum
in the same paid typed language. The auxiliary binary is constant
in its second colour. Capping that port supplies a nonzero cardinal
scale, removed by fixed-field product interpolation. -/
def rootedDomainUnaryAppendStructuredFiniteQuery
    (basis : Module.Basis (Fin dimension) ℚ K)
    (G : MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin bt)
    (privateTag : Fin p → Fin dt) (hG : G.Planar)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K)
    (D : Fin dt → Set (Fin q))
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop) (tag : Fin dt)
    [Nonempty (D tag)]
    (edges : ∀ k, B (label k) (Sum.elim (fun _ => tag) privateTag (G.src k))
      (Sum.elim (fun _ => tag) privateTag (G.dst k)))
    (available : DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    let unary := rootedDomainUnary G label privateTag M D
    DomainProductQuery basis
      (appendOne M (fun x _ => unary x)) (appendOne U unary) (fun _ => 1) D
      (appendOne B (fun x y => x = tag ∧ y = tag)) (appendOne T (· = tag)) qbits wbits oracle := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  let unary := rootedDomainUnary G label privateTag M D
  let N : Matrix (Fin q) (Fin q) K := fun x _ => unary x
  let A (x y : Fin dt) := x = tag ∧ y = tag
  let M₁ := appendOne M N
  let B₁ := appendOne B A
  let last := Fin.last bt
  have source : DomainProductQuery basis M₁ U (fun _ => 1) D B₁ T qbits wbits oracle :=
    available.comp (coloredAppendStructuredFiniteQuery_on_domains basis (rootedDummyBinary G)
      label privateTag (rootedDummyBinary_planar G hG) M U D B T A tag (by
        intro x y placed k
        rcases placed with ⟨rfl, rfl⟩
        simpa only [rootedDummyBinary, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply,
          addIsolatedVertex, dummyVertex_extend] using edges k)
      N (fun _ _ _ x _ y _ => coloredDomainInteraction_rootedDummyBinary G label privateTag M D x y))
  have placed : B₁ last tag tag := by simp [B₁, last, A, appendOne_aux]
  let m := (Fintype.card (D tag) : K)
  have nonzero : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have table (x : Fin q) : unaryTable M₁ D last tag x = m * unary x := by
    rw [unaryTable_eq_domain_sum]
    simp [M₁, last, N, m, appendOne_aux, nsmul_eq_mul]
  have products : HasProductMaps (unaryTable M₁ D last tag) unary := by
    apply hasProductMaps_of_compatible
    intro xs ys sameLength _ _ collision
    have read (word : List (Fin q)) : (word.map (unaryTable M₁ D last tag)).prod =
        m ^ word.length * (word.map unary).prod := by
      have words : word.map (unaryTable M₁ D last tag) = word.map (fun x => m * unary x) :=
        List.map_congr_left (fun x _ => table x)
      rw [words, List.prod_map_mul]
      simp
    rw [read, read, sameLength] at collision
    exact mul_left_cancel₀ (pow_ne_zero _ nonzero) collision
  exact source.comp (replacementStructuredFiniteQuery basis M₁ U D B₁ T last tag tag placed
    unary (fun x zero => (mul_eq_zero.mp ((table x).symm.trans zero)).resolve_left nonzero) products)

end SymPlGH.TwoSorted
