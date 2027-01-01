module

public import SymPlGH.Problem.Native.NativeColumnBareQuery

/-!
# Exact values on one powered column fibre

Every vertex touches an ordinary edge, so the direction of that edge
fixes its shore. Selecting one class at the destinations is then
exactly evaluation with the corresponding restricted column table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- Keep one physical column fibre and every row colour. -/
def restrictColumnClass {q r s : ℕ} {W : Type} (P : Presentation r q)
    (classOf : Fin r → W) (sector : W) (columns : Fin s ≃ {x : Fin r // classOf x = sector}) :
    Presentation s q where
  field := P.field
  block x i := P.block (columns x).val i
  leftFields := []
  rightFields := []

namespace NativeColumnCoupon

open SymPlGH.IsingAmbient
open SymPlGH.TwoSorted.ColumnCorners
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators

/-- The named sector sum of an anchored forward graph equals the
ordinary exact forward value for its restricted physical colours. -/
theorem columnSectorValue_eq_restrictColumnClass
    {q r s : ℕ} {W : Type} {permitted : Bool → ℕ → Prop}
    (P : Presentation r q) (classOf : Fin r → W) (sector : W)
    (columns : Fin s ≃ {x : Fin r // classOf x = sector})
    (g : MixedCode) (valid : g.Valid 1 0) (typed : ColumnWord permitted g) :
    columnSectorValue (taggedClass classOf) (some sector)
        (forwardShoreTable (fun i x => P.block x i)) Fin.elim0 (fun _ => 1) g =
      totalEvaluation (fun _ : Fin 1 =>
          forwardShoreTable (fun i x => (restrictColumnClass P classOf sector columns).block x i))
        Fin.elim0 (fun _ => 1) g := by
  let A : Matrix (Fin q) (Fin r) P.field.K := fun i x => P.block x i
  let A' : Matrix (Fin q) (Fin s) P.field.K := fun i x => P.block (columns x).val i
  let G := g.toMultiGraph valid
  let accepts : Fin q ⊕ Fin r → Prop
    | .inl _ => True
    | .inr x => classOf x = sector
  let includeColour : Fin q ⊕ Fin s → Fin q ⊕ Fin r :=
    Sum.map id (fun x => (columns x).val)
  let w := binaryWeight g (fun _ : Fin 1 => forwardShoreTable A)
  let w' := binaryWeight g (fun _ : Fin 1 => forwardShoreTable A')
  have includeInjective : Function.Injective includeColour := by
    intro x y equal
    rcases x with x | x <;> rcases y with y | y
    · cases equal
      rfl
    · cases equal
    · cases equal
    · exact congrArg Sum.inr (columns.injective (Subtype.ext (Sum.inr.inj equal)))
  have includeAccepts (x : Fin q ⊕ Fin s) : accepts (includeColour x) := by
    rcases x with x | x
    · trivial
    · exact (columns x).property
  have existsColour (y : Fin q ⊕ Fin r) (good : accepts y) :
      ∃ x, includeColour x = y := by
    rcases y with y | y
    · exact ⟨.inl y, rfl⟩
    · exact ⟨.inr (columns.symm ⟨y, good⟩),
        congrArg (fun c : {x : Fin r // classOf x = sector} => Sum.inr c.val)
          (columns.apply_symm_apply ⟨y, good⟩)⟩
  have tableRead (i j : Fin q ⊕ Fin s) :
      forwardShoreTable A (includeColour i) (includeColour j) = forwardShoreTable A' i j := by
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have wRead (f : Fin g.vertices → Fin q ⊕ Fin s) : w (includeColour ∘ f) = w' f := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro e mem
    simp only [binaryValue, dite_eq_left (valid.1 e mem), Function.comp_apply]
    exact tableRead _ _
  have sourceWeight (f : Fin g.vertices → Fin q ⊕ Fin r) :
      sourceAssignmentWeight g (forwardShoreTable A) Fin.elim0 (fun _ => 1) f = w f := by
    simp [sourceAssignmentWeight, w, binaryWeight, unaries_nil_of_valid_zero g valid]
  have edgeShore (f : Fin g.vertices → Fin q ⊕ Fin r) (nonzero : w f ≠ 0)
      (e : Fin g.edges.length) :
      (∃ a : Fin q, f (G.src e) = .inl a) ∧ (∃ x : Fin r, f (G.dst e) = .inr x) := by
    have valueNonzero : forwardShoreTable A (f (G.src e)) (f (G.dst e)) ≠ 0 := by
      intro zero
      apply nonzero
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨g.edges.get e, List.get_mem _ _, ?_⟩
      unfold binaryValue
      rw [dite_eq_left (valid.1 _ (List.get_mem _ e))]
      exact zero
    cases hs : f (G.src e) <;> cases hd : f (G.dst e) <;>
      simp_all [forwardShoreTable]
  have comparison (f : Fin g.vertices → Fin q ⊕ Fin r) (nonzero : w f ≠ 0) :
      (∀ e : Fin g.edges.length, taggedClass classOf (f (G.dst e)) = some sector) ↔
        ∀ v, accepts (f v) := by
    constructor
    · intro keep v
      obtain ⟨edge, mem, _, incidence⟩ := typed.covered v.val v.isLt
      obtain ⟨e, rfl⟩ := List.mem_iff_get.mp mem
      rcases incidence with src | dst
      · have eq : G.src e = v := Fin.ext src
        obtain ⟨a, ha⟩ := (edgeShore f nonzero e).1
        rw [← eq, ha]
        trivial
      · have eq : G.dst e = v := Fin.ext dst
        obtain ⟨x, hx⟩ := (edgeShore f nonzero e).2
        have tag := keep e
        rw [hx] at tag
        rw [← eq, hx]
        exact Option.some.inj tag
    · intro keep e
      obtain ⟨x, hx⟩ := (edgeShore f nonzero e).2
      have ok := keep (G.dst e)
      rw [hx] at ok ⊢
      exact congrArg Option.some ok
  rw [totalEvaluation_valid _ _ _ _ valid, evaluate_eq_sum_binaryWeight]
  simp only [columnSectorValue, dite_eq_left valid]
  calc
    _ = ∑ f ∈ Finset.univ.filter (fun f => ∀ v, accepts (f v)), w f := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rw [sourceWeight]
      by_cases zero : w f = 0
      · simp [zero]
      · by_cases keep : ∀ v, accepts (f v)
        · have select : ∀ e : Fin g.edges.length,
              taggedClass classOf (f ((g.toMultiGraph valid).dst e)) = some sector :=
            (comparison f zero).mpr keep
          simp only [ite_eq_left select, ite_eq_left keep]
        · have reject : ¬ ∀ e : Fin g.edges.length,
              taggedClass classOf (f ((g.toMultiGraph valid).dst e)) = some sector :=
            fun good => keep ((comparison f zero).mp good)
          simp only [ite_eq_right reject, ite_eq_right keep]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun f _ => includeColour ∘ f) ?_ ?_ ?_
        (fun f _ => (wRead f).symm)
      · intro f _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => includeAccepts (f v)⟩
      · intro f _ h _ same
        funext v
        exact includeInjective (congrFun same v)
      · intro f good
        choose a ha using fun v => existsColour (f v) ((Finset.mem_filter.mp good).2 v)
        exact ⟨a, Finset.mem_univ a, funext ha⟩

end NativeColumnCoupon
end SymPlGH.TwoSorted
