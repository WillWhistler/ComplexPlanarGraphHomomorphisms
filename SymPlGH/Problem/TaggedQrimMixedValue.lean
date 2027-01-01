module

public import SymPlGH.Problem.Qrim.QrimDirectSum

/-!
# The mixed tagged language after one Q-rim restriction

The tagged language keeps one full copy of the rows in every
summand. Its column domain is restricted to the original Q class.
Every original edge and unary entry is evaluated on the original
colour, and an edge between two different summands has value zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom
open scoped Classical BigOperators

variable {V E C Q K : Type*} [Fintype V] [Fintype E] [Fintype C] [Fintype Q] [CommSemiring K]

/-- The exact mixed tagged direct-sum table. A row-only return
uses the same tag guard as the cross table. -/
def qTaggedMixedValue (G : MultiGraph V E) (column : V → Bool) (tag : C → Q)
    (edges : E → C → C → K) (fields : V → C → K) : K :=
  ∑ σ : V → Q × C,
    (∏ e, if (σ (G.src e)).1 = (σ (G.dst e)).1 then edges e (σ (G.src e)).2 (σ (G.dst e)).2 else 0) *
      (∏ v, if column v = true → tag (σ v).2 = (σ v).1 then fields v (σ v).2 else 0)

private def assignmentCoordinates : (V → Q × C) ≃ (V → Q) × (V → C) where
  toFun σ := (fun v => (σ v).1,fun v => (σ v).2)
  invFun p v := (p.1 v,p.2 v)
  left_inv σ := funext fun v => Prod.eta (σ v)
  right_inv _ := rfl

private def constantTagCoordinates (root : V) : {σ : V → Q // ∀ v, σ v = σ root} ≃ Q where
  toFun σ := σ.val root
  invFun t := ⟨fun _ => t,fun _ => rfl⟩
  left_inv σ := Subtype.ext (funext fun v => (σ.property v).symm)
  right_inv _ := rfl

/-- Direct-sum connectivity, including inputs whose old binary
roster has both cross edges and row-return edges. Isolated vertices
may be handled as single connected inputs. -/
theorem qTaggedMixedValue_eq_restricted (G : MultiGraph V E) (column : V → Bool) (tag : C → Q)
    (edges : E → C → C → K) (fields : V → C → K)
    (connected : ∀ i j, G.componentSetoid Finset.univ i j) (root : V) :
    let old (a : V → C) := (∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v)
    qTaggedMixedValue G column tag edges fields =
      ∑ t : Q, ∑ a : V → C, if ∀ v, column v = true → tag (a v) = t then old a else 0 := by
  dsimp only
  let old (a : V → C) := (∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v)
  let valid (t : Q) (a : V → C) := ∀ v, column v = true → tag (a v) = t
  let term (p : (V → Q) × (V → C)) :=
    (∏ e, if p.1 (G.src e) = p.1 (G.dst e) then edges e (p.2 (G.src e)) (p.2 (G.dst e)) else 0) *
      (∏ v, if column v = true → tag (p.2 v) = p.1 v then fields v (p.2 v) else 0)
  have regroup : qTaggedMixedValue G column tag edges fields = ∑ τ : V → Q, ∑ a : V → C, term (τ,a) := by
    rw [← Fintype.sum_prod_type]
    exact Fintype.sum_equiv assignmentCoordinates _ term (fun _ => rfl)
  have read (τ : V → Q) (a : V → C) : term (τ,a) =
      if ∀ v, τ v = τ root then (if valid (τ root) a then old a else 0) else 0 := by
    by_cases mono : ∀ v, τ v = τ root
    · change (∏ e, if τ (G.src e) = τ (G.dst e) then edges e (a (G.src e)) (a (G.dst e)) else 0) *
          (∏ v, if column v = true → tag (a v) = τ v then fields v (a v) else 0) = _
      have edgeConstant (e : E) : τ (G.src e) = τ (G.dst e) := (mono _).trans (mono _).symm
      rw [ite_eq_left mono]
      simp only [edgeConstant,ite_true]
      simp_rw [mono]
      by_cases legal : valid (τ root) a
      · rw [ite_eq_left legal]
        congr 1
        exact Finset.prod_congr rfl (fun v _ => ite_eq_left (legal v))
      · have dead : ∃ v, ¬ (column v = true → tag (a v) = τ root) := by
          by_contra! all
          exact legal all
        obtain ⟨v,bad⟩ := dead
        rw [ite_eq_right legal]
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right bad),mul_zero]
    · have cut : ∃ e, τ (G.src e) ≠ τ (G.dst e) := by
        by_contra! every
        exact mono (fun v => G.edgeConstant_respects Finset.univ τ (fun e _ => every e) (connected v root))
      obtain ⟨e,unequal⟩ := cut
      have dead : (∏ z : E, if τ (G.src z) = τ (G.dst z) then edges z (a (G.src z)) (a (G.dst z)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right unequal)
      change (∏ z : E, if τ (G.src z) = τ (G.dst z) then edges z (a (G.src z)) (a (G.dst z)) else 0) * _ = _
      rw [dead,zero_mul,ite_eq_right mono]
  rw [regroup,Finset.sum_comm]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t : Q => fun a : V → C =>
    if valid t a then old a else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [read]
  rw [← Finset.sum_filter]
  calc
    _ = ∑ τ : {τ : V → Q // ∀ v, τ v = τ root}, if valid (τ.val root) a then old a else 0 :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := Fintype.sum_equiv (constantTagCoordinates root) _ _ (fun _ => rfl)

/-- The Q-rim modification and the actual mixed tagged palette
have identical values, including its original row-return labels
and all vertex factors. -/
theorem QrimCoverage.fieldSum_eq_taggedMixedValue {G : MultiGraph V E} {returns : Finset E} {column : V → Bool}
    (rim : QrimCoverage G returns column) (connected : ∀ i j, G.componentSetoid Finset.univ i j)
    (root : V) (rootColumn : column root = true)
    (tag : C → Q) (edges : E → C → C → K) (fields : V → C → K) :
    (∑ a : V → C, ((∏ e, edges e (a (G.src e)) (a (G.dst e))) * ∏ v, fields v (a v)) * rim.value (tag ∘ a)) =
      qTaggedMixedValue G column tag edges fields :=
  (rim.sum_rim_eq_sum_restricted connected root rootColumn tag edges fields).trans
    (qTaggedMixedValue_eq_restricted G column tag edges fields connected root).symm

end SymPlGH.TwoSorted
