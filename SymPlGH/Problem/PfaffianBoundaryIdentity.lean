module

public import SymPlGH.Problem.PfaffianSupportIdentity

/-!
# Pfaffian identities with fixed internal and ordered boundary indices

For a skew matrix, retain a fixed internal index set and select external
indices by a Boolean port word. A boundary toggle changes exactly one
principal-minor index. The Grassmann–Plücker relation therefore proves the
ordered matchgate identities for the resulting table. Internal indices may
interleave boundary indices; the external map preserves their port order.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
noncomputable section
open scoped symmDiff

/-- Fixed internal indices together with the selected ordered boundary ports. -/
def pfaffianBoundarySet {N n : ℕ}
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (word : Fin n → Fin 2) : Finset (Fin N) :=
  U ∪ Finset.image external (binaryOneSupport word)

/-- Principal Pfaffians of boundary-selected minors with fixed internal indices. -/
def pfaffianBoundarySignature {K : Type} [Field K] {N n : ℕ}
    (A : Fin N → Fin N → K)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N) : Statement.Signature K 2 where
  arity := n
  table word := pfaffianSet A (pfaffianBoundarySet U external word)

private lemma union_symmDiff_singleton
    {α : Type} [DecidableEq α]
    (U S : Finset α) (x : α) (hx : x ∉ U) :
    (U ∪ S) ∆ {x} = U ∪ (S ∆ {x}) := by
  ext y
  by_cases hy : y = x
  · subst y
    simp [Finset.mem_symmDiff, hx]
  · simp [Finset.mem_symmDiff, hy]

private lemma symmDiff_union_left_cancel
    {α : Type} [DecidableEq α]
    (U S T : Finset α)
    (hUS : Disjoint U S) (hUT : Disjoint U T) :
    (U ∪ S) ∆ (U ∪ T) = S ∆ T := by
  ext x
  have hS : x ∈ U → x ∉ S := by
    intro hxU hxS
    exact (Finset.disjoint_left.mp hUS hxU hxS)
  have hT : x ∈ U → x ∉ T := by
    intro hxU hxT
    exact (Finset.disjoint_left.mp hUT hxU hxT)
  simp only [Finset.mem_symmDiff, Finset.mem_union]
  tauto

private lemma external_image_disjoint
    {N n : ℕ}
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U)
    (S : Finset (Fin n)) :
    Disjoint U (Finset.image external S) := by
  apply Finset.disjoint_left.mpr
  intro x hxU hxS
  obtain ⟨port, _, rfl⟩ := Finset.mem_image.mp hxS
  exact hU port hxU

lemma pfaffianBoundarySet_toggleAt
    {N n : ℕ}
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U)
    (word : Fin n → Fin 2) (port : Fin n) :
    pfaffianBoundarySet U external (binaryToggleAt word port) =
      (pfaffianBoundarySet U external word) ∆ {external port} := by
  unfold pfaffianBoundarySet
  rw [binaryOneSupport_toggleAt,
    Finset.image_symmDiff _ _ external.injective,
    Finset.image_singleton]
  exact (union_symmDiff_singleton U
    (Finset.image external (binaryOneSupport word)) (external port) (hU port)).symm

lemma pfaffianBoundarySet_symmDiff
    {N n : ℕ}
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U)
    (x y : Fin n → Fin 2) :
    pfaffianBoundarySet U external x ∆
      pfaffianBoundarySet U external y =
    Finset.image external (binaryOneSupport x ∆ binaryOneSupport y) := by
  unfold pfaffianBoundarySet
  rw [symmDiff_union_left_cancel U _ _
    (external_image_disjoint U external hU _)
    (external_image_disjoint U external hU _)]
  exact (Finset.image_symmDiff _ _ external.injective).symm

/-- Fixed internal indices preserve the ordered Pfaffian matchgate
identities when the external ports occupy distinct positions outside them. -/
theorem pfaffianBoundarySignature_hasBinaryMatchgateIdentities
    {K : Type} [Field K] [CharZero K] {N n : ℕ}
    (A : Fin N → Fin N → K)
    (hA : ∀ i j, A j i = -A i j)
    (U : Finset (Fin N)) (external : Fin n ↪o Fin N)
    (hU : ∀ port, external port ∉ U) :
    HasBinaryMatchgateIdentities
      (pfaffianBoundarySignature A U external) := by
  intro m positions hmono α β hdiff
  change Fin m → Fin n at positions
  change Fin n → Fin 2 at α β
  let I := pfaffianBoundarySet U external α
  let J := pfaffianBoundarySet U external β
  let D := I ∆ J
  let P := binaryOneSupport α ∆ binaryOneSupport β
  obtain ⟨hPcard, _⟩ :=
    differingPositions_orderEmbOfFin positions hmono α β hdiff
  have hDimage : D = Finset.image external P :=
    pfaffianBoundarySet_symmDiff U external hU α β
  have hDcard : D.card = m := by
    rw [hDimage, Finset.card_image_of_injective _ external.injective]
    exact hPcard
  have hDpositions :
      (fun t : Fin m => external (positions t)) =
        D.orderEmbOfFin hDcard := by
    apply Finset.orderEmbOfFin_unique hDcard
    · intro t
      rw [hDimage]
      exact Finset.mem_image.mpr ⟨positions t,
        (binaryOneSupport_symmDiff_mem α β (positions t)).mpr
          ((hdiff (positions t)).mp ⟨t, rfl⟩), rfl⟩
    · exact external.strictMono.comp hmono
  let F : Fin N → K := fun x =>
    (-1 : K) ^ (D.filter (· < x)).card *
      pfaffianSet A (I ∆ {x}) * pfaffianSet A (J ∆ {x})
  have hpf : (∑ x ∈ D, F x) = 0 :=
    pfaffianSet_grassmannPlucker_all A hA I J
  have hsum : (∑ t : Fin m, F (external (positions t))) = 0 := by
    have hs := sum_orderEmbOfFin D hDcard F
    rw [← hDpositions] at hs
    exact hs.trans hpf
  change (∑ t : Fin m,
    (-1 : K) ^ (t.val + 1) *
      pfaffianSet A
        (pfaffianBoundarySet U external
          (binaryToggleAt α (positions t))) *
      pfaffianSet A
        (pfaffianBoundarySet U external
          (binaryToggleAt β (positions t)))) = 0
  simp_rw [pfaffianBoundarySet_toggleAt U external hU]
  have hneg :
      (∑ t : Fin m,
        (-1 : K) ^ (t.val + 1) *
          pfaffianSet A (I ∆ {external (positions t)}) *
          pfaffianSet A (J ∆ {external (positions t)})) =
        -∑ t : Fin m, F (external (positions t)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [F]
    simp only [pow_succ]
    have hrank :
        (D.filter (· < external (positions t))).card = t.val := by
      rw [congrFun hDpositions t]
      exact card_filter_lt_orderEmbOfFin D hDcard t
    rw [hrank]
    ring
  rw [hneg, hsum]
  simp

end
end SymPlGH.GHStatement
