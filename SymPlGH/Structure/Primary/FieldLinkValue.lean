module

public import SymPlGH.Structure.Primary.FieldLinkLegal
public import SymPlGH.Structure.Primary.LinkAlgebra
public import SymPlGH.Structure.Primary.SidedSums

/-!
# The tensor of the palette network of a field network

Lemma 10.3. At column colours of the ports, the tensor of the palette
network is the value of the network with corner links over the block (`linkValue`): the
colourings with old vertices on the column shore and midpoints on the row shore are pairs of
colourings, the half-edges are the bundles and the inner links the paths
(`linkNetwork_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped Classical BigOperators

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n) {q : ℕ} (P : Presentation q q)

/-- The old end of a half-edge. -/
def halfEnd (h : N.H) : Fin n ⊕ N.V := N.old h

/-- The midpoint at the source of an inner link. -/
def linkSrcMid (a : N.InnerLink) : N.M := (N.link_src a.val a.property.1).choose

/-- The midpoint at the target of an inner link. -/
def linkDstMid (a : N.InnerLink) : N.M := (N.link_dst a.val a.property.2).choose

/-- An inner link starts at its source middle. -/
theorem linkSrcMid_spec (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (a : N.InnerLink) :
    (N.linkNetwork P bexp cexp mark).src (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inr (N.linkSrcMid a)) :=
  Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap a.property.1).trans
    (N.link_src a.val a.property.1).choose_spec)

/-- An inner link ends at its target middle. -/
theorem linkDstMid_spec (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (a : N.InnerLink) :
    (N.linkNetwork P bexp cexp mark).dst (N.linkEdgeEquiv.symm (.inr a)) = .inr (.inr (N.linkDstMid a)) :=
  Option.some_injective _ ((SymPlGH.ApexCut.some_unwrap a.property.2).trans
    (N.link_dst a.val a.property.2).choose_spec)

/-- A colour is on the right shore exactly when it is a right colour. -/
theorem shoreSide_true_iff (z : Fin q ⊕ Fin q) : shoreSide z = true ↔ z.isRight = true := by
  rcases z with a | b <;> simp [shoreSide]

/-- A colour is on the left shore exactly when it is a left colour. -/
theorem shoreSide_false_iff (z : Fin q ⊕ Fin q) : shoreSide z = false ↔ z.isLeft = true := by
  rcases z with a | b <;> simp [shoreSide]

/-- **The tensor of the palette network at column colours of the ports.** -/
theorem linkNetwork_tensor (bexp : N.H → ℕ) (cexp : N.centres.Spoke → ℕ × ℕ)
    (mark : N.M → List (Fin P.leftFields.length)) (xp : Fin n → Fin q) :
    (N.linkNetwork P bexp cexp mark).tensor (fun i => .inr (xp i)) =
      ∑ cv : N.V → Fin q, ∑ cm : N.M → Fin q,
        (∏ h, P.block (cm (N.mid h)) (Sum.elim xp cv (N.halfEnd h)) ^ bexp h) *
        (∏ a : N.InnerLink, ∑ j, P.block (cm (N.linkSrcMid a)) j ^ (cexp a.val).1 *
          P.block (cm (N.linkDstMid a)) j ^ (cexp a.val).2) *
        ∏ μ, PlaneNetwork.markValue P false (mark μ) (.inl (cm μ)) := by
  -- the summand at a colouring by the two shores
  have edges (cv : N.V → Fin q) (cm : N.M → Fin q) :
      (∏ e : (N.linkNetwork P bexp cexp mark).E, PlaneNetwork.kindTable P ((N.linkNetwork P bexp cexp mark).kind e) ((N.linkNetwork P bexp cexp mark).side ((N.linkNetwork P bexp cexp mark).src e))
        (Sum.elim (fun i => (Sum.inr (xp i) : Fin q ⊕ Fin q)) (Sum.elim (fun v => .inr (cv v)) (fun μ => .inl (cm μ))) ((N.linkNetwork P bexp cexp mark).src e))
        (Sum.elim (fun i => (Sum.inr (xp i) : Fin q ⊕ Fin q)) (Sum.elim (fun v => .inr (cv v)) (fun μ => .inl (cm μ))) ((N.linkNetwork P bexp cexp mark).dst e))) =
      (∏ h, P.block (cm (N.mid h)) (Sum.elim xp cv (N.halfEnd h)) ^ bexp h) *
      ∏ a : N.InnerLink, ∑ j, P.block (cm (N.linkSrcMid a)) j ^ (cexp a.val).1 *
        P.block (cm (N.linkDstMid a)) j ^ (cexp a.val).2 := by
    rw [← N.linkEdgeEquiv.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun h _ => ?_
      rw [half_kind, half_src, half_dst]
      simp only [halfDst, halfEnd, oldVertex]
      rcases N.old h with i | v <;> rfl
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [link_kind, N.linkSrcMid_spec P bexp cexp mark a, N.linkDstMid_spec P bexp cexp mark a]
      rfl
  have marks (cv : N.V → Fin q) (cm : N.M → Fin q) :
      (∏ w : N.V ⊕ N.M, PlaneNetwork.markValue P ((N.linkNetwork P bexp cexp mark).side (.inr w)) ((N.linkNetwork P bexp cexp mark).marks w)
        (Sum.elim (fun v => .inr (cv v)) (fun μ => .inl (cm μ)) w)) =
      ∏ μ, PlaneNetwork.markValue P false (mark μ) (.inl (cm μ)) := by
    rw [Fintype.prod_sum_type]
    exact (congrArg (· * _) (Finset.prod_eq_one fun v _ => rfl)).trans (one_mul _)
  have typed : ∀ i, shoreSide ((Sum.inr (xp i) : Fin q ⊕ Fin q)) = (N.linkNetwork P bexp cexp mark).side (.inl i) := fun _ => rfl
  have ind (cV : N.V → Fin q ⊕ Fin q) (cM : N.M → Fin q ⊕ Fin q) :
      (∏ w : N.V ⊕ N.M, if shoreSide (Sum.elim cV cM w) = (N.linkNetwork P bexp cexp mark).side (.inr w) then (1 : P.field.K) else 0) =
        (∏ v, if (cV v).isRight then (1 : P.field.K) else 0) *
          ∏ μ, if (cM μ).isLeft then (1 : P.field.K) else 0 := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun v _ => ?_
      change (if shoreSide (cV v) = true then (1 : P.field.K) else 0) = _
      simp only [shoreSide_true_iff]
    · refine Finset.prod_congr rfl fun μ _ => ?_
      change (if shoreSide (cM μ) = false then (1 : P.field.K) else 0) = _
      simp only [shoreSide_false_iff]
  change (if ∀ i, shoreSide ((Sum.inr (xp i) : Fin q ⊕ Fin q)) = (N.linkNetwork P bexp cexp mark).side (.inl i) then _ else _) = _
  rw [ite_eq_left typed]
  have key : ∀ (inst : Fintype (N.V ⊕ N.M → Fin q ⊕ Fin q)) (F : (N.V ⊕ N.M → Fin q ⊕ Fin q) → P.field.K),
      @Finset.sum _ _ _ (@Finset.univ _ inst) F =
        ∑ cV : N.V → Fin q ⊕ Fin q, ∑ cM : N.M → Fin q ⊕ Fin q, F (Sum.elim cV cM) := by
    intro inst F
    rw [Subsingleton.elim inst inferInstance, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow N.V N.M (Fin q ⊕ Fin q)) _ _
      (fun c => by congr 1; funext w; cases w <;> rfl)
  refine (key _ _).trans ?_
  let T' (cV : N.V → Fin q ⊕ Fin q) (cM : N.M → Fin q ⊕ Fin q) : P.field.K :=
    (∏ e : (N.linkNetwork P bexp cexp mark).E, PlaneNetwork.kindTable P ((N.linkNetwork P bexp cexp mark).kind e)
      ((N.linkNetwork P bexp cexp mark).side ((N.linkNetwork P bexp cexp mark).src e))
      (Sum.elim (fun i => (Sum.inr (xp i) : Fin q ⊕ Fin q)) (Sum.elim cV cM) ((N.linkNetwork P bexp cexp mark).src e))
      (Sum.elim (fun i => (Sum.inr (xp i) : Fin q ⊕ Fin q)) (Sum.elim cV cM) ((N.linkNetwork P bexp cexp mark).dst e))) *
    ∏ w : N.V ⊕ N.M, PlaneNetwork.markValue P ((N.linkNetwork P bexp cexp mark).side (.inr w))
      ((N.linkNetwork P bexp cexp mark).marks w) (Sum.elim cV cM w)
  calc _ = ∑ cV : N.V → Fin q ⊕ Fin q, ∑ cM : N.M → Fin q ⊕ Fin q,
        (∏ v, if (cV v).isRight then (1 : P.field.K) else 0) *
          ((∏ μ, if (cM μ).isLeft then (1 : P.field.K) else 0) * T' cV cM) :=
        Finset.sum_congr rfl fun cV _ => Finset.sum_congr rfl fun cM _ => by
          rw [← mul_assoc, ← ind cV cM]
          simp only [T']
          ring
    _ = ∑ cv : N.V → Fin q, ∑ cm : N.M → Fin q,
        T' (fun v => .inr (cv v)) (fun μ => .inl (cm μ)) := by
        simp only [← Finset.mul_sum]
        rw [sum_allRight]
        refine Finset.sum_congr rfl fun cv _ => ?_
        rw [sum_allLeft]
    _ = _ := by
        refine Finset.sum_congr rfl fun cv _ => Finset.sum_congr rfl fun cm _ => ?_
        simp only [T']
        rw [edges cv cm, marks cv cm]

end FieldNetwork

end SymPlGH.Structure.Primary
