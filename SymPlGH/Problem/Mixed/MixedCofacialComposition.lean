module

public import SymPlGH.Problem.Mixed.MixedCofacialNetwork
public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations
public import PlanarHom.TwoTerminalParallelStrip
public import PlanarHom.TwoTerminalSeriesStrip

/-!
# Gluing two cofacial mixed incidence networks

Parallel composition identifies both variable ports. Series
composition sums the colour at one new interior variable. The
ternary centres stay private and keep their literal slot orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.MixedTriangles.TwoTerminalNetwork

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical BigOperators Matrix

variable {I E R J L S : Type}

/-- The parallel composition of two networks. -/
def parallel (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S) :
    TwoTerminalNetwork (I ⊕ J) (E ⊕ L) (R ⊕ S) :=
  ⟨N.binary.parallel H.binary,
    Sum.elim (fun r i => parallelLeft (N.ports r i)) (fun s i => parallelRight (H.ports s i))⟩

/-- The series composition of two networks. -/
def series (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S) :
    TwoTerminalNetwork (PUnit ⊕ (I ⊕ J)) (E ⊕ L) (R ⊕ S) :=
  ⟨N.binary.series H.binary,
    Sum.elim (fun r i => seriesLeft (N.ports r i)) (fun s i => seriesRight (H.ports s i))⟩

private def mergeOccurrences :
    IncidenceEdge E R ⊕ IncidenceEdge L S ≃ IncidenceEdge (E ⊕ L) (R ⊕ S) :=
  (Equiv.sumSumSumComm E (R × Fin 3) L (S × Fin 3)).trans
    ((Equiv.refl (E ⊕ L)).sumCongr (Equiv.sumProdDistrib R S (Fin 3)).symm)

private theorem planar_of_portEquiv {A X B Y : Type}
    {G : TwoTerminal A X} {H : TwoTerminal B Y}
    (e : IncidenceEquiv G H) (keeps : ∀ b, e.vertex (.inl b) = .inl b)
    (plane : PlanarEdgeGadget G) : PlanarEdgeGadget H := by
  obtain ⟨d, outer⟩ := plane
  refine ⟨d.transport e, ?_⟩
  simpa only [keeps] using
    (d.outerCofacial_transport_iff e (.inl false) (.inl true)).mpr outer

variable [Finite I] [Finite E] [Finite R] [Finite J] [Finite L] [Finite S] in
/-- Parallel composition of planar networks is planar. -/
theorem parallel_planar (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S)
    (nPlane : PlanarEdgeGadget N.incidenceGadget) (hPlane : PlanarEdgeGadget H.incidenceGadget) :
    PlanarEdgeGadget (N.parallel H).incidenceGadget := by
  let vertices := (Equiv.refl Bool).sumCongr (Equiv.sumSumSumComm I R J S)
  have left (v : Bool ⊕ I) : vertices (parallelLeft (Equiv.sumAssoc Bool I R (.inl v))) =
      Equiv.sumAssoc Bool (I ⊕ J) (R ⊕ S) (.inl (parallelLeft v)) := by
    rcases v with b | i <;> rfl
  have right (v : Bool ⊕ J) : vertices (parallelRight (Equiv.sumAssoc Bool J S (.inl v))) =
      Equiv.sumAssoc Bool (I ⊕ J) (R ⊕ S) (.inl (parallelRight v)) := by
    rcases v with b | j <;> rfl
  let compare : IncidenceEquiv (N.incidenceGadget.parallel H.incidenceGadget) (N.parallel H).incidenceGadget :=
    ⟨vertices, mergeOccurrences, by
      rintro ((e | ⟨r,i⟩) | (f | ⟨s,j⟩))
      · exact (left (N.binary.src e)).symm
      · exact (left (N.ports r i)).symm
      · exact (right (H.binary.src f)).symm
      · exact (right (H.ports s j)).symm, by
      rintro ((e | ⟨r,i⟩) | (f | ⟨s,j⟩))
      · exact (left (N.binary.dst e)).symm
      · rfl
      · exact (right (H.binary.dst f)).symm
      · rfl⟩
  exact planar_of_portEquiv compare (fun _ => rfl) (nPlane.parallel hPlane)

variable [Finite I] [Finite E] [Finite R] [Finite J] [Finite L] [Finite S] in
/-- Series composition of planar networks is planar. -/
theorem series_planar (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S)
    (nPlane : PlanarEdgeGadget N.incidenceGadget) (hPlane : PlanarEdgeGadget H.incidenceGadget) :
    PlanarEdgeGadget (N.series H).incidenceGadget := by
  let inner := ((Equiv.refl (PUnit : Type)).sumCongr (Equiv.sumSumSumComm I R J S)).trans
    (Equiv.sumAssoc (PUnit : Type) (I ⊕ J) (R ⊕ S)).symm
  let vertices := (Equiv.refl Bool).sumCongr inner
  have left (v : Bool ⊕ I) : vertices (seriesLeft (Equiv.sumAssoc Bool I R (.inl v))) =
      Equiv.sumAssoc Bool (PUnit ⊕ (I ⊕ J)) (R ⊕ S) (.inl (seriesLeft v)) := by
    rcases v with b | i
    · cases b <;> rfl
    · rfl
  have right (v : Bool ⊕ J) : vertices (seriesRight (Equiv.sumAssoc Bool J S (.inl v))) =
      Equiv.sumAssoc Bool (PUnit ⊕ (I ⊕ J)) (R ⊕ S) (.inl (seriesRight v)) := by
    rcases v with b | j
    · cases b <;> rfl
    · rfl
  let compare : IncidenceEquiv (N.incidenceGadget.series H.incidenceGadget) (N.series H).incidenceGadget :=
    ⟨vertices, mergeOccurrences, by
      rintro ((e | ⟨r,i⟩) | (f | ⟨s,j⟩))
      · exact (left (N.binary.src e)).symm
      · exact (left (N.ports r i)).symm
      · exact (right (H.binary.src f)).symm
      · exact (right (H.ports s j)).symm, by
      rintro ((e | ⟨r,i⟩) | (f | ⟨s,j⟩))
      · exact (left (N.binary.dst e)).symm
      · rfl
      · exact (right (H.binary.dst f)).symm
      · rfl⟩
  exact planar_of_portEquiv compare (fun _ => rfl) (nPlane.series hPlane)

section Values

variable {C K : Type} [Fintype C] [CommSemiring K]
  [Fintype I] [Fintype E] [Fintype R] [Fintype J] [Fintype L] [Fintype S]

/-- The signature of a parallel composite network is the product of the signatures. -/
theorem signature_parallel (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S)
    (M : E → Matrix C C K) (B : L → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (D : S → (Fin 3 → C) → K) :
    (N.parallel H).signature (Sum.elim M B) (Sum.elim A D) =
      N.signature M A ⊙ H.signature B D := by
  funext x y
  simp only [signature, Matrix.hadamard_apply]
  rw [sum_colorings_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fintype.prod_sum_type, parallel, TwoTerminal.parallel, Sum.elim_inl, Sum.elim_inr,
    Function.comp_def, extend_parallelLeft, extend_parallelRight]
  ac_rfl

/-- The signature of the series composition of two two-terminal networks is the product of their
    signatures. -/
theorem signature_series (N : TwoTerminalNetwork I E R) (H : TwoTerminalNetwork J L S)
    (M : E → Matrix C C K) (B : L → Matrix C C K)
    (A : R → (Fin 3 → C) → K) (D : S → (Fin 3 → C) → K) :
    (N.series H).signature (Sum.elim M B) (Sum.elim A D) =
      N.signature M A * H.signature B D := by
  funext x y
  simp only [signature, Matrix.mul_apply]
  rw [sum_colorings_sum]
  calc
    _ = ∑ k : C, ∑ σ : I ⊕ J → C,
        (∏ e : E ⊕ L, (Sum.elim M B) e
          (extend x y (Sum.elim (fun _ => k) σ) ((N.series H).binary.src e))
          (extend x y (Sum.elim (fun _ => k) σ) ((N.series H).binary.dst e))) *
          ∏ r : R ⊕ S, (Sum.elim A D) r
            (extend x y (Sum.elim (fun _ => k) σ) ∘ (N.series H).ports r) := by
      apply Finset.sum_equiv (Equiv.funUnique (PUnit : Type) C) (fun _ => by simp)
      intro junction _
      have fixed : (fun _ : PUnit => (Equiv.funUnique (PUnit : Type) C) junction) = junction := by
        funext u
        cases u
        rfl
      rw [fixed]
      exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      let f (u : I → C) := (∏ e, M e (extend x k u (N.binary.src e)) (extend x k u (N.binary.dst e))) *
        ∏ r, A r (extend x k u ∘ N.ports r)
      let g (v : J → C) := (∏ e, B e (extend k y v (H.binary.src e)) (extend k y v (H.binary.dst e))) *
        ∏ r, D r (extend k y v ∘ H.ports r)
      change _ = (∑ u, f u) * ∑ v, g v
      calc
        _ = ∑ p : (I → C) × (J → C), f p.1 * g p.2 := by
          apply Finset.sum_equiv (Equiv.sumArrowEquivProdArrow I J C) (fun _ => by simp)
          intro σ _
          change _ = f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)
          simp only [Fintype.prod_sum_type, series, TwoTerminal.series, Sum.elim_inl, Sum.elim_inr,
            extend_seriesLeft, extend_seriesRight, f, g, Function.comp_def]
          ac_rfl
        _ = _ := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          simp only [Finset.mul_sum]

end Values

end SymPlGH.MixedTriangles.TwoTerminalNetwork

namespace SymPlGH.MixedTriangles.PlacedBinaryValue

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal PlanarHom.Complexity.MixedCode
open scoped Classical BigOperators Matrix

variable {C K : Type} [Fintype C] [Field K]
  {neutral : Set (Matrix C C K)} {ternary : Set ((Fin 3 → C) → K)} {A B : Matrix C C K}

/-- Entrywise products of placed binary values are placed binary values. -/
theorem hadamard (a : PlacedBinaryValue neutral ternary A) (b : PlacedBinaryValue neutral ternary B) :
    PlacedBinaryValue neutral ternary (A ⊙ B) := by
  obtain ⟨I, E, R, _, _, _, N, planN, M, T, c, binariesN, ternariesN, rfl⟩ := a.exists_network
  obtain ⟨J, L, S, _, _, _, H, planH, P, U, d, binariesH, ternariesH, rfl⟩ := b.exists_network
  have graph := of_network (N.parallel H) (N.parallel_planar H planN planH) (Sum.elim M P) (Sum.elim T U)
    (Sum.rec binariesN binariesH) (Sum.rec ternariesN ternariesH) (c * d)
  rw [N.signature_parallel] at graph
  convert graph using 1
  funext x y
  simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul, Units.val_mul]
  ring

/-- Matrix products of placed binary values are placed binary values. -/
theorem mul (a : PlacedBinaryValue neutral ternary A) (b : PlacedBinaryValue neutral ternary B) :
    PlacedBinaryValue neutral ternary (A * B) := by
  obtain ⟨I, E, R, _, _, _, N, planN, M, T, c, binariesN, ternariesN, rfl⟩ := a.exists_network
  obtain ⟨J, L, S, _, _, _, H, planH, P, U, d, binariesH, ternariesH, rfl⟩ := b.exists_network
  have graph := of_network (N.series H) (N.series_planar H planN planH) (Sum.elim M P) (Sum.elim T U)
    (Sum.rec binariesN binariesH) (Sum.rec ternariesN ternariesH) (c * d)
  rw [N.signature_series] at graph
  convert graph using 1
  funext x y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Units.val_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Unit multiples of placed binary values are placed binary values. -/
theorem unit_smul (a : PlacedBinaryValue neutral ternary A) (c : Kˣ) :
    PlacedBinaryValue neutral ternary ((c : K) • A) := by
  obtain ⟨b, t, M, T, allowM, allowT, g, pin, valid, drawing, d, outer, exactValue⟩ := a
  refine ⟨b, t, M, T, allowM, allowT, g, pin, valid, drawing, c * d, outer, ?_⟩
  rw [exactValue, smul_smul, Units.val_mul]

/-- Only the exposed pins exchange names. No ternary port changes
its direction or its argument in the table. -/
theorem transpose (a : PlacedBinaryValue neutral ternary A) :
    PlacedBinaryValue neutral ternary Aᵀ := by
  obtain ⟨b, t, M, T, allowM, allowT, g, pin, valid, drawing, c, outer, rfl⟩ := a
  let swap := Equiv.swap false true
  let flipped := swap.toEmbedding.trans pin
  have chart (q : Bool) : flipped q = pin (!q) := by
    cases q <;> simp [flipped, swap]
  have cofacial : drawing.OuterCofacial (.inl (flipped false)) (.inl (flipped true)) := by
    first | rw [chart, chart] | (rw [chart]; dsimp only; rw [chart])
    exact outer.symm
  refine ⟨b, t, M, T, allowM, allowT, g, flipped, valid, drawing, c, cofacial, ?_⟩
  have pins (x y : C) (σ : Fin g.vertices → C) :
      (∀ q, σ (pin q) = pairPins y x q) ↔ ∀ q, σ (flipped q) = pairPins x y q := by
    constructor
    · intro h q
      cases q
      · simpa only [chart, Bool.not_false, Bool.not_true, pairPins, Bool.false_eq_true, ite_false, ite_true] using h true
      · simpa only [chart, Bool.not_false, Bool.not_true, pairPins, Bool.false_eq_true, ite_false, ite_true] using h false
    · intro h q
      cases q
      · simpa only [chart, Bool.not_false, Bool.not_true, pairPins, Bool.false_eq_true, ite_false, ite_true] using h true
      · simpa only [chart, Bool.not_false, Bool.not_true, pairPins, Bool.false_eq_true, ite_false, ite_true] using h false
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply]
  congr 1
  change g.pinnedValue M T pin (pairPins y x) = g.pinnedValue M T flipped (pairPins x y)
  unfold Code.pinnedValue
  apply Finset.sum_congr rfl
  intro σ _
  rw [pins]

/-- A graph with only binary labels is a mixed incidence witness
with an empty list of ternaries. -/
theorem of_binary (a : PlanarBinaryGraphValue neutral A) :
    PlacedBinaryValue neutral ternary A := by
  obtain ⟨I, E, _, _, G, plane, M, placed, c, rfl⟩ := a
  let N : TwoTerminalNetwork I E Empty := ⟨G, Empty.elim⟩
  let compare : IncidenceEquiv G N.incidenceGadget :=
    ⟨(Equiv.refl Bool).sumCongr (Equiv.sumEmpty I Empty).symm,
      (Equiv.sumEmpty E (Empty × Fin 3)).symm,
      fun e => by
        rcases src : G.src e with x | i <;>
          simp [N, TwoTerminalNetwork.incidenceGadget, TwoTerminalNetwork.incidence,
            incidenceGraph, MultiGraph.reindex, src],
      fun e => by
        rcases dst : G.dst e with x | i <;>
          simp [N, TwoTerminalNetwork.incidenceGadget, TwoTerminalNetwork.incidence,
            incidenceGraph, MultiGraph.reindex, dst]⟩
  have drawn := TwoTerminalNetwork.planar_of_portEquiv compare (fun _ => rfl) plane
  have valued : N.signature M (Empty.elim : Empty → (Fin 3 → C) → K) =
      coloredSignature G M (fun _ => 1) := by
    funext x y
    simp only [N, TwoTerminalNetwork.signature, coloredSignature, Fintype.prod_empty,
      Finset.prod_const_one, mul_one, one_mul]
  exact valued ▸ of_network N drawn M Empty.elim placed (fun x => x.elim) c

/-- The all-ones matrix is a placed binary value. -/
theorem ones : PlacedBinaryValue neutral ternary (fun _ _ => 1) := by
  apply of_binary
  refine ⟨Empty, Fin 0, inferInstance, inferInstance, TwoTerminal.parallelEdges 0,
    TwoTerminal.StripDrawing.parallelEdges_planarEdgeGadget 0, Fin.elim0, fun e => e.elim0, 1, ?_⟩
  funext x y
  simp [coloredSignature]

end SymPlGH.MixedTriangles.PlacedBinaryValue
