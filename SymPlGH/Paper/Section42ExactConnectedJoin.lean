module

public import SymPlGH.Paper.Section42ExactConnectedConnector
public import SymPlGH.Paper.Section42ExactConnectedDrop
public import SymPlGH.Problem.Marked.MarkedSeamCurrent
public import SymPlGH.Problem.Marked.MarkedBoundarySeamValue

/-!
# Two terminals in different components are joined (Section 42.2)

The proof that the certificate of Theorem 42.2 is exact: "Two terminals in different components are joined through
a new right vertex, by `ℓ` parallel edges each; the new vertex has the degree `2ℓ` and the empty list of weights, the
entries of `C` are `ℓ`th roots of unity, and so the value is multiplied by `n`. The degrees of the terminals remain
multiples of `ℓ`."

Here the two terminals of a gadget `G` with two left terminals, without weights and of degrees divisible by the left
order, are closed against the two terminals `s₀, s₁` of the joining gadget (`joinGadget`, at a multiple `m` of the
orders); its terminals `k₀, k₁`, of degree `m`, become the terminals (`joinTwo`). The joining gadget passes the colours
of `s₀, s₁` to `k₁, k₀` with the factor `n⁵`, so the value is `n⁵` times the value of `G` (`tensor_joinTwo`); its graph
is connected and meets both terminals of `G`, so when every vertex of `G` is joined to a terminal the result is
connected (`joinTwo_connected`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section42

open SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget SymPlGH.Algorithm.Pfaffian
open PlanarCounting.Statement (toPlanarHomGraph)
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The first component of the current of a terminal without weights, of degree divisible by the left order. -/
theorem portCurrent_fst_eq_zero {n : ℕ} {word : Fin n → Bool} (G : ResidueBoundaryGadget R word)
    (hG : G.UnmarkedTerminals) (i : Fin n)
    (h : R.leftOrder ∣ boundaryVertexDegree G.input.graph.val (G.ports i)) : (G.portCurrent i).1 = 0 := by
  unfold portCurrent ResiduePalette.vertexCurrent ResiduePalette.currentAt
  have hm : (Sum.elim G.input.leftMarks (fun _ => []) (G.ports i)).map R.left_grade = [] := by
    rcases hp : G.ports i with v | v
    · simp [hG.1 v ⟨i, hp⟩]
    · rfl
  simp only [hm, List.sum_nil]
  rw [Nat.cast_zero, sub_zero]
  exact (ZMod.natCast_eq_zero_iff _ _).2 h

variable (R) (per : ℕ) (hper : 2 ≤ per) (hl : R.leftOrder ∣ per) (hr : R.rightOrder ∣ per)

/-- The word of the joined gadget. -/
abbrev joinWord : Fin (0 + 2) → Bool := boundarySeamWord (fun _ : Fin (0 + 2) => false) (fun _ : Fin (2 + 2) => false)

theorem joinWord_eq : joinWord = fun _ : Fin 2 => false := by
  funext i
  fin_cases i <;> rfl

include hl in
/-- The seam law: the closed pairs of terminals have neutral currents. -/
theorem joinTwo_law (G : ResidueBoundaryGadget R (fun _ : Fin (0 + 2) => false)) (hcur : ∀ i, (G.portCurrent i).1 = 0) :
    G.MarkedSeamLaw (joinGadget R per hper hr) := by
  refine G.markedSeamLaw_of_portCurrents (joinGadget R per hper hr) fun j => ?_
  change (G.portCurrent _ + (joinGadget R per hper hr).portCurrent _).1 = 0
  rw [Prod.fst_add, hcur,
    portCurrent_fst_eq_zero _ (joinGadget_unmarked R per hper hr) _
      (hl.trans (joinGadget_dvd_degree R per hper hr _)), add_zero]

/-- **The joined gadget**: the two terminals of `G` closed against the terminals `s₀, s₁` of the joining gadget. -/
def joinTwo (G : ResidueBoundaryGadget R (fun _ : Fin (0 + 2) => false)) (hcur : ∀ i, (G.portCurrent i).1 = 0) :
    ResidueBoundaryGadget R joinWord :=
  G.joinMarkedSeam (joinGadget R per hper hr) (fun _ => rfl) (joinTwo_law R per hper hl hr G hcur)

theorem append_nil_left {α : Type} (f : Fin 0 → α) (z : Fin 2 → α) : Fin.append f z = z := by
  funext i
  fin_cases i <;> rfl

theorem exists_inl_of_typed {n : ℕ} (c : Fin n → Fin l ⊕ Fin r) (h : ∀ i, shoreSide (c i) = false) :
    ∃ x : Fin n → Fin l, c = fun i => .inl (x i) := by
  refine ⟨fun i => (c i).elim id (fun _ => (by
    have := h i
    rcases hc : c i with a | a
    · exact a
    · rw [hc] at this; cases this)), funext fun i => ?_⟩
  have := h i
  rcases hc : c i with a | a
  · simp [hc]
  · rw [hc] at this; cases this

/-- **The value of the joined gadget** is `n⁵` times the value of `G`. -/
theorem tensor_joinTwo (G : ResidueBoundaryGadget R (fun _ : Fin (0 + 2) => false)) (hcur : ∀ i, (G.portCurrent i).1 = 0)
    (hroot : ∀ a y, P.block a y ^ per = 1)
    (hrow : ∀ a b, ∑ y, P.block a y * P.block b y ^ (per - 1) = if a = b then (r : P.field.K) else 0)
    (c : Fin (0 + 2) → Fin l ⊕ Fin r) :
    (joinTwo R per hper hl hr G hcur).tensor c = (r : P.field.K) ^ 5 * G.tensor c := by
  unfold joinTwo
  rw [joinMarkedSeam_tensor, boundarySeamContraction]
  simp only [append_nil_left]
  by_cases typed : ∀ i, shoreSide (c i) = false
  · obtain ⟨x, rfl⟩ := exists_inl_of_typed c typed
    rw [Finset.sum_eq_single (fun i => .inl (x i))]
    · have e : (Fin.append (fun j : Fin 2 => (Sum.inl (x (Fin.natAdd 0 j.rev)) : Fin l ⊕ Fin r))
          (fun i => .inl (x i))) = fun i => .inl (![x 1, x 0, x 0, x 1] i) := by
        funext i
        fin_cases i <;> rfl
      rw [e, tensor_joinGadget R per hper hr hroot hrow]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
      ring
    · intro z _ hz
      by_cases tz : ∀ i, shoreSide (z i) = false
      · obtain ⟨y, rfl⟩ := exists_inl_of_typed z tz
        have e : (Fin.append (fun j : Fin 2 => (Sum.inl (x (Fin.natAdd 0 j.rev)) : Fin l ⊕ Fin r))
            (fun i => .inl (y i))) = fun i => .inl (![x 1, x 0, y 0, y 1] i) := by
          funext i
          fin_cases i <;> rfl
        rw [e, tensor_joinGadget R per hper hr hroot hrow]
        have hne : ¬ (x 1 = y 1 ∧ x 0 = y 0) := by
          rintro ⟨h1, h0⟩
          apply hz
          funext i
          fin_cases i
          · simp [h0]
          · simp [h1]
        by_cases h1 : x 1 = y 1
        · have h0 : x 0 ≠ y 0 := fun h0 => hne ⟨h1, h0⟩
          simp [h0]
        · simp [h1]
      · have : G.tensor z = 0 := by
          unfold ResidueBoundaryGadget.tensor
          rw [ite_eq_right tz]
        rw [this, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : G.tensor c = 0 := by
      unfold ResidueBoundaryGadget.tensor
      rw [ite_eq_right typed]
    rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun z _ => ?_
    have : (joinGadget R per hper hr).tensor (Fin.append (fun j : Fin 2 => c (Fin.natAdd 0 j.rev)) z) = 0 := by
      unfold ResidueBoundaryGadget.tensor
      rw [ite_eq_right]
      intro hall
      apply typed
      intro i
      fin_cases i
      · exact hall 1
      · exact hall 0
    rw [this, mul_zero]

/-! ### The terminals of the joined gadget -/

section Terminals

variable (G : ResidueBoundaryGadget R (fun _ : Fin (0 + 2) => false)) (hcur : ∀ i, (G.portCurrent i).1 = 0)

/-- The kept terminal `k` of the joined gadget is the terminal `k.rev` of the joining gadget. -/
theorem joinTwo_kept (k : Fin (0 + 2)) :
    ∃ i : Fin 2, k = Fin.natAdd 0 i ∧
      (ResidueBoundaryGadget.seamPiece (a := 0) (b := 2) (joinTwo R per hper hl hr G hcur)).degree (.inr (.inl i)) =
        (joinGadget R per hper hr).seamPiece.degree (.inl i.rev) ∧
      ResidueBoundaryGadget.seamPieceLeftRows (a := 0) (b := 2) (joinTwo R per hper hl hr G hcur) (.inr (.inl i)) =
        (joinGadget R per hper hr).seamPieceLeftRows (.inl i.rev) ∧
      ResidueBoundaryGadget.seamPieceRightRows (a := 0) (b := 2) (joinTwo R per hper hl hr G hcur) (.inr (.inl i)) =
        (joinGadget R per hper hr).seamPieceRightRows (.inl i.rev) := by
  refine ⟨⟨k.val, by omega⟩, Fin.ext (by simp), ?_⟩
  exact G.joinMarkedSeam_keptRight (joinGadget R per hper hr) (fun _ => rfl)
    (joinTwo_law R per hper hl hr G hcur) _

/-- The terminals of the joined gadget have the degree `m`. -/
theorem joinTwo_portDegree (k : Fin (0 + 2)) :
    boundaryVertexDegree (joinTwo R per hper hl hr G hcur).input.graph.val
      ((joinTwo R per hper hl hr G hcur).ports k) = per := by
  obtain ⟨i, rfl, hdeg, -, -⟩ := joinTwo_kept R per hper hl hr G hcur k
  rw [seamPiece_degree, seamPieceNumber_shared, seamPiece_degree, seamPieceNumber_kept] at hdeg
  rw [hdeg, joinGadget_leftDegree]
  simp

/-- The terminals of the joined gadget carry no weights. -/
theorem joinTwo_unmarkedTerminals : (joinTwo R per hper hl hr G hcur).UnmarkedTerminals := by
  have hH : ∀ v, (joinGadget R per hper hr).seamPieceLeftRows v = [] ∧
      (joinGadget R per hper hr).seamPieceRightRows v = [] := by
    intro v
    unfold seamPieceLeftRows seamPieceRightRows
    rcases (joinGadget R per hper hr).seamPieceNumber v with x | x <;> exact ⟨rfl, rfl⟩
  constructor
  · rintro v ⟨k, hk⟩
    obtain ⟨i, rfl, -, hl', -⟩ := joinTwo_kept R per hper hl hr G hcur k
    rw [(hH _).1] at hl'
    unfold seamPieceLeftRows at hl'
    rw [seamPieceNumber_shared, hk] at hl'
    exact hl'
  · rintro v ⟨k, hk⟩
    obtain ⟨i, rfl, -, -, hr'⟩ := joinTwo_kept R per hper hl hr G hcur k
    rw [(hH _).2] at hr'
    unfold seamPieceRightRows at hr'
    rw [seamPieceNumber_shared, hk] at hr'
    exact hr'

end Terminals

/-! ### The joined gadget is connected -/

/-- A walk is carried along a map of vertices and edges that keeps the ends. -/
theorem eqvGen_map {V W E F : Type*} {s t : E → V} {s' t' : F → W} (φ : V → W) (ψ : E → F)
    (hs : ∀ e, s' (ψ e) = φ (s e)) (ht : ∀ e, t' (ψ e) = φ (t e)) {a b : V}
    (h : Relation.EqvGen (EndpointStep s t) a b) : Relation.EqvGen (EndpointStep s' t') (φ a) (φ b) := by
  induction h with
  | rel x y st =>
    obtain ⟨e, rfl, rfl⟩ := st
    exact .rel _ _ ⟨ψ e, hs e, ht e⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

section Connected

variable (G : ResidueBoundaryGadget R (fun _ : Fin (0 + 2) => false)) (hcur : ∀ i, (G.portCurrent i).1 = 0)

/-- **The joined gadget is connected** when every vertex of `G` is joined to a terminal of `G`. -/
theorem joinTwo_connected
    (hreach : ∀ v : ShoreVertices G.input.graph.val, ∃ i, Relation.EqvGen
      (EndpointStep (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)).src
        (G.input.graph.val.toGraph (Classical.choose G.input.graph.property)).dst) v (G.ports i)) :
    (joinTwo R per hper hl hr G hcur).GraphConnected := by
  let H := joinGadget R per hper hr
  let SG := ResidueBoundaryGadget.markedSeamGraph (a := 0) (b := 2) (c := 2) G H
  let O := ResidueBoundaryGadget.markedSeamOccurrence (a := 0) (b := 2) (c := 2) G H (fun _ => rfl)
  let t : G.MarkedSeamVertex H := seamRight (H.seamPieceNumber.symm (.inr (4 : Fin 5)))
  have right : ∀ y : H.SeamPieceVertex (a := 2) (b := 2),
      Relation.EqvGen (EndpointStep SG.src SG.dst) (seamRight y) t := by
    intro y
    have hc := joinGadget_connected R per hper hr (H.seamPieceNumber (a := 2) (b := 2) y) (.inr (4 : Fin 5))
    have m := eqvGen_map (s' := SG.src) (t' := SG.dst)
      (fun v => seamRight (a := 0) ((H.seamPieceNumber (a := 2) (b := 2)).symm v)) Sum.inr
      (fun e => by
        change seamRight (H.seamPiece.src e) = _
        congr 1)
      (fun e => by
        change seamRight (H.seamPiece.dst e) = _
        congr 1) hc
    simpa only [Equiv.symm_apply_apply] using m
  have left : ∀ x : G.SeamPieceVertex (a := 0) (b := 2),
      Relation.EqvGen (EndpointStep SG.src SG.dst) (seamLeft x) t := by
    intro x
    obtain ⟨i, w⟩ := hreach (G.seamPieceNumber (a := 0) (b := 2) x)
    have m := eqvGen_map (s' := SG.src) (t' := SG.dst)
      (fun v => seamLeft (c := 2) (W := H.PrivateVertex) ((G.seamPieceNumber (a := 0) (b := 2)).symm v)) Sum.inl
      (fun e => by
        change seamLeft (G.seamPiece.src e) = _
        congr 1)
      (fun e => by
        change seamLeft (G.seamPiece.dst e) = _
        congr 1) w
    simp only [Equiv.symm_apply_apply] at m
    have hi : G.ports i = G.seamPieceNumber (a := 0) (b := 2) (.inr (.inl ⟨i.val, by omega⟩)) := by
      rw [seamPieceNumber_shared]
      congr 1
      exact Fin.ext (by simp)
    rw [hi, Equiv.symm_apply_apply] at m
    exact m.trans _ _ _ (right (.inr (.inl _)))
  have all : ∀ p : G.MarkedSeamVertex H, Relation.EqvGen (EndpointStep SG.src SG.dst) p t := by
    rintro (i | (j | (v | w)))
    · have e : (Sum.inl i : G.MarkedSeamVertex H) = seamRight (.inl (Fin.cast (by omega) i).rev) := by
        change Sum.inl i = Sum.inl (Fin.natAdd 0 (Fin.cast (by omega) i).rev.rev)
        congr 1
        exact Fin.ext (by simp)
      rw [e]
      exact right _
    · exact right (.inr (.inl j))
    · exact left (.inr (.inr v))
    · exact right (.inr (.inr w))
  intro v w
  have tr : ∀ p, Relation.EqvGen
      (EndpointStep ((joinTwo R per hper hl hr G hcur).input.graph.val.toGraph
        (Classical.choose (joinTwo R per hper hl hr G hcur).input.graph.property)).src
        ((joinTwo R per hper hl hr G hcur).input.graph.val.toGraph
        (Classical.choose (joinTwo R per hper hl hr G hcur).input.graph.property)).dst)
      (O.vertexNumber p) (O.vertexNumber t) :=
    fun p => eqvGen_map O.vertexNumber O.edgeNumber (fun e => O.numbering.src_eq e)
      (fun e => O.numbering.dst_eq e) (all p)
  obtain ⟨p, rfl⟩ := O.vertexNumber.surjective v
  obtain ⟨p', rfl⟩ := O.vertexNumber.surjective w
  exact (tr p).trans _ _ _ (.symm _ _ (tr p'))

end Connected

end SymPlGH.Paper.Section42
