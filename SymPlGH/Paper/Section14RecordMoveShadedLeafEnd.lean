module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafFinalContent
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDepths

/-!
# The shaded doubled leaf: a failing box test, and the final digon (Lemma 14.9(b) with Lemma 14.22, proof of Lemma
14.23)

When a box test of the shaded doubled leaf returns `none`, the closed tree it tests has the value `0`, and so has the
instance (`SlAt.value_zero_of_none`). In the final digon the record after the move is closed: it describes the end
strip of the state after the move, its one face carrying the content of the closed diagram, and it is a record of the
run at exponent `q - 1` with the numbers of a move (`SlAt.holds_final`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Op

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **The shaded doubled leaf returns `none`** exactly when the box test of the closed tree of the leaf does, or, in
the final digon, that of the closed tree of the hub. -/
theorem shadedLeafOpAt_none (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
    (scale : ℕ → ℕ) {r : Record} {d : ℕ} (h : shadedLeafOpAt ops test scale r d = none) :
    test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = none ∨
      (r.graph.slFinal d = true ∧ test (!r.graph.slSide d, r.slHubTree d, r.slProgram d) = none) := by
  unfold shadedLeafOpAt at h
  dsimp only at h
  split at h
  · rename_i hN
    exact .inl hN
  · rename_i N hN
    split at h
    · rename_i hfin
      split at h
      · rename_i hN'
        exact .inr ⟨hfin, hN'⟩
      · cases h
    · cases h

end Op

/-- The case of the shaded doubled leaf is a black leaf petal. -/
theorem SLCase.Valid.bl {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {st : OState D} {c y : D}
    {k : SLCase D} (h : SLCase.Valid Kt st c y k) : BLBase k.S₀ k.pl k.s := by
  cases h with
  | lx pl he fresh move₁ dat => exact dat.toBDCore.toBL
  | lxo pl he fresh move₁ dat w L hWo => exact dat.toBL
  | ly pl he fresh move₁ dat => exact dat.toLYCore.toBL
  | lyo pl he fresh move₁ dat w L hWo => exact dat.toBL
  | lyd pl he fresh move₁ dat => exact dat.toBL

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (Dd : FramedProductData P Rp)

/-- **A failing box test gives the value `0`** (Lemma 14.22, proof of Lemma 14.23): at a record of the run where the
shaded doubled leaf applies, read outside the final digon or with its tip on the shore `R`, when the move returns
`none` the instance has the value `0`. -/
theorem value_zero_of_none (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) {ops : KitFormOps K Kt letters (kbank K) (kgen K)}
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k)
    (hcase : r.graph.slFinal d = false ∨ r.graph.slSide d = true) (hD : r.ReadoutDepths) {x : Input Dd}
    (hval : value Dd x = (n : ℂ) ^ r.q * uvalue Kt st) (hop : shadedLeafOpAt ops test scale r d = none) :
    value Dd x = 0 := by
  have hst : st.value Kt 0 0 = 0 := by
    rcases shadedLeafOpAt_none ops test scale hop with hN | ⟨hfin, hN'⟩
    · have hZ := fun ℓ => h.leaf_zero_state laws hT (Record.slLeafTree_depths h.run hD d) hN
        (SLCase.Valid.bl h.valid) ℓ
      cases hf : r.graph.slFinal d
      · exact h.value_zero_nonfinal laws hcp hf hZ 0 0
      · have hside : r.graph.slSide d = true := hcase.resolve_left (by rw [hf]; exact Bool.noConfusion)
        exact h.value_zero_final laws hcp hf hside hZ 0 0
    · have hside : r.graph.slSide d = true := hcase.resolve_left (by rw [hfin]; exact Bool.noConfusion)
      exact h.value_zero_hub laws hcp hT hfin hside (Record.slHubTree_depths h.run hD d) hN' 0 0
  rw [hval]
  unfold uvalue
  rw [hst, mul_zero]

/-- **The shaded doubled leaf in the final digon closes the record of the run**, read with its tip on the shore `R`:
at exponent `q - 1`, with four darts fewer (none left), the growth of a move, no more readout leaves, and no corner
leaves and vertices; the closed record describes the end strip of the state after the move, its one face carrying
the content of the closed diagram. -/
theorem holds_final (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hT : DetachedTestSpec K Kt letters decs test scale)
    (hBF : DetachedBoxForm K Kt letters decs test scale) {x : Input Dd}
    (hH : Holds Dd K Kt letters decs PM x r) (h : SlAt Kt K letters decs PM r d nm e st ds c y k)
    (hval : value Dd x = (n : ℂ) ^ r.q * uvalue Kt st) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') (hf : r.graph.slFinal d = true)
    (hside : r.graph.slSide d = true) :
    Holds Dd K Kt letters decs PM x r' ∧ r'.q + 1 = r.q ∧ r'.graph.count + 4 = r.graph.count ∧
      r'.programNodes ≤ r.programNodes + 83 * gsize Dd x + 32 ∧
      r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize Dd x + 20) ∧
      r'.treeReadouts ≤ r.treeReadouts + 1 ∧ 2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count := by
  obtain ⟨-, -, hleaves, hcnt, hcnt4, hkq, hn, hcr, hrd, -⟩ := hH
  have hdim : K.A.dim = Kt.dim := h.den.1
  obtain ⟨N, N', hN, hN', hprog, hexprs, -, hfaces⟩ := shadedLeafOpAt_final_pipeline ops test scale hop hf
  obtain ⟨hR, hFS, hon⟩ := h.runInv_final laws hK PL ops hrot M hbl hBF hop hf hside hN hN'
  obtain ⟨-, hg, -, -, hcase⟩ := shadedLeafOp_some ops test scale hop
  obtain ⟨hvt, hstr⟩ : r'.vertexTrees = [] ∧ r'.stretches = [] := by
    rcases hcase with ⟨-, -, hv, hs, -⟩ | ⟨hf', -⟩
    · exact ⟨hv, hs⟩
    · rw [hf] at hf'; cases hf'
  -- the case of the final digon: no darts after the move
  have hlyd : IsEmpty k.Dart ∧ UInv Kt letters decs PM (k.finalEnd Kt) ∧
      ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = (Kt.q : ℂ)⁻¹ * (k.finalEnd Kt).value Kt m₁ m₂ := by
    have hp := h.pieces
    have spot := h.spot
    have hu := h.uinv
    have hb := h.black
    have hmv := h.move
    have hcd := h.away
    obtain ⟨pl, move₁, dat, fresh, rfl⟩ := h.lyd_case hf hside
    obtain ⟨hE, hU, -, -, hV⟩ := lyd_unmarked hu hp spot laws hcp hb hmv hcd dat fresh move₁
    exact ⟨hE, hU, hV⟩
  obtain ⟨hE, hU', hvalF⟩ := hlyd
  have h0 : r'.graph.count = 0 := by
    rw [hg]
    have hd0 := h.dart
    subst hd0
    exact sl_count_zero_of_empty h.valid h.den hE
  obtain ⟨hq, hc4, hp, hx, hro, hle, hco⟩ := shadedLeafOp_numbers ops test scale h.den h.uinv h.run h.applies hop
    hcnt4 hcr hcnt hrd (v := vertices Dd x) (fun _ => h0)
  -- the closed record describes the end strip
  have hcont := h.final_content laws hcp hK PL ops M hbl hT hBF hf hside hN hN'
  have hD' : r'.ReadoutDepths := by
    intro t ht
    simp [Record.trees, hvt, hstr] at ht
  have hden : Denotes Kt K r' (slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy) (k.finalEnd Kt) := by
    haveI : IsEmpty (Fin r'.graph.count) := by rw [h0]; infer_instance
    refine ⟨hdim, ⟨Equiv.equivOfIsEmpty _ _, fun z => isEmptyElim z, fun z => isEmptyElim z,
      fun z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z, ⟨[], ?_, ?_⟩,
      fun z => isEmptyElim z, ([], [], (r.slRf₄F ops scale d N N').2.node), [], hfaces,
      .inr ⟨rfl, h0, rfl, rfl, rfl, ?_⟩, [], List.Perm.refl _, List.Forall₂.nil⟩, ?_, ?_, ?_, ?_⟩
    · exact List.Perm.refl _
    · rw [hvt]; exact List.Forall₂.nil
    · rw [hcont]
      unfold contentMap rfVal nodeValue
      rw [hprog, hexprs]
    · intro t ht
      simp [Record.strandTrees, hvt, hstr] at ht
    · intro t ht
      simp [Record.rtrees, hvt, hstr] at ht
    · show ([] : List ℕ).Perm _
      simp [Record.ctrees, hvt, hstr]
    · show ([] : List ℕ).Perm _
      simp [Record.ctrees, hvt, hstr, SLCase.finalEnd, OState.stripEnd]
  have hcl' : (k.finalEnd Kt).Clean :=
    ⟨⟨fun v hv => by simp [SLCase.finalEnd, OState.stripEnd] at hv,
      fun e he => by simp [SLCase.finalEnd, OState.stripEnd] at he⟩,
      fun v hv => by simp [SLCase.finalEnd, OState.stripEnd] at hv⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨hR, hD', le_trans hle hleaves, by omega, by omega, hkq, hn, hco, by omega,
    slNaming r d nm k.pl.zpx k.pl.zpy k.pl.zLx k.pl.zLy, k.Dart, inferInstance, inferInstance, k.finalEnd Kt, hden,
    hU', hcl', hon, hFS, ?_⟩, hq, hc4, by unfold gsize; omega, by unfold gsize; omega, by omega, hco⟩
  rw [hval]
  unfold uvalue
  rw [hvalF 0 0, hkq, ← hq, pow_succ]
  field_simp

end SlAt

end SymPlGH.Paper.Section14Record
