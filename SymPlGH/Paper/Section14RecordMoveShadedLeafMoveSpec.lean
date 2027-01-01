module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedMatch
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafReadingLetters
public import SymPlGH.Paper.Section14RecordMoveShadedLeafHoldsAt
public import SymPlGH.Paper.Section14RecordMoveShadedLeafEnd

/-!
# The shaded doubled leaf is a move of the run (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23)

Read at `slDart d`, the shaded doubled leaf at a record of the run where it applies gives the value `0` when a box
test returns `none` (`SlAt.value_zero_of_none`); away from the final digon its record after the move holds, with the
numbers of a move, its merged face matched (`SlAt.mergedMatch`, `SlAt.holds_nonfinal`); in the final digon its closed
record holds (`SlAt.holds_final`). So the shaded doubled leaf meets the specification of a move
(`shadedLeafOp_moveSpec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

namespace SlAt

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {d : ℕ} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D} {ds : List D} {c y : D} {k : SLCase D}

/-- **The merged face after the shaded doubled leaf is matched** (Lemma 14.9(b), proof of Lemma 14.23), away from
the final digon: by the outer face of the state after the move when `W` is the outer face of the record, and by its
first inner white face otherwise. -/
theorem mergedMatch (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (M : MapClosure K.A.dim letters (kgen K)) (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters)
    {test : Bool × RTree × WordProgram → Option ℕ} {scale : ℕ → ℕ}
    (hT : DetachedTestSpec K Kt letters decs test scale) (hBF : DetachedBoxForm K Kt letters decs test scale)
    (h : SlAt Kt K letters decs PM r d nm e st ds c y k) (hf : r.graph.slFinal d = false) {N : ℕ}
    (hN : test (r.graph.slSide d, r.slLeafTree d, r.slProgram d) = some N) {r' : Record}
    (hop : shadedLeafOpAt ops test scale r d = some r') :
    MergedMatch ops scale N r' h :=
  h.mergedMatch_of_letters laws hcp hK PL ops M hbl hT hBF hf hN hop (h.reading₀_letters hf)

end SlAt

section Spec

variable {n : ℕ} {P : Presentation n n} {Rp : ResiduePalette P} (Dd : FramedProductData P Rp)
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The shaded doubled leaf is a move of the run** (Lemma 14.9(b) with Lemma 14.22, proof of Lemma 14.23): at a
record of the run where it applies, it gives the value `0` or a record of the run at exponent `q - 1` with the numbers
of a move. -/
theorem shadedLeafOp_moveSpec (laws : KitLaws Kt letters decs) (hcp : ClosedPlane Kt letters decs PM)
    (hK : K.DetachedLocal) (PL : PassLaws Kt letters) (ops : KitFormOps K Kt letters (kbank K) (kgen K))
    (hrot : ops.rotInv = true) (M : MapClosure K.A.dim letters (kgen K))
    (hbl : ∀ σ b, kbank K σ b → (K.wire b).1 ∈ letters) {test : Bool × RTree × WordProgram → Option ℕ}
    {scale : ℕ → ℕ} (hT : DetachedTestSpec K Kt letters decs test scale)
    (hBF : DetachedBoxForm K Kt letters decs test scale) :
    MoveSpec Dd K Kt letters decs PM .shadedLeaf (shadedLeafOp ops test scale) := by
  intro x r d hH ha
  have hH₀ := hH
  obtain ⟨-, hD, -, -, -, -, -, -, -, nm₀, Dt₀, _, _, st₀, hden, hu, -⟩ := hH₀
  obtain ⟨e₀, hde⟩ := hden.exists_e
  obtain ⟨ha', -, -, hside⟩ := sl_applies_slDart hde hu ha
  have hcase : r.graph.slFinal (r.graph.slDart d) = false ∨ r.graph.slSide (r.graph.slDart d) = true := by
    cases hf : r.graph.slFinal (r.graph.slDart d)
    · exact .inl rfl
    · exact .inr (hside hf)
  obtain ⟨nm, Dt, _, _, e, st, ds, c, y, k, h, hval⟩ := slAt_of_holds Dd hH ha' hcase
  show match shadedLeafOpAt ops test scale r (r.graph.slDart d) with
    | none => value Dd x = 0
    | some r' => Holds Dd K Kt letters decs PM x r' ∧ r'.q + MoveKind.delta .shadedLeaf = r.q ∧
        r'.graph.count + 4 = r.graph.count ∧ r'.programNodes ≤ r.programNodes + 83 * gsize Dd x + 32 ∧
        r'.exprNodes ≤ r.exprNodes + 7 * (36 * gsize Dd x + 20) ∧ r'.treeReadouts ≤ r.treeReadouts + 1 ∧
        2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count
  rcases hop : shadedLeafOpAt ops test scale r (r.graph.slDart d) with _ | r'
  · exact h.value_zero_of_none Dd laws hcp hT hcase hD hval hop
  · cases hf : r.graph.slFinal (r.graph.slDart d)
    · obtain ⟨N, hN, -⟩ := shadedLeafOpAt_nonfinal ops test scale hop hf
      exact h.holds_nonfinal Dd laws hcp hK PL ops hrot M hbl hBF hH hval hop hf hN
        (h.mergedMatch laws hcp hK PL ops M hbl hT hBF hf hN hop)
    · exact h.holds_final Dd laws hcp hK PL ops hrot M hbl hT hBF hH hval hop hf
        (hcase.resolve_left (by rw [hf]; exact Bool.noConfusion))

end Spec

end SymPlGH.Paper.Section14Record
