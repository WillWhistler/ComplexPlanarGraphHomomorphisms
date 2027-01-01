module

public import SymPlGH.Hardness.Ordinary.Channel.UniversalBase
public import SymPlGH.Problem.HolantDrawnBalance

/-!
# Base access of the class of the universal case

Theorem 27.1 and Lemma 21.2 for the class `R(palU ∪ Y)`
of the universal case. The cube labels with access pay, as further labels,
the tied tables of the class groups at any finite family of weights
(`CubeLabels.access_tied`): finitely many tied-free binaries whose mixed
frame contains the all-ones component of the tied-free frame
(`PumpOne.exists_mixed_allOnes`) are paid as templates; the prime tied table
of the class groups lies in that component (`classTied_mem_component`) and is
paid as a point of it; the tied tables are paid from the prime table by
product interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Channel

open PlanarHom PlanarHom.Boolean SymPlGH SymPlGH.HolantNetwork
open SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.IsingProbes SymPlGH.MixedTriangles PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open scoped BigOperators Classical Matrix

/-- The mixed frame grows with its neutral and ternary sets. -/
theorem mixedFrame_mono {X K : Type} [Fintype X] [Field K] {N N' : Set (Matrix X X K)}
    {T T' : Set ((Fin 3 → X) → K)} (hN : N ⊆ N') (hT : T ⊆ T') :
    mixedFrame N T ⊆ mixedFrame N' T' := by
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology X K
  apply closure_mono
  rintro B ⟨b, t, M, A, binary, ternary, rest⟩
  exact ⟨b, t, M, A, fun j => hN (binary j), fun j => hT (ternary j), rest⟩

section Drawings

variable {K : Type} [Field K] {C : Type} [Fintype C] {d b : ℕ}
variable (L : Fin b → Matrix C C K) (cL : Fin b → ℤ) (colour : Fin d ≃ C)

/-- A drawn signature whose tallies vanish at every vertex. -/
def BalancedDrawing (sig : SymPlGH.Statement.Signature K d) : Type 1 :=
  {D : BinaryDrawing (RingHom.id K) L colour sig //
    (∀ v, graphTally D.graph (fun ε => cL (D.kind ε)) (.inr v) = 0) ∧
      ∀ p, graphTally D.graph (fun ε => cL (D.kind ε)) (.inl p) = 0}

/-- A binary signature read by a charge-zero label has a balanced drawing. -/
theorem edge_balancedDrawing (k : Fin b) (hk : cL k = 0) (sig : SymPlGH.Statement.Signature K d)
    (arity : sig.arity = 2)
    (value : ∀ x : Fin 2 → Fin d, sig.table (x ∘ Fin.cast arity) = L k (colour (x 0)) (colour (x 1))) :
    Nonempty (BalancedDrawing L cL colour sig) := by
  obtain ⟨n, table⟩ := sig
  dsimp only at arity
  subst arity
  let D : BinaryDrawing (RingHom.id K) L colour ⟨2, table⟩ :=
    { V := Empty
      E := Unit
      graph := boundaryEdgeGraph
      drawing := boundaryEdgeOrderedDrawing
      kind := fun _ => k
      value := fun x => (value x).trans (by simp [boundaryGraphValue, boundaryEdgeGraph]) }
  exact ⟨⟨D, fun v => v.elim, fun p => by simp [D, graphTally, hk]⟩⟩

/-- A ternary signature read by a balanced loop triangle has a balanced drawing. -/
theorem loopTriangle_balancedDrawing (r : Bool) (k : Fin 4 → Fin b)
    (balanced : ∀ p : Fin 3, graphTally (loopTriangleGraph r) (fun ε => cL (k ε)) (.inl p) = 0)
    (sig : SymPlGH.Statement.Signature K d) (arity : sig.arity = 3)
    (value : ∀ x : Fin 3 → Fin d, sig.table (x ∘ Fin.cast arity) =
      boundaryGraphValue (loopTriangleGraph r) (fun ε => L (k ε)) (fun _ => 1) (colour ∘ x)) :
    Nonempty (BalancedDrawing L cL colour sig) := by
  obtain ⟨n, table⟩ := sig
  dsimp only at arity
  subst arity
  let D : BinaryDrawing (RingHom.id K) L colour ⟨3, table⟩ :=
    { V := Empty
      E := Fin 4
      graph := loopTriangleGraph r
      drawing := loopTriangleOrderedDrawing r
      kind := k
      value := value }
  exact ⟨⟨D, fun v => v.elim, balanced⟩⟩

/-- A ternary signature read by a charge-zero star has a balanced drawing. -/
theorem star_balancedDrawing (k : Fin b) (hk : cL k = 0) (sig : SymPlGH.Statement.Signature K d)
    (arity : sig.arity = 3)
    (value : ∀ x : Fin 3 → Fin d, sig.table (x ∘ Fin.cast arity) = starValue L 3 k (colour ∘ x)) :
    Nonempty (BalancedDrawing L cL colour sig) := by
  obtain ⟨n, table⟩ := sig
  dsimp only at arity
  subst arity
  let D : BinaryDrawing (RingHom.id K) L colour ⟨3, table⟩ :=
    { V := Unit ⊕ Fin 3
      E := Fin 3 × Fin 2
      graph := equalityStarGraph 3
      drawing := equalityStarOrderedDrawing 3
      kind := fun _ => k
      value := value }
  refine ⟨⟨D, fun v => ?_, fun p => ?_⟩⟩
  · have := graphTally_equalityStar 3 (cL k) (.inr v)
    rw [hk] at this
    change graphTally (equalityStarGraph 3) (fun _ => cL k) (.inr v) = 0
    rw [hk]
    rcases v with _ | _ <;> simpa using this
  · have := graphTally_equalityStar 3 (cL k) (.inl p)
    rw [hk] at this
    change graphTally (equalityStarGraph 3) (fun _ => cL k) (.inl p) = 0
    rw [hk]
    simpa using this

end Drawings

section Weights

variable {e m : ℕ} {F : ExactFieldPresentation} (grp : Fin e → Fin m)

/-- The tied weights of a tensor reading as a tied edge, in the exact field
(zero when it does not). -/
def weightOf (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e) : Fin m × Bool → F.K :=
  if h : ∃ w : Fin m → Bool → ℂ, (∀ g t, w g t ∈ coeffField F) ∧
      ∀ x y, f [x, y] = tiedEdge grp w x y then
    fun p => Classical.choose (show tiedPrimal (Classical.choose h) p ∈ coeffField F by
      obtain ⟨hw, -⟩ := Classical.choose_spec h
      unfold tiedPrimal
      split_ifs
      · exact add_mem (hw _ _) (hw _ _)
      · exact sub_mem (hw _ _) (hw _ _))
  else 0

/-- If a binary is a tied edge with weights in the coefficient field, the field weights read off
    from it give back the binary under the complex embedding. -/
theorem weightOf_spec (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e) (w : Fin m → Bool → ℂ)
    (hw : ∀ g t, w g t ∈ coeffField F) (hf : ∀ x y, f [x, y] = tiedEdge grp w x y) (x y : Cube e) :
    F.complexEmbedding (tiedBinaryWeight grp (weightOf (F := F) grp f) x y) = f [x, y] := by
  have h : ∃ w : Fin m → Bool → ℂ, (∀ g t, w g t ∈ coeffField F) ∧
      ∀ x y, f [x, y] = tiedEdge grp w x y := ⟨w, hw, hf⟩
  have read : ∀ p, F.complexEmbedding (weightOf (F := F) grp f p) = tiedPrimal (Classical.choose h) p := by
    intro p
    unfold weightOf
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact Classical.choose_spec (p := fun c => F.complexEmbedding c = tiedPrimal (Classical.choose h) p) _
  rw [(Classical.choose_spec h).2 x y, tiedEdge_eq_tiedBinaryWeight]
  unfold tiedBinaryWeight
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => read _

end Weights

/-- A signature read through its tensor on the cube. -/
theorem sig_value {e d : ℕ} {F : ExactFieldPresentation} (cube : Fin d ≃ Cube e)
    (sig : SymPlGH.Statement.Signature F.K d) (f : SymPlGH.Hardness.Sorted.Cycles.Tensor e)
    (hf : ∀ l : List (Cube e), l.length = sig.arity → f l = signatureTensor F.complexEmbedding cube sig l)
    {n : ℕ} (arity : sig.arity = n) (x : Fin n → Fin d) :
    F.complexEmbedding (sig.table (x ∘ Fin.cast arity)) = f (List.ofFn (cube ∘ x)) := by
  have hlen : (List.ofFn (cube ∘ x)).length = sig.arity := by simp [arity]
  rw [hf _ hlen]
  unfold signatureTensor
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  congr 2
  funext i
  simp
  rfl

namespace CubeLabels

variable {e : ℕ} {F : ExactFieldPresentation} (P : CubeLabels e F)

/-- **The tied tables of the class groups are paid.** -/
theorem access_tied {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (access : BinaryPaletteAccessU host F P.N cubeCharge) {m : ℕ} (grp : Fin e → Fin m)
    (frame : TiedBinaryFrame grp F.K) (hframe : frame.matrices = frameZero F P.palU)
    {a : ℕ} (weight : Fin a → Fin m × Bool → F.K) :
    ∃ (b' : ℕ) (Ms : Fin b' → Matrix (Cube e) (Cube e) F.K) (A : Matrix (Cube e) (Cube e) F.K),
      BinaryPaletteAccessU host F
        (appendFamily (appendFamily (appendFamily P.N Ms) (fun _ : Fin 1 => A))
          (fun j => Matrix.of fun x y => tiedBinaryWeight grp (weight j) x y))
        (appendFamily (appendFamily (appendFamily cubeCharge (fun _ : Fin b' => 0)) (fun _ : Fin 1 => 0))
          (fun _ : Fin a => 0)) := by
  let _ : CharZero F.K := F.charZero
  obtain ⟨b', Ms, hMs, hsub⟩ := SymPlGH.Hardness.Sorted.PumpOne.exists_mixed_allOnes F P.palU
  have acc1 := P.access_frameActual host access Ms hMs
  obtain ⟨prime, hprime, separate⟩ := exists_tiedGridPrimes (Fin m)
  let A : Matrix (Cube e) (Cube e) F.K := Matrix.of fun x y => tiedBinaryWeight grp (fun j => (prime j : F.K)) x y
  have live (x y : Cube e) : A x y ≠ 0 := by
    simp only [A, Matrix.of_apply, tiedBinaryWeight]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (hprime _).ne_zero)
  have hA0 : A ∈ matrixAllOnesComponent (frameZero F P.palU) frameZero_ones := by
    have := classTied_mem_component F P.palU grp frame hframe (frameZero F P.palU) frameZero_ones
      (fun _ a _ b => frameZero_hadamard a b) le_rfl 1 (fun j => (prime j : F.K))
    have eq : (fun x y => 1 * tiedBinaryWeight grp (fun j => (prime j : F.K)) x y) = A := by
      funext x y
      simp [A]
    rwa [eq] at this
  let L1 := appendFamily P.N Ms
  let c1 := appendFamily cubeCharge (fun _ : Fin b' => (0 : ℤ))
  have memA : A ∈ matrixAllOnesComponent
      (mixedFrame {X | ∃ l, c1 l = 0 ∧ L1 l = X} (Set.range (Code.cycleTable L1 (Fin.elim0 : Fin 0 → Fin 3 → Fin (5 + b')))))
      (mixedFrame_ones _ _) := by
    refine matrixAllOnesComponent_mono (mixedFrame_ones _ _) (mixedFrame_ones _ _) ?_
      (fun _ x _ y => mixedFrame_hadamard _ _ x y) (hsub hA0)
    apply mixedFrame_mono
    · rintro X ⟨l, -, rfl⟩
      exact ⟨Fin.natAdd 5 l, appendFamily_new _ _ l, appendFamily_new _ _ l⟩
    · rintro _ ⟨l, -⟩
      exact l.elim0
  have acc2 := binaryPaletteAccessOn_appendPoint undirectedPromise host F L1 c1
    (Fin.elim0 : Fin 0 → Fin 3 → Fin (5 + b')) (fun l => l.elim0) A memA live acc1
  have acc3 := binaryPaletteAccessOn_appendTied_of_prime undirectedPromise host F
    (appendFamily L1 (fun _ : Fin 1 => A)) (appendFamily c1 (fun _ : Fin 1 => 0)) (Fin.natAdd (5 + b') 0)
    (appendFamily_new _ _ _) id grp prime hprime separate
    (fun x y _ => by rw [appendFamily_new]; rfl) acc2 weight
  have masked : (fun j => Matrix.of fun x y =>
      if appendFamily L1 (fun _ : Fin 1 => A) (Fin.natAdd (5 + b') 0) x y = 0 then 0
        else tiedBinaryWeight grp (weight j) (id x) (id y)) =
      (fun j => Matrix.of fun x y => tiedBinaryWeight grp (weight j) x y) := by
    funext j
    ext x y
    simp only [Matrix.of_apply, appendFamily_new, live x y, ↓reduceIte, id]
  rw [masked] at acc3
  exact ⟨b', Ms, A, acc3⟩

/-- **Base access of the class of the universal case.** -/
theorem base_access {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (access : BinaryPaletteAccessU host F P.N cubeCharge) {m : ℕ} (grp : Fin e → Fin m)
    (frame : TiedBinaryFrame grp F.K) (hframe : frame.matrices = frameZero F P.palU) (he : 0 < e)
    {d : ℕ} (cube : Fin d ≃ Cube e) :
    BaseAccess host grp F P.palU cube := by
  intro pal' hleft hright
  have hl : ∀ j : Fin pal'.left.length, ∃ f : SymPlGH.Hardness.Sorted.Cycles.Tensor e,
      BaseTensor grp (coeffField F) P.palU (pal'.left.get j).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get j).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get j) l :=
    fun j => hleft _ (List.get_mem _ _)
  choose f hfB hfv using hl
  obtain ⟨b', Ms, A, acc⟩ := P.access_tied host access grp frame hframe
    (fun j => weightOf (F := F) grp (f j))
  let L := appendFamily (appendFamily (appendFamily P.N Ms) (fun _ : Fin 1 => A))
    (fun j => Matrix.of fun x y => tiedBinaryWeight grp (weightOf (F := F) grp (f j)) x y)
  let cL := appendFamily (appendFamily (appendFamily cubeCharge (fun _ : Fin b' => (0 : ℤ)))
    (fun _ : Fin 1 => (0 : ℤ))) (fun _ : Fin pal'.left.length => (0 : ℤ))
  let idxN (l : Fin 5) : Fin (5 + b' + 1 + pal'.left.length) := ((l.castAdd b').castAdd 1).castAdd _
  let idxT (j : Fin pal'.left.length) : Fin (5 + b' + 1 + pal'.left.length) := Fin.natAdd (5 + b' + 1) j
  have LN : ∀ l, L (idxN l) = P.N l := fun l => by simp only [L, idxN, appendFamily_old]
  have cN : ∀ l, cL (idxN l) = cubeCharge l := fun l => by simp only [cL, idxN, appendFamily_old]
  have LT : ∀ j, L (idxT j) = Matrix.of fun x y => tiedBinaryWeight grp (weightOf (F := F) grp (f j)) x y :=
    fun j => by simp only [L, idxT, appendFamily_new]
  have cT : ∀ j, cL (idxT j) = 0 := fun j => by simp only [cL, idxT, appendFamily_new]
  have tiedZero : ∀ x y, tiedEdge grp (fun _ _ => (0 : ℂ)) x y = 0 := by
    intro x y
    simp only [tiedEdge, tiedWeight, Matrix.of_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, he⟩) rfl, zero_mul]
  have dl : ∀ j : Fin pal'.left.length, Nonempty (BalancedDrawing L cL cube (pal'.left.get j)) := by
    intro j
    have val := fun {n : ℕ} (ar : (pal'.left.get j).arity = n) (x : Fin n → Fin d) =>
      sig_value cube (pal'.left.get j) (f j) (hfv j) ar x
    rcases hfB j with hp | ⟨f₀, hf₀, hmir⟩ | ⟨h3, heq⟩ | ⟨h2, hzero⟩ | ⟨h2, w, hw, htied⟩
    · unfold palU at hp
      split_ifs at hp with h2 h3
      · rw [Set.mem_singleton_iff] at hp
        refine edge_balancedDrawing L cL cube (idxN 3) (by rw [cN]; rfl) _ h2 fun x => ?_
        apply F.complexEmbedding.injective
        rw [val h2 x, hp, LN, P.hR]
        simp [rTensor, ofBinary, List.ofFn_succ]
      · rw [Set.mem_singleton_iff] at hp
        have hfun : (fun ε => L (idxN (![2, 1, 2, 1] ε))) = fun ε => P.N (![2, 1, 2, 1] ε) :=
          funext fun ε => LN _
        have hch : (fun ε => cL (idxN (![2, 1, 2, 1] ε))) = cubeCharge ∘ ![2, 1, 2, 1] :=
          funext fun ε => cN _
        refine loopTriangle_balancedDrawing L cL cube false (fun ε => idxN (![2, 1, 2, 1] ε))
          (fun p => by rw [hch]; exact triTensor_balanced p) _ h3 fun x => ?_
        rw [hfun]
        apply F.complexEmbedding.injective
        rw [val h3 x, hp, P.triTensor_value]
      · exact hp.elim
    · unfold palU at hf₀
      split_ifs at hf₀ with h2 h3
      · rw [Set.mem_singleton_iff] at hf₀
        subst hf₀
        refine edge_balancedDrawing L cL cube (idxN 3) (by rw [cN]; rfl) _ h2 fun x => ?_
        apply F.complexEmbedding.injective
        rw [val h2 x, hmir, LN, P.hR]
        simp [rTensor, ofBinary, List.ofFn_succ, P.R_symm]
      · rw [Set.mem_singleton_iff] at hf₀
        subst hf₀
        have hfun : (fun ε => L (idxN (![2, 1, 1, 2] ε))) = fun ε => P.N (![2, 1, 1, 2] ε) :=
          funext fun ε => LN _
        have hch : (fun ε => cL (idxN (![2, 1, 1, 2] ε))) = cubeCharge ∘ ![2, 1, 1, 2] :=
          funext fun ε => cN _
        refine loopTriangle_balancedDrawing L cL cube true (fun ε => idxN (![2, 1, 1, 2] ε))
          (fun p => by rw [hch]; exact mirror_triTensor_balanced p) _ h3 fun x => ?_
        rw [hfun]
        apply F.complexEmbedding.injective
        rw [val h3 x, hmir, ← P.mirror_triTensor_value]
        rfl
      · exact hf₀.elim
    · refine star_balancedDrawing L cL cube (idxN 0) (by rw [cN]; rfl) _ h3 fun x => ?_
      have hstar : starValue L 3 (idxN 0) (cube ∘ x) = starValue P.N 3 0 (cube ∘ x) := by
        unfold starValue
        rw [LN]
      rw [hstar]
      apply F.complexEmbedding.injective
      rw [val h3 x, heq, P.eq3_value]
    · refine edge_balancedDrawing L cL cube (idxT j) (cT j) _ h2 fun x => ?_
      apply F.complexEmbedding.injective
      rw [val h2 x, LT, Matrix.of_apply,
        weightOf_spec grp (f j) (fun _ _ => 0) (fun _ _ => zero_mem _)
          (fun x y => by rw [hzero, tiedZero])]
      simp [hzero, List.ofFn_succ]
    · refine edge_balancedDrawing L cL cube (idxT j) (cT j) _ h2 fun x => ?_
      apply F.complexEmbedding.injective
      rw [val h2 x, LT, Matrix.of_apply,
        weightOf_spec grp (f j) w hw (fun x y => by rw [htied]; rfl)]
      simp [List.ofFn_succ]
  have dr : ∀ j : Fin pal'.right.length, Nonempty (BalancedDrawing L cL cube (pal'.right.get j)) := by
    intro j
    obtain ⟨h2, read⟩ := hright _ (List.get_mem _ j)
    refine edge_balancedDrawing L cL cube (idxN 0) (by rw [cN]; rfl) _ h2 fun x => ?_
    rw [read, LN, P.one]
    simp [cube.injective.eq_iff]
  let drawLeft : ∀ i : Fin (exactPresentation F pal').palette.left.length,
      BinaryDrawing (RingHom.id F.K) L cube ((exactPresentation F pal').palette.left.get i) :=
    fun i => (Classical.choice (dl i)).1
  let drawRight : ∀ i : Fin (exactPresentation F pal').palette.right.length,
      BinaryDrawing (RingHom.id F.K) L cube ((exactPresentation F pal').palette.right.get i) :=
    fun i => (Classical.choice (dr i)).1
  have tieId : L (idxN 0) = 1 := by
    rw [LN]
    ext x y
    rw [P.one, Matrix.one_apply]
  obtain ⟨comp⟩ := holantCompileOn_undirected (exactPresentation F pal') (ι := RingHom.id F.K)
    LinearMap.id (fun _ => rfl) drawLeft drawRight (idxN 0) cL (by rw [tieId]; congr; funext a b; exact Subsingleton.elim _ _)
    (fun i v => (Classical.choice (dl i)).2.1 v)
    (fun i p => by
      rw [cN, show cubeCharge 0 = 0 from rfl, add_zero]
      exact (Classical.choice (dl i)).2.2 p)
    (fun i v => (Classical.choice (dr i)).2.1 v)
    (fun i p => by
      rw [cN, show cubeCharge 0 = 0 from rfl, add_zero]
      exact (Classical.choice (dr i)).2.2 p)
  obtain ⟨query⟩ := binaryPaletteAccessOn_mono (UndirectedPlaneValid cL) (UndirectedTallyPlaneValid cL)
    (fun g hg => hg) host F L acc
  exact ⟨query.comp comp⟩

/-- **The class of the universal case.** The class `R(palU ∪ Y)` contains the
triangle, and when the cube has a bit it has the matchgate product form at arity three, given
the Boolean step of Lemma 27.12. -/
theorem exists_class {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (access : BinaryPaletteAccessU host F P.N cubeCharge)
    (hS : ∀ z ∈ coeffField F, (starRingEnd ℂ) z ∈ coeffField F)
    {ρ : Fin e → ℝ} (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (dR : ℝ) (hdR : 0 < dR)
    (ising : ∀ x y, P.R x y = dR * tensor ρ x y)
    (matchgate : MatchgateExtraction)
    (cut : ∀ {m : ℕ} (group : Fin e → Fin m) (C : PlaneClass group), CutBinaries C) :
    ∃ (G : Type) (group : Fin e → G) (C : PlaneClass group),
      P.triTensor ∈ C.mem (2 + 1) ∧ (0 < e → NormalizedProductForm C (2 + 1)) := by
  obtain ⟨m, grp, frame, -, hframe⟩ := P.exists_classFrame host notHard access strict dR hdR ising
  let C := PlaneClass.ofFrame F P.palU hS (fun hf l hl => P.palU_mem_coeffField hf l hl) frame hframe
  refine ⟨Fin m, grp, C, GenMem.atom (by simp [palU]), fun he => ?_⟩
  let cube : Fin (Fintype.card (Cube e)) ≃ Cube e := (Fintype.equivFin (Cube e)).symm
  have base := P.base_access host access grp frame hframe he cube
  exact C.normalizedProductForm_of_cut he (cut grp C) (by norm_num)
    (matchgate host notHard grp C P.palU (fun _ _ => Iff.rfl) F rfl cube base (cut grp C) _)

end CubeLabels

end SymPlGH.Hardness.Ordinary.Channel
