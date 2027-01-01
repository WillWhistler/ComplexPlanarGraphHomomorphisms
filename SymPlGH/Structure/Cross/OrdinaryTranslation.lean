module

public import SymPlGH.Structure.Cross.OrdinaryPayment
public import SymPlGH.Structure.Cross.OrdinaryWords
public import SymPlGH.Structure.Cross.Ordinary
public import SymPlGH.Structure.Frame.Theorem
public import SymPlGH.Structure.Characters.FrameBridge
public import SymPlGH.Problem.Balanced.BalancedClassFiniteQuery
public import SymPlGH.Problem.Dressed.DressedGridPhysicalCoordinates
public import SymPlGH.Problem.Graph.GraphBinaryFramePropagation
public import SymPlGH.Structure.Grid.Structure

@[expose] public section

attribute [local simp] Function.swap

/-!
# The word translation of (Lemma 24.1)

See Lemma 24.1 and Theorem 24.2. At a nonhard ordinary edge in twin-phase form
with a reduced zero-free core, every dressed grid frame has right words equal
to left words translated by one fixed word. This is
`ordinaryWordTranslation : OrdinaryWordTranslation`.

The proof follows Section 24:

* the positive rational point `N` of the cross family (`rationalGrid` of the
  frame) and its transpose, which again satisfies the saturated relations
  (`RespectsActualCrossRelations.transposeCross`), give `s_R = π ∘ s_L`
  (`exists_wordPermutation_of_grids`);
* `N` is available in the ordinary problem (`exists_ordinaryCrossPointQuery`,
  Section 24), and lifting the word table `U(s, u) = c ∏ z_j^{s_j ⊕ (π u)_j}` to
  the physical colours by the word map `s_L` gives a balanced plane palette
  `{U}` on the word cube with an exact query to the ordinary problem
  (`constantDomainChargedClassStructuredFiniteQuery`, factor `(mt)^{|V|}`);
* its closure contains `T = U Uᵀ / (U Uᵀ)₀₀`, a strict Ising tensor in the
  given bits, so Frame (Theorem 21.8, `frame_of_strictClosurePoint`) applies; `U` has
  positive trace, so it is a tensor product of elements of `span{I, J}` in
  the same coordinates (`spanTable_of_tiedProductDiagonal`);
* normalizing at zero gives a grid `U₀ ∏ ρ_j^{s_j ⊕ u_j}` with `ρ_j > 0` and
  `ρ_j ≠ 1` (`U` is invertible), and comparing maximizing columns gives
  `π u = u + b₀` (`exists_translation_of_grid`).
-/

noncomputable section

namespace SymPlGH.Structure.Cross

open SymPlGH.TwoSorted
open PlanarHom.Boolean (Cube tensor W)
open SymPlGH.Structure.Grid SymPlGH.Structure.Characters
open scoped BigOperators

section Algebra

variable {E : Type} [Field E] [CharZero E] {e : ℕ}

private theorem cubeCoordinateProduct_pos (p : Fin e → ℚ) (pos : ∀ j, 0 < p j) (s u : Cube e) :
    0 < cubeCoordinateProduct p s u := by
  unfold cubeCoordinateProduct
  refine Finset.prod_pos fun j _ => ?_
  split_ifs
  · exact one_pos
  · exact pos j

/-- **(Lemma 24.1), last paragraph.** If the permuted positive grid
`c ∏ z_j^{s_j ⊕ (π u)_j}` is, in the same coordinates, a scalar times a tensor
product of elements of `span{I, J}`, then `π` is a translation of the cube. -/
theorem exists_translation_of_spanTable (π : Cube e ≃ Cube e) (scale : ℚ) (scalePos : 0 < scale)
    (p : Fin e → ℚ) (param : ∀ j, 0 < p j ∧ p j ≠ 1) (c : E) (α β : Fin e → E)
    (span : ∀ s u : Word e,
      ((scale * cubeCoordinateProduct p (wordToCube s) (π (wordToCube u)) : ℚ) : E) =
        c * spanTable α β s u) :
    ∃ b₀ : Word e, ∀ x : Cube e, π x = wordToCube (cubeWord x + b₀) := by
  let Wd (s u : Word e) : ℚ := scale * cubeCoordinateProduct p (wordToCube s) (π (wordToCube u))
  have pos (s u : Word e) : 0 < Wd s u :=
    mul_pos scalePos (cubeCoordinateProduct_pos p (fun j => (param j).1) _ _)
  have span00 : ((Wd 0 0 : ℚ) : E) = c * ∏ j, (α j + β j) := by
    rw [span]
    simp [spanTable]
  have live : c * ∏ j, (α j + β j) ≠ 0 := by
    rw [← span00]
    exact_mod_cast (pos 0 0).ne'
  have liveSum (j : Fin e) : α j + β j ≠ 0 := fun h =>
    live (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) h))
  let ρE (j : Fin e) : E := β j / (α j + β j)
  have grid (s u : Word e) : ((Wd s u : ℚ) : E) = (c * ∏ j, (α j + β j)) * gridFactor ρE s u := by
    rw [span, spanTable_eq_grid α β liveSum, mul_assoc]
  let ρq (j : Fin e) : ℚ := Wd 0 (Pi.single j 1) / Wd 0 0
  have ρRead (j : Fin e) : ((ρq j : ℚ) : E) = ρE j := by
    simp only [ρq, Rat.cast_div]
    rw [grid, span00, gridFactor_zero_single]
    exact mul_div_cancel_left₀ _ live
  have ratGrid (s u : Word e) : Wd s u = Wd 0 0 * gridFactor ρq s u := by
    apply (Rat.cast_injective (α := E))
    show ((Wd s u : ℚ) : E) = ((Wd 0 0 * gridFactor ρq s u : ℚ) : E)
    rw [grid, Rat.cast_mul, ratCast_gridFactor, span00]
    congr 2
    funext j
    exact (ρRead j).symm
  have ρPos (j : Fin e) : 0 < ρq j := div_pos (pos _ _) (pos _ _)
  have sq (j : Fin e) : p j ^ 2 ≠ 1 := by
    intro h
    have factor : (p j - 1) * (p j + 1) = 0 := by
      ring_nf
      linarith
    rcases mul_eq_zero.mp factor with h1 | h1
    · exact (param j).2 (by linarith)
    · linarith [(param j).1]
  have ρNe (j : Fin e) : ρq j ≠ 1 := by
    intro one
    let s' : Word e := Function.update 0 j 1
    have rows : ∀ u, Wd 0 u = Wd s' u := by
      intro u
      rw [ratGrid, ratGrid s', gridFactor_update_of_eq_one ρq one]
    have cubeRows : ∀ v, cubeCoordinateProduct p (wordToCube 0) v =
        cubeCoordinateProduct p (wordToCube s') v := by
      intro v
      have h := rows (cubeWord (π.symm v))
      simp only [Wd, wordToCube_cubeWord, Equiv.apply_symm_apply] at h
      exact mul_left_cancel₀ scalePos.ne' h
    have same := cubeCoordinateProduct_row_injective p sq cubeRows
    have := congrArg cubeWord same
    rw [cubeWord_wordToCube, cubeWord_wordToCube] at this
    have := congrFun this j
    simp [s'] at this
  let π' : Word e ≃ Word e := cubeWordEquiv.symm.trans (π.trans cubeWordEquiv)
  have π'Read (u : Word e) : π' u = cubeWord (π (wordToCube u)) := rfl
  have same (s u : Word e) :
      (scale : ℝ) * gridFactor (fun j => (p j : ℝ)) s (π' u) =
        (Wd 0 0 : ℝ) * gridFactor (fun j => (ρq j : ℝ)) s u := by
    rw [← ratCast_gridFactor, ← ratCast_gridFactor]
    have h := ratGrid s u
    simp only [Wd] at h
    rw [cubeCoordinateProduct_eq_gridFactor, cubeWord_wordToCube] at h
    rw [π'Read]
    exact_mod_cast h
  obtain ⟨b₀, hb⟩ := exists_translation_of_grid π' (by exact_mod_cast scalePos)
    (by exact_mod_cast pos 0 0) (fun j => (p j : ℝ)) (fun j => (ρq j : ℝ))
    (fun j => by exact_mod_cast (param j).1) (fun j => by exact_mod_cast ρPos j)
    (fun j h => ρNe j (by exact_mod_cast h)) same
  refine ⟨b₀, fun x => ?_⟩
  have h := hb (cubeWord x)
  rw [π'Read, wordToCube_cubeWord] at h
  rw [← h, wordToCube_cubeWord]

end Algebra

section Fibres

variable {X : Type} [Fintype X] {m e w : ℕ}

/-- A word fibre is the union of the fibres over the components. -/
theorem card_wordFibre (f : X → Fin m × Cube e) (fibres : ∀ pr, Nat.card {x // f x = pr} = w)
    (s : Cube e) : Nat.card {x // (f x).2 = s} = m * w := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun x => (f x).1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  have each (a : Fin m) :
      ((Finset.univ.filter fun x => (f x).2 = s).filter fun x => (f x).1 = a).card = w := by
    rw [← fibres (a, s), Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    exact and_comm
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Fibres

open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.TwoSorted.TwinPhaseCompletionData SymPlGH.TwoSorted.TwinPhaseCompletionData.DressedCoreGridFrame
open SymPlGH.MixedTriangles SymPlGH.IsingProbes
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open SymPlGH SymPlGH.Structure.Cross.TwinData
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical Matrix

/-- **(Lemma 24.1).** At a nonhard ordinary edge in twin-phase form with a
reduced zero-free core, the right word of every colour on a dressed grid
frame is its left word translated by one fixed word. -/
theorem ordinaryWordTranslation : OrdinaryWordTranslation := by
  intro q k P D c hc hBlock reduced coreNe notHard G
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact ⟨fun _ => false, fun x => x.elim0⟩
  -- the sorted double of the edge is nonhard (Lemma 18.7 and scaling)
  have original : D.originalPresentation =
      unmarkedPresentation P.field (fun x y => c⁻¹ * P.interaction.table x y) := by
    unfold TwinPhaseCompletionData.originalPresentation phasedPresentation unmarkedPresentation
    congr 1
    funext x y
    exact hBlock x y
  have notHardD : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation := by
    rw [original]
    exact not_hard_scaled c⁻¹ (inv_ne_zero hc) fun hard => notHard (isTuringHard_of_sortedDouble P hard)
  have symm : ∀ x y, D.originalPresentation.block x y = D.originalPresentation.block y x := by
    intro x y
    rw [hBlock, hBlock, P.interaction.symmetric]
  let Lx := leftDomainEquiv q q
  let Ry := rightDomainEquiv q q
  have : Nonempty (crossDomains q q 0) := ⟨Lx ⟨0, hq⟩⟩
  let e := G.dimension
  let a (i : Fin q) : Cube e := (G.leftCoordinate (Lx i)).2
  let b (i : Fin q) : Cube e := (G.rightCoordinate (Ry i)).2
  have : Nonempty (Fin G.count) := ⟨(G.leftCoordinate (Lx ⟨0, hq⟩)).1⟩
  have aOnto : Function.Surjective a := fun s => by
    obtain ⟨x, hx⟩ := G.leftCoordinate_surjective reduced (Classical.arbitrary _, s)
    exact ⟨Lx.symm x, by simp only [a, Equiv.apply_symm_apply, hx]⟩
  have bOnto : Function.Surjective b := fun s => by
    obtain ⟨x, hx⟩ := G.rightCoordinate_surjective reduced (Classical.arbitrary _, s)
    exact ⟨Ry.symm x, by simp only [b, Equiv.apply_symm_apply, hx]⟩
  -- the positive rational point and the permutation of words Lemma 24.1
  obtain ⟨C, scale, p, relC, scalePos, param, gridC⟩ := G.rationalGrid
  obtain ⟨σ', κ', gridT⟩ := G.dressedGrid _ (RespectsActualCrossRelations.transposeCross D symm relC)
  have sqQ (j : Fin e) : (p j : ℚ) ^ 2 ≠ 1 := by
    intro h
    have factor : ((p j : ℚ) - 1) * ((p j : ℚ) + 1) = 0 := by
      ring_nf
      linarith
    rcases mul_eq_zero.mp factor with h1 | h1
    · exact (param j).2 (by linarith)
    · linarith [(param j).1]
  obtain ⟨π, hπ⟩ := exists_wordPermutation_of_grids
    (fun i j => (C (Lx i, Ry j) : Qbar)) a b aOnto bOnto
    (algebraMap ℚ Qbar (scale : ℚ)) ((map_ne_zero _).mpr (Units.ne_zero _))
    (fun h => algebraMap ℚ Qbar (p h : ℚ))
    (fun j h => sqQ j ((algebraMap ℚ Qbar).injective (by rw [map_pow, h, map_one])))
    (fun i j => gridC (Lx i) (Ry j)) (σ' : Qbar) (fun h => (κ' h : Qbar))
    (fun i j => by
      have h := gridT (Lx i) (Ry j)
      rw [transposeCross_apply] at h
      exact h)
  -- the point is available in the ordinary problem (Section 24)
  obtain ⟨E, nb, M, B, probe, hprobe, readProbe, ⟨paid⟩⟩ :=
    exists_ordinaryCrossPointQuery P D c hBlock C relC
  let _ : CharZero E.K := E.charZero
  let pq : Fin e → ℚ := fun h => (p h : ℚ)
  let W (s u : Cube e) : ℚ := (scale : ℚ) * cubeCoordinateProduct pq s (π u)
  have Wpos (s u : Cube e) : 0 < W s u :=
    mul_pos scalePos (cubeCoordinateProduct_pos pq (fun h => (param h).1) _ _)
  let Y : Fin 1 → CubeMatrix e E.K := fun _ s u => ((W s u : ℚ) : E.K)
  let Dm := SymPlGH.GHStatement.symmetricFullDomain q
  let classOf : Dm 0 → Cube e := fun x => a x.val
  have mapGrid (s u : Cube e) : algebraMap ℚ Qbar (cubeCoordinateProduct pq s u) =
      cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (p h : ℚ)) s u :=
    map_cubeCoordinateProduct (algebraMap ℚ Qbar : ℚ →* Qbar) pq s u
  have entry (i j : Fin q) : E.intoQbar (M probe i j) = ((W (a i) (a j) : ℚ) : Qbar) := by
    rw [readProbe, gridC]
    change algebraMap ℚ Qbar (scale : ℚ) *
      cubeCoordinateProduct (fun h => algebraMap ℚ Qbar (p h : ℚ)) (a i) (b j) = _
    rw [hπ j, ← mapGrid, ← map_mul, eq_ratCast]
  have reads : ∀ (l : Fin 1) (i j : Dm 0), M ((fun _ : Fin 1 => probe) l) i.val j.val =
      binaryChargedColourPullback classOf (fun _ => (1 : E.Kˣ)) (fun _ => (0 : ℤ)) Y l i j := by
    intro l i j
    change M probe i.val j.val = (((1 : E.Kˣ) / 1) ^ (0 : ℤ) : E.Kˣ).val * Y l (classOf i) (classOf j)
    rw [zpow_zero, Units.val_one, one_mul]
    apply E.intoQbar.injective
    rw [entry, map_ratCast]
  obtain ⟨w, wPos, fibresW⟩ := G.exists_shoreGridWidth reduced coreNe notHardD false
  have countPos : 0 < G.count := Fin.pos_iff_nonempty.mpr inferInstance
  have fibres (s : Cube e) : Nat.card {x : Dm 0 // classOf x = s} = G.count * w := by
    rw [← card_wordFibre G.leftCoordinate (fun pr => fibresW pr) s]
    exact Nat.card_congr (Equiv.subtypeEquiv ((Equiv.Set.univ (Fin q)).trans Lx) fun x => Iff.rfl)
  let access := paid.comp (constantDomainChargedClassStructuredFiniteQuery E.planarHomBasis M
    (Fin.elim0 : Fin 0 → Fin q → E.K) Dm B NoUnaryPlacement (fun _ : Fin 1 => probe) 0
    (fun _ => hprobe) classOf (fun _ => 1) (fun _ => 0) (G.count * w) (Nat.mul_pos countPos wPos)
    fibres Y reads)
  -- the frame of Theorem 21.8 on the word palette `{U}` with its strict point `T`
  have : Infinite E.K := Infinite.of_injective (Nat.cast : ℕ → E.K) Nat.cast_injective
  let Neutral : Set (CubeMatrix e E.K) := {A | ∃ l, (fun _ : Fin 1 => (0 : ℤ)) l = 0 ∧ Y l = A}
  let Ternary := Set.range (Code.cycleTable Y (Fin.elim0 : Fin 0 → Fin 3 → Fin 1))
  have hY : Y 0 ∈ mixedFrame Neutral Ternary :=
    @subset_closure _ (matrixFrameTopology (Cube e) E.K) _ _
      (PlacedBinaryValue.of_binary (SymPlGH.PlanarBinaryGraphValue.of_label _ _ ⟨0, rfl, rfl⟩))
  let d0 : ℚ := (scale : ℚ) ^ 2 * ∏ h, (1 + pq h ^ 2)
  have d0Pos : 0 < d0 := mul_pos (pow_pos scalePos 2) (Finset.prod_pos fun h _ => by positivity)
  let T : CubeMatrix e E.K := ((d0⁻¹ : ℚ) : E.K) • (Y 0 * (Y 0)ᵀ)
  have member : T ∈ mixedFrame Neutral Ternary :=
    mixedFrame_smul _ _ (mixedFrame_mul _ _ hY (mixedFrame_transpose _ _ hY)) _
  let r (h : Fin e) : ℝ := cubeGramParameter (pq h : ℝ)
  have strict (h : Fin e) : 0 < r h ∧ r h < 1 :=
    cubeGramParameter_strict (by exact_mod_cast (param h).1) (by exact_mod_cast (param h).2)
  have realT (x y : Cube e) :
      ((d0⁻¹ * ∑ u, W x u * W y u : ℚ) : ℝ) = tensor r x y := by
    have gram : (∑ u, tensor (fun h => (pq h : ℝ)) x (π u) * tensor (fun h => (pq h : ℝ)) y (π u)) =
        (∏ h, (1 + (pq h : ℝ) ^ 2)) * tensor r x y := by
      rw [Equiv.sum_comp π (fun z => tensor (fun h => (pq h : ℝ)) x z *
        tensor (fun h => (pq h : ℝ)) y z)]
      exact tensor_gram _ x y
    have d0Real : ((d0 : ℚ) : ℝ) = ((scale : ℚ) : ℝ) ^ 2 * ∏ h, (1 + (pq h : ℝ) ^ 2) := by
      simp [d0]
    have d0ne : ((d0 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast d0Pos.ne'
    push_cast
    simp only [W, Rat.cast_mul, ratCast_cubeCoordinateProduct]
    have regroup : (∑ u, ((scale : ℚ) : ℝ) * tensor (fun h => (pq h : ℝ)) x (π u) *
        (((scale : ℚ) : ℝ) * tensor (fun h => (pq h : ℝ)) y (π u))) =
        ((scale : ℚ) : ℝ) ^ 2 * ∑ u, tensor (fun h => (pq h : ℝ)) x (π u) *
          tensor (fun h => (pq h : ℝ)) y (π u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [regroup, gram, d0Real]
    have hd : ((scale : ℚ) : ℝ) ^ 2 * ∏ h, (1 + (pq h : ℝ) ^ 2) ≠ 0 := d0Real ▸ d0ne
    rw [show ((scale : ℚ) : ℝ) ^ 2 * ((∏ h, (1 + (pq h : ℝ) ^ 2)) * tensor r x y) =
      (((scale : ℚ) : ℝ) ^ 2 * ∏ h, (1 + (pq h : ℝ) ^ 2)) * tensor r x y by ring,
      ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  have read (x y : Cube e) : E.complexEmbedding (T x y) = (tensor r x y : ℂ) := by
    have ratT : T x y = ((d0⁻¹ * ∑ u, W x u * W y u : ℚ) : E.K) := by
      simp only [T, Matrix.smul_apply, Y, smul_eq_mul]
      push_cast
      rfl
    rw [ratT, map_ratCast, ← realT, Complex.ofReal_ratCast]
  obtain ⟨g, group, frame, -, -, traceForm, -, -⟩ :=
    SymPlGH.Structure.Frame.frame_of_strictClosurePoint P E Y (fun _ => 0)
      (Fin.elim0 : Fin 0 → Fin 3 → Fin 1) notHard (fun l => l.elim0) access T member r strict read
  have traceNe : (Y 0).trace ≠ 0 := by
    have : (Y 0).trace = ((∑ s, W s s : ℚ) : E.K) := by
      simp only [Matrix.trace, Matrix.diag, Y]
      push_cast
      rfl
    rw [this, Rat.cast_ne_zero]
    exact (Finset.sum_pos (fun s _ => Wpos s s) Finset.univ_nonempty).ne'
  obtain ⟨c', α, β, spanEq⟩ := spanTable_of_tiedProductDiagonal group (Y 0) (traceForm (Y 0) hY traceNe)
  obtain ⟨b₀, hb⟩ := exists_translation_of_spanTable π (scale : ℚ) scalePos pq param c' α β
    (fun s u => spanEq s u)
  refine ⟨wordToCube b₀, fun x => ?_⟩
  change b x = fun j => xor (a x j) (wordToCube b₀ j)
  rw [hπ x, hb, ← wordToCube_cubeWord (fun j => xor (a x j) (wordToCube b₀ j)), cubeWord_xor,
    cubeWord_wordToCube]

end SymPlGH.Structure.Cross

namespace SymPlGH.Assembly

/-- **(for Theorem 24.2)**, ordinary mode: the cross grid with its probes and the
alignment of the two labellings. -/
theorem ordinaryGridInputs : OrdinaryGridInputs :=
  SymPlGH.Structure.Cross.ordinaryGridInputs_of SymPlGH.Structure.Cross.ordinaryWordTranslation

/-- **Theorem 24.2.** -/
theorem gridStructure : GridStructure :=
  gridStructure_of sortedGridInputs ordinaryGridInputs

end SymPlGH.Assembly
