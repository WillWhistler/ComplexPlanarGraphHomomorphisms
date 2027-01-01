module

public import SymPlGH.Hardness.Sorted.PumpTiedFree
public import SymPlGH.Hardness.Sorted.PumpPackage
public import SymPlGH.Hardness.Sorted.ShorePaid
public import SymPlGH.Hardness.Sorted.PumpNative
public import SymPlGH.Structure.Cross.TwinData
public import SymPlGH.Hardness.Sorted.ThreadClauseProof

/-!
# (Section 28): the palette of a threaded atom over its palette field

See Section 28. From the lift of a nonhard sorted edge, its paid
fixed pump and drawings of a threaded atom `T` and of its conjugate mirror,
the data of the drawn palette over the palette field carries the eight
physical labels of the paid language (`labelFamily8`); these labels reduce
to the sorted edge (`physical_access`): the paid pieces reduce to the
original block (`binaryPaletteAccessOn_of_paidPieces`), the field moves
along the embedding of the lift field, and the original block is the
sorted edge scaled by `κ⁻¹`. Hence the plane graphs over finitely many
tied-free binaries of `{D, T}` reduce to the sorted edge
(`paletteAccess_frameActual_pumpPal`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement SymPlGH.GHStatement Channel Pump SymPlGH.Hardness.Ordinary
open SymPlGH.HolantNetwork PlanarHom.Complexity.MixedCode SymPlGH.Assembly
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {e : ℕ}

/-- The symmetric block is homogeneous. -/
theorem symmetricBlock_smul' {K : Type} [CommRing K] {l r : ℕ} (c : K)
    (B : Fin l → Fin r → K) (i j : Fin (l + r)) :
    symmetricBlock (fun x y => c * B x y) i j = c * symmetricBlock B i j := by
  unfold symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

/-- **The original block reduces to the sorted edge**: it is the sorted
edge scaled by `κ⁻¹`. -/
theorem original_to_sorted {F₀ : ExactFieldPresentation} {l r : ℕ} {B : Fin l → Fin r → F₀.K}
    {c d : ℕ} (D : TwinPhaseCompletionData F₀ l r c d) {κ : F₀.K} (hκ : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)) :
    Nonempty (PublicFiniteQuery D.originalPresentation.symmetricBlockPresentation
      (EdgeProblem.sorted F₀ B).member.2) := by
  rw [original_eq D hκ scaled]
  let P := (unmarkedPresentation F₀ B).symmetricBlockPresentation
  have same : (unmarkedPresentation F₀ (fun x y => κ⁻¹ * B x y)).symmetricBlockPresentation =
      P.edgeScale κ⁻¹ := by
    unfold SymPlGH.TwoSorted.Presentation.symmetricBlockPresentation Presentation.edgeScale
      SymmetricInteraction.edgeScale unmarkedPresentation
    congr 1
    congr 1
    funext i j
    exact symmetricBlock_smul' κ⁻¹ B i j
  rw [same]
  exact ⟨edgeScaledToOriginalStructuredFiniteQuery P κ⁻¹ (value (P.edgeScale κ⁻¹)) (value P)
    (value_edgeScale P κ⁻¹)⟩

section Language

variable {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
  {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} (L : PumpLanguage D lab ρ Rc S width)

/-- **The physical labels reduce to the sorted edge**, over any field
containing the lift field. -/
theorem physical_access {B : Fin l → Fin r → F₀.K} {κ : F₀.K} (hκ : κ ≠ 0)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
    (E : ExactFieldPresentation) (φ : F₀.K →ₐ[ℚ] E.K) :
    BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin 8 => (0 : ℤ)))
      (EdgeProblem.sorted F₀ B).member.2 E (fun j x y => φ (L.labels j x y)) := by
  obtain ⟨q1⟩ := binaryPaletteAccessOn_of_paidPieces L.Q L.labels L.pieces L.shores
  obtain ⟨hq⟩ := original_to_sorted D hκ scaled
  exact ⟨(hq.comp q1).comp (promiseFieldMapStructuredFiniteQuery (Pr := undirectedPromise)
    F₀.planarHomBasis E.planarHomBasis φ L.labels (fun _ => 0))⟩

/-- **The eight physical labels over a larger field.** -/
def labelFamily8 (E : ExactFieldPresentation) (φ : F₀.K →ₐ[ℚ] E.K) (δ : ℝ) (hwidth : width ≠ 0)
    (ha : a ≠ 0) (hq : q ≠ 0) : LabelFamily L E φ δ where
  b := 8
  M j x y := φ (L.labels j x y)
  tables := physTables D lab ρ δ Rc
  charge := physCharge
  readScale j := φ (physReadScale F₀ width a q j)
  readScale_ne j := by
    rw [ne_eq, map_eq_zero_iff φ φ.injective]
    fin_cases j <;> simp [physReadScale, hwidth, ha, hq]
  ι8 := id
  hM _ _ _ := rfl
  hT _ := rfl
  hC _ := rfl
  hR _ := rfl

/-- The cup label of the eight-label family vanishes off the left shore. -/
theorem labelFamily8_cupOff (E : ExactFieldPresentation) (φ : F₀.K →ₐ[ℚ] E.K) (δ : ℝ)
    (hwidth : width ≠ 0) (ha : a ≠ 0) (hq : q ≠ 0) (x y : Fin (l + r))
    (h : ¬ (nativeColourTag x = 0 ∧ nativeColourTag y = 0)) :
    (labelFamily8 L E φ δ hwidth ha hq).M (5 : Fin 8) x y = 0 := by
  change φ (shoreMask 0 0 x y * L.Q.tables L.labelTie x y) = 0
  rw [shoreMask, ite_eq_right h, zero_mul, map_zero]

end Language

/-- A colour of the root block. -/
theorem exists_rootColour {h : ℕ} {host : Presentation h} {F : ExactFieldPresentation}
    {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal) (z : Cube e) (u : Fin P.a) :
    ∃ c₀, P.blockOf c₀ = .inl P.l₀ := by
  let c := P.lab.symm ((P.l₀, z), u)
  have hpos : 0 < Nat.card {x : crossDomains P.l P.r P.tag₀ // P.D.quotientClass x.val = c} := by
    rw [P.widths]; exact Nat.pos_of_ne_zero (P.w_ne _)
  obtain ⟨⟨⟨x, hx⟩, hxc⟩⟩ := Nat.card_pos_iff.mp hpos |>.1
  refine ⟨x, ?_⟩
  rw [P.blockOf_eq, ite_eq_left ((nativeColourTag_eq_iff x _).mpr hx)]
  simp only at hxc
  rw [hxc]
  simp [c]

open ThreadPumpAtom ThreadClauseProof in
/-- **Access of the tied-free binaries of the pump palette** (Lemma 21.5 at the
palette `{D, T}` of Theorem 28.6): for the lift of a nonhard sorted edge with its
paid fixed pump, drawings of `T` and of its conjugate mirror, and the lift
field embedded in the palette field `F`, the plane graphs over finitely many
tied-free binaries of `pumpPal a ρ T` reduce to the sorted edge. -/
theorem paletteAccess_frameActual_pumpPal :
    ∀ {e : ℕ} (F : ExactFieldPresentation) (a : ℕ) (ρ : Fin e → ℝ) (T : Cycles.Tensor e)
      (F₀ : ExactFieldPresentation) (old : F₀.K →+* F.K) (l r q : ℕ) (B : Fin l → Fin r → F₀.K)
      (D : TwinPhaseCompletionData F₀ l r q q) (κ : F₀.K) (w : Fin 2 → ℕ) (k : ℕ)
      (lab : Fin q ≃ Lab k e × Fin a)
      (Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)))
      (d : ℕ) (cube : Fin d ≃ Cube e) (blk : Fin k)
      (_hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
      (_hK : (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)).IsHadamard)
      (_hfix : RatioDiagonal (cubeR lab ρ) (Matrix.of fun i j => F₀.complexEmbedding (D.core i j)))
      (_tors : ∀ i j, D.core i j ^ D.period = 1) (S : D.PaidQuotientPump 0) (i₀ : Fin q)
      (_hpos : 0 < S.real_table i₀ i₀)
      (_hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ),
      (∀ z, F.complexEmbedding (old z) = F₀.complexEmbedding z) → κ ≠ 0 →
      (∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) * D.rightPhase y)) →
      (∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s) →
      (∀ s, w s ≠ 0) → ¬ IsTuringHard (EdgeProblem.sorted F₀ B).member.2 →
      AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk T →
      AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk (Cycles.mirrorT T) →
      ∀ (b : ℕ) (Ms : Fin b → SymPlGH.IsingProbes.CubeMatrix e F.K), (∀ i, Ms i ∈ PumpOne.frameActual F (pumpPal a ρ T)) →
        Sorted.PaletteAccess (EdgeProblem.sorted F₀ B).member.2 F Ms (fun _ => 0) := by
  intro e F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK hfix tors S i₀ hpos hcube hold hκ
    scaled hwid hw notHard hdr hdrm b Ms hMs
  let φ : F₀.K →ₐ[ℚ] F.K := old.toRatAlgHom
  have hφ : ∀ z, F.complexEmbedding (φ z) = F₀.complexEmbedding z := hold
  have ha : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (lab i₀).2)
  have hq : q ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos i₀)
  obtain ⟨L⟩ := exists_pumpLanguageData D lab ρ hρ hK hfix Rc tors S i₀ hpos hcube (w 0) (hwid 0)
  let X := labelFamily8 L F φ (S.real_table i₀ i₀) (hw 0) ha hq
  let host := (EdgeProblem.sorted F₀ B).member.2
  let P := pumpAtomData host notHard hκ scaled hwid hw X cube blk
  have cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
      P.M P.labelTieLabel x y = 0 := fun x y h =>
    labelFamily8_cupOff L F φ (S.real_table i₀ i₀) (hw 0) ha hq x y h
  have atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n → Nonempty (P.Atom n f) := by
    intro n f hf
    unfold pumpPal at hf
    split_ifs at hf with h2 h4
    · subst h2
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_bitEdge host notHard hκ scaled hwid hw hφ cube blk i₀ hpos hcube X
    · subst h4
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_of_sided host notHard hκ scaled hwid hw hφ X cube blk tors hdr
    · exact hf.elim
  have mirrors : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n →
      Nonempty (P.Atom n (Cycles.mirrorT f)) := by
    intro n f hf
    unfold pumpPal at hf
    split_ifs at hf with h2 h4
    · subst h2
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_bitEdge_mirror host notHard hκ scaled hwid hw hφ cube blk i₀ hpos hcube X
    · subst h4
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_of_sided host notHard hκ scaled hwid hw hφ X cube blk tors hdrm
    · exact hf.elim
  have equality : Nonempty (P.Atom 3 Cycles.eq3) := atom_eq3 host notHard hκ scaled hwid hw hφ X cube blk ha
  exact paletteAccess_frameActual_of_atomData P ha cupOff (pumpPal a ρ T) atoms mirrors equality
    (physical_access L hκ scaled F φ) Ms hMs

end SymPlGH.Hardness.Sorted.PumpCtor
