module

public import SymPlGH.Hardness.Sorted.PumpRootLabels
public import SymPlGH.Hardness.Sorted.PumpThreadAccess
public import SymPlGH.Hardness.Sorted.CyclesTied

/-!
# (Section 28): the drawn data for the base tensors of the pump palette

See Section 28. For the lift of a
nonhard sorted edge with its paid fixed pump, drawings of the threaded atom
`T` and of its conjugate mirror, and a tied binary frame on the frame of
the tied-free binaries of `{D, T}`, every finite list of base tensors that
are atoms, mirrors, `eq3` or zero-free tied edges with weights in the
palette field is served by ONE datum of a drawn palette over a finite
extension of the palette field (`drawnBaseData_pumpPal`): the atoms, their
mirrors and `eq3` are drawn atoms, and every zero-free tied edge is a paid
label reading the tied table on the root block (`exists_rootLabels` with
`classTied_mem_component`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.PumpCtor

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement SymPlGH.GHStatement Channel Pump SymPlGH.Hardness.Ordinary
open SymPlGH.HolantNetwork PlanarHom.Complexity.MixedCode SymPlGH.Assembly SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical ComplexConjugate

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

variable {e : ℕ}

/-- The weights of a zero-free tied edge with weights in the field of `F`,
read in `F`. -/
theorem exists_tiedWeights {G : Type} (group : Fin e → G) (F : ExactFieldPresentation)
    (w : G → Bool → ℂ) (hw : ∀ g t, w g t ∈ F.complexEmbedding.fieldRange)
    (h0 : ∀ j, Cycles.tiedPrimal w j ≠ 0) :
    ∃ w' : G × Bool → F.K, (∀ j, w' j ≠ 0) ∧
      ∀ x y, F.complexEmbedding (tiedBinaryWeight group w' x y) =
        Cycles.ofBinary (Cycles.tiedEdge group w) [x, y] := by
  have hmem : ∀ j, Cycles.tiedPrimal w j ∈ F.complexEmbedding.fieldRange := by
    intro j
    unfold Cycles.tiedPrimal
    split_ifs
    · exact add_mem (hw _ _) (hw _ _)
    · exact sub_mem (hw _ _) (hw _ _)
  choose w' hw' using fun j => (RingHom.mem_fieldRange).mp (hmem j)
  refine ⟨w', fun j h => h0 j (by rw [← hw' j, h, map_zero]), fun x y => ?_⟩
  rw [show F.complexEmbedding (tiedBinaryWeight group w' x y) =
      tiedBinaryWeight group (fun j => F.complexEmbedding (w' j)) x y from
    map_tiedBinaryWeight F.complexEmbedding.toMonoidHom group w' x y]
  simp only [hw']
  rw [← Cycles.tiedEdge_eq_tiedBinaryWeight]
  rfl

section Atoms

open ThreadPumpAtom ThreadClauseProof

variable {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host)
  {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
  {B : Fin l → Fin r → F₀.K} {κ : F₀.K} (hκ : κ ≠ 0)
  (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
    D.rightPhase y))
  {w : Fin 2 → ℕ} (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
  (hw : ∀ s, w s ≠ 0)
  {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
  {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
  {S : D.PaidQuotientPump 0} {width : ℕ} {L : PumpLanguage D lab ρ Rc S width}
  {E : ExactFieldPresentation} {φ : F₀.K →ₐ[ℚ] E.K}
  (hφ : ∀ z, E.complexEmbedding (φ z) = F₀.complexEmbedding z) (i₀ : Fin q)
  (X : LabelFamily L E φ (S.real_table i₀ i₀)) {d : ℕ} (cube : Fin d ≃ Cube e) (blk : Fin k)

include hφ in
/-- **The atoms of the pump palette, their mirrors and `eq3` are drawn atoms**
of the packaged data. -/
theorem pumpPal_atoms (tors : ∀ i j, D.core i j ^ D.period = 1) (hpos : 0 < S.real_table i₀ i₀)
    (hcube : S.real_table.map ((↑) : ℝ → ℂ) = (S.real_table i₀ i₀ : ℂ) • cubeR lab ρ)
    (ha : a ≠ 0) {T : Cycles.Tensor e}
    (hdr : AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk T)
    (hdrm : AtomDrawn D w lab (fun _ => ()) () (stdTables _ Rc) stdCharge stdSides cube blk
      (Cycles.mirrorT T)) :
    (∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n →
      Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom n f)) ∧
    (∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pumpPal a ρ T n →
      Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom n (Cycles.mirrorT f))) ∧
    Nonempty ((pumpAtomData host notHard hκ scaled hwid hw X cube blk).Atom 3 Cycles.eq3) := by
  refine ⟨fun {n f} hf => ?_, fun {n f} hf => ?_,
    atom_eq3 host notHard hκ scaled hwid hw hφ X cube blk ha⟩
  · unfold pumpPal at hf
    split_ifs at hf with h2 h4
    · subst h2
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_bitEdge host notHard hκ scaled hwid hw hφ cube blk i₀ hpos hcube X
    · subst h4
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_of_sided host notHard hκ scaled hwid hw hφ X cube blk tors hdr
    · exact hf.elim
  · unfold pumpPal at hf
    split_ifs at hf with h2 h4
    · subst h2
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_bitEdge_mirror host notHard hκ scaled hwid hw hφ cube blk i₀ hpos hcube X
    · subst h4
      rw [Set.mem_singleton_iff.mp hf]
      exact atom_of_sided host notHard hκ scaled hwid hw hφ X cube blk tors hdrm
    · exact hf.elim

end Atoms

/-- **The eight labels inside a larger family over a larger field.** -/
def labelFamilyExtend {F₀ : ExactFieldPresentation} {l r q : ℕ} {D : TwinPhaseCompletionData F₀ l r q q}
    {k a : ℕ} {lab : Fin q ≃ Lab k e × Fin a} {ρ : Fin e → ℝ}
    {Rc : RatioCube lab ρ (Matrix.of fun i j => F₀.complexEmbedding (D.core i j))}
    {S : D.PaidQuotientPump 0} {width : ℕ} {L : PumpLanguage D lab ρ Rc S width}
    {E : ExactFieldPresentation} {φ : F₀.K →ₐ[ℚ] E.K} {δ : ℝ} (X : LabelFamily L E φ δ)
    (E' : ExactFieldPresentation) (embed : E.K →ₐ[ℚ] E'.K) {b' : ℕ}
    (M' : Fin b' → Matrix (Fin (l + r)) (Fin (l + r)) E'.K) (ι : Fin X.b → Fin b')
    (hι : Function.Injective ι) (hM : ∀ j x y, M' (ι j) x y = embed (X.M j x y)) :
    LabelFamily L E' (embed.comp φ) δ where
  b := b'
  M := M'
  tables := Function.extend ι X.tables 0
  charge := Function.extend ι X.charge 0
  readScale := Function.extend ι (fun j => embed (X.readScale j)) 1
  readScale_ne j := by
    by_cases hj : ∃ i, ι i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hι.extend_apply]
      exact (map_ne_zero_iff embed embed.injective).mpr (X.readScale_ne i)
    · rw [Function.extend_apply' _ _ _ hj]
      exact one_ne_zero
  ι8 := ι ∘ X.ι8
  hM j x y := by
    simp only [Function.comp_apply, hM, X.hM, AlgHom.comp_apply]
  hT j := by
    simp only [Function.comp_apply, hι.extend_apply, X.hT]
  hC j := by
    simp only [Function.comp_apply, hι.extend_apply, X.hC]
  hR j := by
    simp only [Function.comp_apply, hι.extend_apply, X.hR, AlgHom.comp_apply]

open ThreadPumpAtom ThreadClauseProof in
/-- **The drawn data for the base tensors of the pump palette** (for Theorem 28.1): for the lift of
a nonhard sorted edge with its paid fixed
pump, drawings of `T` and of its conjugate mirror, and a tied binary frame on
the frame of the tied-free binaries of `pumpPal a ρ T`, every finite list of
atoms, mirrors, `eq3` and zero-free tied edges with weights in the palette
field is served by one datum of a drawn palette over a finite extension `E`
of the palette field: the atoms, mirrors and `eq3` are drawn atoms, and every
zero-free tied edge is a paid label reading it on the root block. -/
theorem drawnBaseData_pumpPal :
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
      ∀ {G : Type} [Fintype G] (group : Fin e → G) (frame : TiedBinaryFrame group F.K),
      frame.matrices = Cycles.frameZero F (pumpPal a ρ T) →
      ∀ (m : ℕ) (L : Fin m → (_ : ℕ) × Cycles.Tensor e),
        (∀ i, ((L i).2 ∈ pumpPal a ρ T (L i).1 ∨
            (∃ f₀ ∈ pumpPal a ρ T (L i).1, (L i).2 = fun l => conj (f₀ l.reverse)) ∨
            ((L i).1 = 3 ∧ (L i).2 = Cycles.eq3)) ∨
          ((L i).1 = 2 ∧ ∃ v : G → Bool → ℂ, (∀ g t, v g t ∈ F.complexEmbedding.fieldRange) ∧
            (∀ j, Cycles.tiedPrimal v j ≠ 0) ∧ (L i).2 = Cycles.ofBinary (Cycles.tiedEdge group v))) →
        ∃ (E : ExactFieldPresentation) (new : F.K →ₐ[ℚ] E.K) (pal₁ : ℕ → Set (Cycles.Tensor e))
          (P : PumpAtomData (EdgeProblem.sorted F₀ B).member.2 E pal₁) (hd : P.d = d),
          (∀ z, E.complexEmbedding (new z) = F.complexEmbedding z) ∧
          (∀ y, cube (Fin.cast hd y) = P.cube y) ∧
          BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ)))
            (EdgeProblem.sorted F₀ B).member.2 E P.M ∧
          (∃ c₀, P.blockOf c₀ = .inl P.l₀) ∧
          ∀ i,
            (((L i).2 ∈ pumpPal a ρ T (L i).1 ∨
                (∃ f₀ ∈ pumpPal a ρ T (L i).1, (L i).2 = fun l => conj (f₀ l.reverse)) ∨
                ((L i).1 = 3 ∧ (L i).2 = Cycles.eq3)) → Nonempty (P.Atom (L i).1 (L i).2)) ∧
            (((L i).1 = 2 ∧ ∃ v : G → Bool → ℂ, (∀ g t, v g t ∈ F.complexEmbedding.fieldRange) ∧
                (∀ j, Cycles.tiedPrimal v j ≠ 0) ∧ (L i).2 = Cycles.ofBinary (Cycles.tiedEdge group v)) →
              ∃ (pl : Fin P.b) (c : E.K), c ≠ 0 ∧
                ∀ y y' : P.BlockColour,
                  E.complexEmbedding (P.M pl y.1 y'.1) =
                    E.complexEmbedding c * (L i).2 [P.cube (P.cubeColour y), P.cube (P.cubeColour y')]) := by
  intro e F a ρ T F₀ old l r q B D κ w k lab Rc d cube blk hρ hK hfix tors S i₀ hpos hcube hold hκ
    scaled hwid hw notHard hdr hdrm G _ group frame hframe m L hL
  let φ : F₀.K →ₐ[ℚ] F.K := old.toRatAlgHom
  have hφ : ∀ z, F.complexEmbedding (φ z) = F₀.complexEmbedding z := hold
  have ha : a ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos (lab i₀).2)
  have hq : q ≠ 0 := Nat.pos_iff_ne_zero.mp (Fin.pos i₀)
  obtain ⟨Lg⟩ := exists_pumpLanguageData D lab ρ hρ hK hfix Rc tors S i₀ hpos hcube (w 0) (hwid 0)
  let X := labelFamily8 Lg F φ (S.real_table i₀ i₀) (hw 0) ha hq
  let host := (EdgeProblem.sorted F₀ B).member.2
  let P := pumpAtomData host notHard hκ scaled hwid hw X cube blk
  have cupOff : ∀ x y, ¬ (nativeColourTag x = P.tag₀ ∧ nativeColourTag y = P.tag₀) →
      P.M P.labelTieLabel x y = 0 := fun x y h =>
    labelFamily8_cupOff Lg F φ (S.real_table i₀ i₀) (hw 0) ha hq x y h
  obtain ⟨atoms, mirrors, equality⟩ :=
    pumpPal_atoms host notHard hκ scaled hwid hw hφ i₀ X cube blk tors hpos hcube ha hdr hdrm
  -- the tied weights read in the palette field (all ones for the other entries)
  have hW : ∀ i, ∃ W : G × Bool → F.K, (∀ j, W j ≠ 0) ∧
      (((L i).1 = 2 ∧ ∃ v : G → Bool → ℂ, (∀ g t, v g t ∈ F.complexEmbedding.fieldRange) ∧
          (∀ j, Cycles.tiedPrimal v j ≠ 0) ∧ (L i).2 = Cycles.ofBinary (Cycles.tiedEdge group v)) →
        ∀ x y, F.complexEmbedding (tiedBinaryWeight group W x y) = (L i).2 [x, y]) := by
    intro i
    by_cases hz : (L i).1 = 2 ∧ ∃ v : G → Bool → ℂ, (∀ g t, v g t ∈ F.complexEmbedding.fieldRange) ∧
        (∀ j, Cycles.tiedPrimal v j ≠ 0) ∧ (L i).2 = Cycles.ofBinary (Cycles.tiedEdge group v)
    · obtain ⟨-, v, hv, hv0, hvL⟩ := hz
      obtain ⟨W, hW0, hWr⟩ := exists_tiedWeights group F v hv hv0
      exact ⟨W, hW0, fun _ x y => by rw [hWr, hvL]⟩
    · exact ⟨fun _ => 1, fun _ => one_ne_zero, fun h => absurd h hz⟩
  choose W hW0 hWr using hW
  let Xt : Fin m → CubeMatrix e F.K := fun i => Matrix.of fun x y => tiedBinaryWeight group (W i) x y
  have hX0 : ∀ i z z', Xt i z z' ≠ 0 := fun i z z' => by
    show tiedBinaryWeight group (W i) z z' ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hW0 i _
  have hXY : ∀ i, Xt i ∈ matrixAllOnesComponent (Cycles.frameZero F (pumpPal a ρ T)) Cycles.frameZero_ones :=
    fun i => by
      have hm := Cycles.classTied_mem_component F (pumpPal a ρ T) group frame hframe
        (Cycles.frameZero F (pumpPal a ρ T)) Cycles.frameZero_ones
        (fun A hA B hB => Cycles.frameZero_hadamard hA hB) le_rfl 1 (W i)
      have e1 : Xt i = fun x y => 1 * tiedBinaryWeight group (W i) x y := by
        funext x y; simp [Xt]
      rw [e1]
      exact hm
  obtain ⟨E, embed, b', M', ι, pl, hE, hι, hM, accE, hroot⟩ :=
    exists_rootLabels P ha cupOff (pumpPal a ρ T) atoms mirrors equality
      (physical_access Lg hκ scaled F φ) Xt hX0 hXY
  have hφE : ∀ z, E.complexEmbedding ((embed.comp φ) z) = F₀.complexEmbedding z := by
    intro z
    simp only [ExactFieldPresentation.complexEmbedding, RingHom.comp_apply, AlgHom.comp_apply]
    rw [hE]
    exact hφ z
  let X' := labelFamilyExtend X E embed M' ι hι hM
  let P' := pumpAtomData host notHard hκ scaled hwid hw X' cube blk
  obtain ⟨atoms', mirrors', equality'⟩ :=
    pumpPal_atoms host notHard hκ scaled hwid hw hφE i₀ X' cube blk tors hpos hcube ha hdr hdrm
  refine ⟨E, embed, _, P', rfl, fun z => ?_, fun _ => rfl, accE,
    exists_rootColour P' (lab i₀).1.2 (lab i₀).2, fun i => ⟨fun hA => ?_, fun hZ => ?_⟩⟩
  · simp only [ExactFieldPresentation.complexEmbedding, RingHom.comp_apply]
    rw [hE]
  · rcases hA with hf | ⟨f₀, hf, he⟩ | ⟨h3, he⟩
    · exact atoms' hf
    · rw [he]; exact mirrors' hf
    · have key : ∀ x : (_ : ℕ) × Cycles.Tensor e, x.1 = 3 → x.2 = Cycles.eq3 →
          Nonempty (P'.Atom x.1 x.2) := by
        rintro ⟨n, f⟩ h3' he'
        simp only at h3' he'
        subst h3' he'
        exact equality'
      exact key (L i) h3 he
  · refine ⟨pl i, 1, one_ne_zero, fun y y' => ?_⟩
    have hy : P.rowBlock y.1 = some P.l₀ := (P.blockOf_eq_inl_iff y.1 P.l₀).mp y.2
    have hy' : P.rowBlock y'.1 = some P.l₀ := (P.blockOf_eq_inl_iff y'.1 P.l₀).mp y'.2
    change E.complexEmbedding (M' (pl i) y.1 y'.1) = _
    rw [hroot i y.1 y'.1 hy hy', map_one, one_mul]
    simp only [ExactFieldPresentation.complexEmbedding, RingHom.comp_apply] at hWr ⊢
    rw [hE]
    have := hWr i hZ (P.cubeOf y.1) (P.cubeOf y'.1)
    convert this using 2
    · rfl
    · simp [PumpAtomData.cubeColour, PumpAtomData.cubeOf]
      exact ⟨rfl, rfl⟩

end SymPlGH.Hardness.Sorted.PumpCtor
