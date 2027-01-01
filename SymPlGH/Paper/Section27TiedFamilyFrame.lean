module

public import SymPlGH.Paper.Section21IsingFamiliesComplexClosure
public import SymPlGH.Paper.Standalone.CSPHard.Main

@[expose] public section

/-!
# The tied Ising family of Section 27 over the exact field

Section 27 assumes that the signature set has a tied Ising family: the component `𝒴` of the
closure of the binary gadget values through the all-ones matrix (complex matrices, Section 21)
is the tied Ising family of a grouping `grp` of the bits. Here this complex hypothesis gives the
tied binary frame over the exact field on which the extended gadget values are built.

* `isTiedProductDiagonal_of_map`: a matrix over a field whose image under a field embedding is a
  tied product diagonal is one itself.
* `gadgetClosure_hadamard`: the closure of the binary gadget values is closed under the entrywise
  product.
* `exists_frame_noMirror`: the exact closure of the binary gadget values carries a tied binary
  frame over `grp`.
* `frameZero_eq_noMirror`: for a set closed under conjugate mirror images, adding the conjugate
  mirrors of the atoms as generators does not change the exact closure.
* `exists_frame_of_tiedIsingFamily`: the tied binary frame of Section 27, from the printed
  hypothesis.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section27TiedFamily

open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.Core SymPlGH
open SymPlGH.Hardness.Sorted.Cycles
open SymPlGH.Paper.IsingFamilies
open SymPlGH.Paper.Standalone.CSPHard
open PlanarHom.Boolean (Cube)
open PlanarCounting.Statement (ExactFieldPresentation)
open MvPolynomial
open scoped Classical Matrix

variable {e m : ℕ}

/-! ### Descent of tied product diagonals -/

/-- A matrix whose image under a field embedding is a tied product diagonal is a tied product
diagonal. -/
theorem isTiedProductDiagonal_of_map {K L : Type} [Field K] [Field L] (emb : K →+* L)
    (grp : Fin e → Fin m) {D : CubeMatrix e K}
    (h : IsTiedProductDiagonal grp (D.map emb)) : IsTiedProductDiagonal grp D := by
  obtain ⟨s, w, hD⟩ := h
  have entry : ∀ x y, emb (D x y) = if x = y then s * ∏ i, w (grp i) (x i) else 0 := by
    intro x y
    have := congrFun (congrFun hD x) y
    simpa [Matrix.diagonal_apply] using this
  have off : ∀ x y, x ≠ y → D x y = 0 := fun x y hxy =>
    emb.injective (by rw [entry, ite_eq_right hxy, map_zero])
  have dia : ∀ x, emb (D x x) = s * ∏ i, w (grp i) (x i) := fun x => by rw [entry, ite_eq_left rfl]
  by_cases hz : ∀ x, D x x = 0
  · refine ⟨0, fun _ _ => 1, ?_⟩
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [hz]
    · simp [Matrix.diagonal_apply_ne _ hxy, off x y hxy]
  push Not at hz
  obtain ⟨x0, hx0⟩ := hz
  have h0 : emb (D x0 x0) ≠ 0 := (map_ne_zero emb).mpr hx0
  rw [dia] at h0
  have hs : s ≠ 0 := left_ne_zero_of_mul h0
  have hw0 : ∀ i, w (grp i) (x0 i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) i (Finset.mem_univ i)
  let bits : Fin m → Bool := fun g => if h : ∃ i, grp i = g then x0 h.choose else false
  have hbits : ∀ i, w (grp i) (bits (grp i)) ≠ 0 := by
    intro i
    have hex : ∃ j, grp j = grp i := ⟨i, rfl⟩
    have := hw0 hex.choose
    simp only [bits, dite_eq_left hex]
    rwa [hex.choose_spec] at this
  let t : Cube e := fun i => bits (grp i)
  have hP : ∀ j : Fin e, ∏ k ∈ Finset.univ.erase j, w (grp k) (t k) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun k _ => hbits k
  have ht : D t t ≠ 0 := by
    intro h1
    have := dia t
    rw [h1, map_zero] at this
    exact mul_ne_zero hs (Finset.prod_ne_zero_iff.mpr fun i _ => hbits i) this.symm
  let flip : Fin e → Cube e := fun j => Function.update t j (!t j)
  let ρ : Fin m → K := fun g =>
    if h : ∃ i, grp i = g then D (flip h.choose) (flip h.choose) / D t t else 0
  have hρ : ∀ i, emb (ρ (grp i)) * w (grp i) (bits (grp i)) = w (grp i) (!bits (grp i)) := by
    intro i
    have hex : ∃ j, grp j = grp i := ⟨i, rfl⟩
    have hgj : grp hex.choose = grp i := hex.choose_spec
    have hρi : ρ (grp i) = D (flip hex.choose) (flip hex.choose) / D t t := by
      simp only [ρ, dite_eq_left hex]
    rw [hρi, map_div₀, dia, dia]
    have hflip : ∏ k, w (grp k) (flip hex.choose k) =
        w (grp hex.choose) (!t hex.choose) *
          ∏ k ∈ Finset.univ.erase hex.choose, w (grp k) (t k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ hex.choose)]
      congr 1
      · simp [flip]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hprod : ∏ k, w (grp k) (t k) =
        w (grp hex.choose) (t hex.choose) *
          ∏ k ∈ Finset.univ.erase hex.choose, w (grp k) (t k) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ hex.choose)).symm
    rw [hflip, hprod]
    have htj : t hex.choose = bits (grp i) := by
      show bits (grp hex.choose) = bits (grp i)
      rw [hgj]
    rw [htj, hgj]
    have h1 := hP hex.choose
    have h2 := hbits i
    field_simp
  refine ⟨D t t, fun g b => if b = bits g then 1 else ρ g, ?_⟩
  ext x y
  apply emb.injective
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, dia, map_mul, map_prod, dia, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hb : x i = bits (grp i)
    · simp [hb, t]
    · have hx : x i = !bits (grp i) := by
        cases h : x i <;> cases h' : bits (grp i) <;> simp_all
      show w (grp i) (x i) = w (grp i) (t i) *
        emb (if x i = bits (grp i) then 1 else ρ (grp i))
      rw [ite_eq_right hb, hx, ← hρ i]
      exact mul_comm _ _
  · rw [Matrix.diagonal_apply_ne _ hxy, off x y hxy]

/-! ### Topology -/

/-- Mapping the entries along a field embedding is continuous for the polynomial topologies. -/
theorem continuous_map_matrix {X K L : Type} [Field K] [Field L] (emb : K →+* L) :
    @Continuous _ _ (matrixFrameTopology X K) (matrixFrameTopology X L)
      (fun A : Matrix X X K => A.map emb) := by
  let : TopologicalSpace (X × X → K) := affinePolynomialTopology _ _
  let : TopologicalSpace (X × X → L) := affinePolynomialTopology _ _
  let : TopologicalSpace (Matrix X X K) := matrixFrameTopology _ _
  let : TopologicalSpace (Matrix X X L) := matrixFrameTopology _ _
  have hc : Continuous (fun x : X × X → K => emb ∘ x) := by
    rw [continuous_iff_isClosed]
    intro W hW
    rw [isClosed_affinePolynomialTopology_iff] at hW ⊢
    refine Set.Subset.antisymm (fun y hy => ?_) (subset_polynomialClosure _)
    show emb ∘ y ∈ W
    rw [← hW]
    intro P hP
    exact eval_comp_eq_zero_of_mem_polynomialClosure emb P (fun x hx => hP _ hx) hy
  exact continuous_induced_rng.mpr (hc.comp continuous_induced_dom)

section Closure

variable {F : ExactFieldPresentation} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)}

theorem scaled_subset_gadgetClosure : scaledGadgetMatrices F pal ⊆ gadgetClosure F pal :=
  fun Z hZ => subset_polynomialClosure _ ⟨Z, hZ, rfl⟩

theorem scaled_hadamard {A B : CubeMatrix e ℂ} (hA : A ∈ scaledGadgetMatrices F pal)
    (hB : B ∈ scaledGadgetMatrices F pal) : A ⊙ B ∈ scaledGadgetMatrices F pal := by
  obtain ⟨s, f, hf, hAf⟩ := hA
  obtain ⟨t, g, hg, hBg⟩ := hB
  refine ⟨s * t, _, NoMirror.genPal_hadamard hf hg, fun x y => ?_⟩
  simp only [Matrix.hadamard_apply, hAf, hBg, List.getD_cons_zero, List.getD_cons_succ]
  ring

/-- **The closure of the binary gadget values is closed under the entrywise product.** -/
theorem gadgetClosure_hadamard {A B : CubeMatrix e ℂ} (hA : A ∈ gadgetClosure F pal)
    (hB : B ∈ gadgetClosure F pal) : A ⊙ B ∈ gadgetClosure F pal := by
  let : TopologicalSpace (CubeMatrix e ℂ) := matrixFrameTopology _ _
  have step : ∀ B' ∈ scaledGadgetMatrices F pal, ∀ A' ∈ gadgetClosure F pal,
      A' ⊙ B' ∈ gadgetClosure F pal := by
    intro B' hB'
    exact gadgetClosure_subset_of_isClosed
      (gadgetClosure_isClosed.preimage (matrixFrame_hadamard_right_continuous B'))
      fun A' hA' => scaled_subset_gadgetClosure (scaled_hadamard hA' hB')
  exact gadgetClosure_subset_of_isClosed
    (W := {B' | A ⊙ B' ∈ gadgetClosure F pal})
    (gadgetClosure_isClosed.preimage (matrixFrame_hadamard_left_continuous A))
    (fun B' hB' => step B' hB' A hA) hB

end Closure

/-! ### The frame -/

section Frame

variable (F : ExactFieldPresentation) (pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e))
  (hpal : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n → ∀ l : List (Cube e), l.length = n →
    f l ∈ coeffField F)
  (grp : Fin e → Fin m)

/-- Over the exact field the tied product diagonals in the Walsh basis are the matrices whose
complex images lie in the complex tied Ising family. -/
theorem tied_iff_map_mem (A : CubeMatrix e F.K) :
    IsTiedProductDiagonal grp (binaryFourier A) ↔
      A.map F.complexEmbedding ∈ tiedIsingFamily grp := by
  have : CharZero F.K := F.charZero
  rw [mem_tiedIsingFamily_iff]
  constructor
  · intro h
    have h' := isTiedProductDiagonal_map (F := F) h
    rw [← binaryFourier_map] at h'
    exact exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier grp _ h'
  · rintro ⟨c, w, hcw⟩
    have h := isTiedProductDiagonal_binaryFourier_tiedTwoWeightMatrix grp c w
    rw [← hcw, binaryFourier_map] at h
    exact isTiedProductDiagonal_of_map F.complexEmbedding grp h

include hpal in
/-- **The tied binary frame over the exact field**, from the complex tied Ising family: if the
component of the complex closure of the binary gadget values through the all-ones matrix is the
tied Ising family of `grp`, the exact closure carries a tied binary frame over `grp`. -/
theorem exists_frame_noMirror
    (hY : matrixAllOnesComponent (gadgetClosure F pal) gadgetClosure_ones = tiedIsingFamily grp) :
    ∃ frame : TiedBinaryFrame grp F.K, frame.matrices = NoMirror.frameZero F pal := by
  have : CharZero F.K := F.charZero
  have : Infinite F.K := Infinite.of_injective _ Nat.cast_injective
  let : TopologicalSpace (CubeMatrix e F.K) := matrixFrameTopology _ _
  let : TopologicalSpace (CubeMatrix e ℂ) := matrixFrameTopology _ _
  let emb := F.complexEmbedding
  let CK := NoMirror.frameZero F pal
  let YK := matrixAllOnesComponent CK NoMirror.frameZero_ones
  have onesMap : (frameOnes : CubeMatrix e F.K).map emb = frameOnes := by
    ext x y
    simp [frameOnes]
  -- the component over the exact field maps into the complex tied family
  have down : ∀ A ∈ YK, IsTiedProductDiagonal grp (binaryFourier A) := by
    have irr : IsIrreducible ((fun A : CubeMatrix e F.K => A.map emb) '' YK) :=
      (matrixAllOnesComponent_isIrreducible CK NoMirror.frameZero_ones).image _
        (continuous_map_matrix emb).continuousOn
    have sub := subset_matrixAllOnesComponent (gadgetClosure F pal) gadgetClosure_ones
      (fun _ a _ b => gadgetClosure_hadamard a b) _
      (by
        rintro _ ⟨A, hA, rfl⟩
        exact map_mem_gadgetClosure (matrixAllOnesComponent_subset _ _ hA))
      irr ⟨frameOnes, frameOnes_mem_matrixAllOnesComponent _ _, onesMap⟩
    intro A hA
    rw [tied_iff_map_mem, ← hY]
    exact sub ⟨A, hA, rfl⟩
  -- the exact tied family lies in the exact component
  have up : ∀ A : CubeMatrix e F.K, IsTiedProductDiagonal grp (binaryFourier A) → A ∈ YK := by
    refine subset_matrixAllOnesComponent CK NoMirror.frameZero_ones
      (fun _ a _ b => NoMirror.frameZero_hadamard a b) _ ?_ (tiedFamily_isIrreducible grp) ?_
    · intro A hA
      rw [Set.mem_ofPred_eq, tied_iff_map_mem, ← hY] at hA
      exact mem_frameZero_of_map_mem hpal (matrixAllOnesComponent_subset _ _ hA)
    · show IsTiedProductDiagonal grp (binaryFourier frameOnes)
      rw [tied_iff_map_mem, onesMap, ← hY]
      exact frameOnes_mem_matrixAllOnesComponent _ _
  exact ⟨{ matrices := CK
           ones := NoMirror.frameZero_ones
           closed := NoMirror.frameZero_isClosed
           cone := fun A hA c => NoMirror.frameZero_smul hA c
           series := fun A hA B hB => NoMirror.frameZero_mul hA hB
           entrywise := fun A hA B hB => NoMirror.frameZero_hadamard hA hB
           component := fun A => ⟨down A, up A⟩ }, rfl⟩

end Frame

/-! ### Closure under conjugate mirror images -/

section Mirror

variable {S : Subfield ℂ} {pal : ℕ → Set (SymPlGH.Hardness.Sorted.Cycles.Tensor e)}

/-- For a palette closed under conjugate mirror images, the generation with the mirrors of the
atoms gives the gadgets of the palette. -/
theorem genPal_iff_noMirror
    (mirror : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n → mirrorT f ∈ pal n) {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e} :
    GenPal S pal n f ↔ NoMirror.GenPal S pal n f := by
  constructor
  · intro h
    induction h with
    | atom hf => exact .atom hf
    | atomMirror hf => exact .atom (mirror hf)
    | equality => exact .equality
    | congr _ hfg ih => exact .congr ih hfg
    | smul c hc _ ih => exact .smul c hc ih
    | juxt _ _ ih1 ih2 => exact .juxt ih1 ih2
    | contract _ ih => exact .contract ih
    | rotate _ ih => exact .rotate ih
  · intro h
    induction h with
    | atom hf => exact .atom hf
    | equality => exact .equality
    | congr _ hfg ih => exact .congr ih hfg
    | smul c hc _ ih => exact .smul c hc ih
    | juxt _ _ ih1 ih2 => exact .juxt ih1 ih2
    | contract _ ih => exact .contract ih
    | rotate _ ih => exact .rotate ih

/-- For a palette closed under conjugate mirror images, the exact closure of the binaries
generated with the mirrors of the atoms is the exact closure of the binary gadget values. -/
theorem frameZero_eq_noMirror (F : ExactFieldPresentation)
    (mirror : ∀ {n : ℕ} {f : SymPlGH.Hardness.Sorted.Cycles.Tensor e}, f ∈ pal n → mirrorT f ∈ pal n) :
    frameZero F pal = NoMirror.frameZero F pal := by
  have hreps : tiedFreeReps F pal 2 = NoMirror.tiedFreeReps F pal 2 := by
    ext c
    simp only [tiedFreeReps, NoMirror.tiedFreeReps, Set.mem_ofPred_eq, genPal_iff_noMirror mirror]
  ext A
  simp only [frameZero, NoMirror.frameZero, Set.mem_ofPred_eq, hreps]

end Mirror

/-- **The tied binary frame of Section 27.** For a signature set `atoms` closed under conjugate
mirror images whose component `𝒴` of the closure of the binary gadget values through the
all-ones matrix is the tied Ising family of `grp`, the exact closure of the binary gadget
values with the mirrors of the atoms carries a tied binary frame over `grp`. -/
theorem exists_frame_of_tiedIsingFamily {d : ℕ} (F : ExactFieldPresentation) (cube : Fin d ≃ Cube e)
    (atoms : List (SymPlGH.Statement.Signature F.K d)) (mirror : MirrorClosed F cube atoms)
    (grp : Fin e → Fin m)
    (hY : matrixAllOnesComponent (gadgetClosure F (atomTensors F cube atoms)) gadgetClosure_ones =
      tiedIsingFamily grp) :
    ∃ frame : TiedBinaryFrame grp F.K, frame.matrices = frameZero F (atomTensors F cube atoms) := by
  rw [frameZero_eq_noMirror F mirror]
  exact exists_frame_noMirror F _ (fun hf => atomTensors_val F cube atoms hf) grp hY

end SymPlGH.Paper.Section27TiedFamily
