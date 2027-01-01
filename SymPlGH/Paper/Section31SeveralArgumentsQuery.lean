module

public import SymPlGH.Paper.Section31SeveralArgumentsAtoms

/-!
# The query to the host (Section 31.6)

The plane Holant problem of a palette of atoms, mirrors, the ternary equality
and the zero binary, rescaled by the inverse multiples of the gadgets, is
evaluated by one query: the drawn graph of the input on the part, whose value
is `t` to the number of the variables times the value (`holant_drawM`). The
number `K` of the variables and the number `Z` of the rows of the zero binary
are the numbers of classes of identity edges of the two counting graphs
(`countA_eq`, `countB_eq`), computed in polynomial time; the recovery
multiplies the answer by `t⁻ᴷ 0ᶻ` (`scaled_eq_recover`).

* `atomAccess_of_part`: the atom access of a signature set closed under
  conjugate mirror images all of whose members are read on the part by gadgets.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.SeveralArguments

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Reduction.Exact SymPlGH.Bridge SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.HolantNetwork SymPlGH.Hardness.Sorted.ShoreRewrite SymPlGH.Hardness.Ordinary
open SymPlGH.MixedRootedClass
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Hardness.Ordinary.Moments
open scoped Classical BigOperators Matrix ComplexConjugate

local notation "Cube" => PlanarHom.Boolean.Cube

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

local instance (F : ExactFieldPresentation) : CharZero F.K := F.charZero

theorem SameShape.symm {K K' : Type} {d d' : ℕ} {A : Palette K d} {B : Palette K' d'}
    (h : SameShape A B) : SameShape B A :=
  ⟨⟨h.1.1.symm, fun i h1 h2 => (h.1.2 i h2 h1).symm⟩, ⟨h.2.1.symm, fun i h1 h2 => (h.2.2 i h2 h1).symm⟩⟩

/-- At least two colours lie in the part. -/
theorem PartSetting.two_le_card (S : PartSetting host F e) (he : 0 < e) : 2 ≤ Fintype.card S.Col := by
  let z0 : Cube e := fun _ => false
  let z1 : Cube e := fun _ => true
  have hz : z0 ≠ z1 := fun h => by
    have := congrFun h ⟨0, he⟩
    simp [z0, z1] at this
  have ne (z : Cube e) : Nonempty {x : S.Col // S.κ x = z} :=
    (Nat.card_pos_iff.mp (by rw [S.fibre_κ z]; exact S.t_pos)).1
  obtain ⟨x0, hx0⟩ := (ne z0).some
  obtain ⟨x1, hx1⟩ := (ne z1).some
  have hne : x0 ≠ x1 := fun h => hz (hx0 ▸ hx1 ▸ congrArg S.κ h)
  exact Fintype.one_lt_card_iff.mpr ⟨x0, x1, hne⟩

section Query

variable (S : PartSetting host F e) {d : ℕ} (cube : Fin d ≃ Cube e) (pal' : Palette F.K d)
variable (f : Fin pal'.left.length → Cycles.Tensor e)
variable (G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity)
variable (lam : Fin pal'.left.length → F.K)
variable (hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2)

/-- The drawn graph of a code on the part. -/
abbrev graphM (code : RawCode) : MixedCode :=
  drawnGraph pal' (colourOf S) S.L (drawM S pal' f G) (drawR S pal' hr) code

/-- The first counting graph of a code. -/
abbrev graphA (code : RawCode) : MixedCode :=
  drawnGraph pal' (colourOf S) (countLabels S.Col F.K S.b) (drawA S pal' f) (drawR S pal' hr) code

/-- The second counting graph of a code. -/
abbrev graphB (code : RawCode) : MixedCode :=
  drawnGraph pal' (colourOf S) (countLabels S.Col F.K S.b) (drawB S pal' f) (drawR S pal' hr) code

/-- The number of classes of identity edges of the first counting graph. -/
abbrev countA (code : RawCode) : ℕ := (contract S.b (graphA S pal' f hr code)).vertices

/-- The number of classes of identity edges of the second counting graph. -/
abbrev countB (code : RawCode) : ℕ := (contract S.b (graphB S pal' f hr code)).vertices

theorem pow_inj (he : 0 < e) {m n : ℕ} (hmn : (Fintype.card S.Col : F.K) ^ m = (Fintype.card S.Col : F.K) ^ n) :
    m = n := by
  have h2 := S.two_le_card he
  apply Nat.pow_right_injective h2
  exact_mod_cast hmn

/-- **The first count is the number of the variables.** -/
theorem countA_eq (he : 0 < e) (code : RawCode) (wf : code.WellFormed pal') (plane : code.IsPlane) :
    countA S pal' f hr code = varCount pal' f code := by
  have wfA := wellFormed_of_sameShape (sameShape_drawn pal' (colourOf S) (countLabels S.Col F.K S.b)
    (drawA S pal' f) (drawR S pal' hr)) wf
  have valid := (drawnGraph_planarValid pal' (colourOf S) (countLabels S.Col F.K S.b)
    (drawA S pal' f) (drawR S pal' hr) code wfA plane).1
  have h1 := allOnes_value (Col := S.Col) (K := F.K) (graphA S pal' f hr code) valid
  rw [compiled_value pal' (colourOf S) _ _ _ countLabels_diag countLabels_off code wfA,
    holant_drawA S pal' f hr code wf] at h1
  exact (pow_inj S he h1).symm

/-- **The second count adds the number of the rows of the zero binary.** -/
theorem countB_eq (he : 0 < e) (code : RawCode) (wf : code.WellFormed pal') (plane : code.IsPlane) :
    countB S pal' f hr code = varCount pal' f code + zeroCount pal' f code := by
  have wfB := wellFormed_of_sameShape (sameShape_drawn pal' (colourOf S) (countLabels S.Col F.K S.b)
    (drawB S pal' f) (drawR S pal' hr)) wf
  have valid := (drawnGraph_planarValid pal' (colourOf S) (countLabels S.Col F.K S.b)
    (drawB S pal' f) (drawR S pal' hr) code wfB plane).1
  have h1 := allOnes_value (Col := S.Col) (K := F.K) (graphB S pal' f hr code) valid
  rw [compiled_value pal' (colourOf S) _ _ _ countLabels_diag countLabels_off code wfB,
    holant_drawB S pal' f hr code wf, ← pow_add] at h1
  exact (pow_inj S he h1).symm

variable (hfv : ∀ i (l : List (Cube e)), l.length = (pal'.left.get i).arity →
  f i l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l)
variable (hR : ∀ σ ∈ pal'.right, IsEqSig σ)
variable (spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
  ∀ x : Fin (pal'.left.get i).arity → S.Col,
    f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x))

include hfv hR spec in
/-- **The recovery equation.** -/
theorem scaled_eq_recover (he : 0 < e) (code : RawCode) (wf : code.WellFormed pal') (plane : code.IsPlane) :
    holant (scaledPalette pal' (scales pal' f lam)) code =
      totalEvaluation S.L (fun l : Fin 0 => l.elim0) (fun _ => 1) (graphM S pal' f G hr code) *
        ((S.t : F.K)⁻¹) ^ countA S pal' f hr code *
          (0 : F.K) ^ (countB S pal' f hr code - countA S pal' f hr code) := by
  have wfM := wellFormed_of_sameShape (sameShape_drawn pal' (colourOf S) S.L
    (drawM S pal' f G) (drawR S pal' hr)) wf
  rw [compiled_value pal' (colourOf S) _ _ _ S.L_diag S.L_off code wfM,
    holant_drawM S cube pal' f G lam hr hfv hR spec code wf, countA_eq S pal' f hr he code wf plane,
    countB_eq S pal' f hr he code wf plane, Nat.add_sub_cancel_left,
    holant_scaled cube pal' f lam hfv code wf]
  have ht : (S.t : F.K) ≠ 0 := Nat.cast_ne_zero.mpr S.t_pos.ne'
  rw [inv_pow]
  field_simp

end Query

/-! ### The query -/

section Program

variable (S : PartSetting host F e) {d : ℕ} (cube : Fin d ≃ Cube e) (pal' : Palette F.K d)
variable (f : Fin pal'.left.length → Cycles.Tensor e)
variable (G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity)
variable (lam : Fin pal'.left.length → F.K)
variable (hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2)

/-- The rescaled presentation. -/
abbrev scaledPres : SymPlGH.Statement.Presentation d :=
  (exactPresentation F pal').withPalette (scaledPalette pal' (scales pal' f lam))

theorem shape_scaledPres : SameShape (scaledPres pal' f lam).palette pal' :=
  (sameShape_scaled pal' f lam).symm

/-- The query program: the drawn graph of the input on the part. -/
def queryProgram :
    Program (PlaneInput (scaledPres pal' f lam)) {g // AllPlane (S.b + 1) g}
      (planeInputBitEncoding (scaledPres pal' f lam))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (AllPlane (S.b + 1))) :=
  ((fp_drawnGraph pal' (colourOf S) S.L (drawM S pal' f G) (drawR S pal' hr) (scaledPres pal' f lam)
      (shape_scaledPres pal' f lam)).transportOutput
      (ec := PlanarHom.Complexity.BitEncoding.ofLocal
        (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (AllPlane (S.b + 1))))
      (g := fun input => ⟨graphM S pal' f G hr input.val,
        drawnGraph_planarValid pal' (colourOf S) S.L (drawM S pal' f G) (drawR S pal' hr) input.val
          (wellFormed_of_sameShape ((shape_scaledPres pal' f lam).trans (sameShape_drawn _ _ _ _ _))
            input.property.1) input.property.2⟩)
      (fun _ => rfl)).toLocalProgram _ (fun _ => rfl)

theorem queryProgram_run (input : PlaneInput (scaledPres pal' f lam)) :
    ((queryProgram S pal' f G lam hr).run input).val = graphM S pal' f G hr input.val :=
  congrArg Subtype.val (PlanarHom.Complexity.FP.toLocalProgram_run _ _ _ input)

/-- The recovery: multiply the answer by `t⁻ᴷ 0ᶻ`. -/
def recoverFn (p : PlaneInput (scaledPres pal' f lam) × F.K) : F.K :=
  p.2 * ((S.t : F.K)⁻¹) ^ countA S pal' f hr p.1.val *
    (0 : F.K) ^ (countB S pal' f hr p.1.val - countA S pal' f hr p.1.val)

theorem fp_recoverFn :
    FP (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding
        (planeInputBitEncoding (scaledPres pal' f lam))
        (numberFieldEncoding F.planarHomBasis).toFinEncoding))
      (numberFieldEncoding F.planarHomBasis) (recoverFn S pal' f lam hr) := by
  let Fe := numberFieldEncoding F.planarHomBasis
  let I := planeInputBitEncoding (scaledPres pal' f lam)
  have hfst : FP (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding I Fe.toFinEncoding))
      (PlanarHom.Complexity.BitEncoding.ofLocal I) (Prod.fst : PlaneInput (scaledPres pal' f lam) × F.K → _) :=
    FP.ofLocalProgram (projectFirst I Fe.toFinEncoding)
  have hsnd : FP (PlanarHom.Complexity.BitEncoding.ofLocal (SymPlGH.prodBitEncoding I Fe.toFinEncoding)) Fe
      (Prod.snd : PlaneInput (scaledPres pal' f lam) × F.K → F.K) :=
    (FP.ofLocalProgram (projectSecond I Fe.toFinEncoding)).transportOutput (fun _ => rfl)
  have hA : FP (PlanarHom.Complexity.BitEncoding.ofLocal I) PlanarHom.Complexity.BitEncoding.unaryNat
      (fun input : PlaneInput (scaledPres pal' f lam) => countA S pal' f hr input.val) :=
    (fp_drawnGraph pal' (colourOf S) (countLabels S.Col F.K S.b) (drawA S pal' f) (drawR S pal' hr)
      (scaledPres pal' f lam) (shape_scaledPres pal' f lam)).comp
      ((fp_contract (a := S.b)).comp PlanarHom.Complexity.MixedCode.fp_vertices)
  have hB : FP (PlanarHom.Complexity.BitEncoding.ofLocal I) PlanarHom.Complexity.BitEncoding.unaryNat
      (fun input : PlaneInput (scaledPres pal' f lam) => countB S pal' f hr input.val) :=
    (fp_drawnGraph pal' (colourOf S) (countLabels S.Col F.K S.b) (drawB S pal' f) (drawR S pal' hr)
      (scaledPres pal' f lam) (shape_scaledPres pal' f lam)).comp
      ((fp_contract (a := S.b)).comp PlanarHom.Complexity.MixedCode.fp_vertices)
  have hpowA := (hfst.comp hA).comp (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis ((S.t : F.K)⁻¹))
  have hsub := PlanarHom.BooleanFieldCollisionMachines.fp_unary_sub _ _ _ (hfst.comp hB) (hfst.comp hA)
  have hpow0 := hsub.comp (PlanarHom.FixedPowerMachines.fp_power F.planarHomBasis (0 : F.K))
  exact (((hsnd.pair hpowA).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis)).pair
    hpow0).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication F.planarHomBasis)

/-- The value recoding of the rescaled presentation (its field is `F.K`). -/
def recodeProgram :
    Program F.K (scaledPres pal' f lam).K (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding (scaledPres pal' f lam)) :=
  (Program.ofPolytime (scaledPres pal' f lam).bitEncoding (valueBitEncoding (scaledPres pal' f lam)) id
      (coordinates_to_bitized_value_polytime (scaledPres pal' f lam))).comp
    (Program.ofPolytime (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (scaledPres pal' f lam).bitEncoding (LinearMap.id : F.K →ₗ[ℚ] F.K)
      (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis
        (scaledPres pal' f lam) (LinearMap.id : F.K →ₗ[ℚ] F.K)))

/-- The recovery program. -/
def recoverProgram :
    Program (PlaneInput (scaledPres pal' f lam) × F.K) (scaledPres pal' f lam).K
      (SymPlGH.prodBitEncoding (planeInputBitEncoding (scaledPres pal' f lam))
        (numberFieldEncoding F.planarHomBasis).toFinEncoding)
      (valueBitEncoding (scaledPres pal' f lam)) :=
  (recodeProgram pal' f lam).comp
    (Program.ofPolytime _ (numberFieldEncoding F.planarHomBasis).toFinEncoding (recoverFn S pal' f lam hr)
      (fp_recoverFn S pal' f lam hr))

theorem recoverProgram_run (p : PlaneInput (scaledPres pal' f lam) × F.K) :
    (recoverProgram S pal' f lam hr).run p = recoverFn S pal' f lam hr p := by
  simp only [recoverProgram, recodeProgram, Program.comp_run, Program.ofPolytime_run]
  rfl

variable (hfv : ∀ i (l : List (Cube e)), l.length = (pal'.left.get i).arity →
  f i l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l)
variable (hR : ∀ σ ∈ pal'.right, IsEqSig σ)
variable (spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
  ∀ x : Fin (pal'.left.get i).arity → S.Col,
    f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x))

include hfv hR spec in
/-- **The query to the graphs over the list on the part.** -/
def partQuery (he : 0 < e) :
    StructuredFiniteQuery (planeInputBitEncoding (scaledPres pal' f lam))
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (AllPlane (S.b + 1)))
      (valueBitEncoding (scaledPres pal' f lam)) (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (planarHolantTarget (scaledPres pal' f lam))
      (fun g : {g // AllPlane (S.b + 1) g} =>
        totalEvaluation S.L (fun l : Fin 0 => l.elim0) (fun _ => 1) g.val) :=
  (show ProgramRecovery _ _ _ _ _ _ from
    { transformProgram := queryProgram S pal' f G lam hr
      recoverProgram := recoverProgram S pal' f lam hr
      correct := fun input => by
        rw [recoverProgram_run, queryProgram_run]
        have wf : input.val.WellFormed pal' :=
          wellFormed_of_sameShape (shape_scaledPres pal' f lam) input.property.1
        exact (scaled_eq_recover S cube pal' f G lam hr hfv hR spec he input.val wf
          input.property.2).symm }).toStructuredFiniteQuery 0

end Program

/-! ### Atom access -/

/-- **Atom access from gadgets on a part.** Let `S` be a part of an insertable
list with a bijection of its indices with the cube `𝔽₂ᵉ`, `e ≥ 1`, and let
`pal` be a set of functions of several bit vectors, closed under conjugate
mirror images, each member of which is read on the part by a plane gadget over
the list. Then the plane Holant problems of the atoms of `pal`, their mirrors,
the ternary equality and the zero binary, with the identity on the right,
reduce to the host. -/
theorem atomAccess_of_part (S : PartSetting host F e) (he : 0 < e) (pal : ℕ → Set (Cycles.Tensor e))
    (mirror : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → mirrorT f ∈ pal n)
    (reads : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∃ G : RawDrawing S.b n, S.Reads f G)
    {d : ℕ} (cube : Fin d ≃ Cube e) : AtomAccess host F pal cube := by
  intro pal' hleft hright
  choose f hf hfv using fun i : Fin pal'.left.length => hleft _ (List.get_mem _ i)
  have hr : ∀ j : Fin pal'.right.length, (pal'.right.get j).arity = 2 :=
    fun j => (hright _ (List.get_mem _ j)).1
  have hR : ∀ σ ∈ pal'.right, IsEqSig σ := fun σ hσ =>
    isEqSig_binary σ (hright σ hσ).1 (hright σ hσ).2
  have member : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → f i ∈ pal (pal'.left.get i).arity := by
    intro i hE hZ
    rcases hf i with h | ⟨f₀, hf₀, hfe⟩ | h | h
    · exact h
    · rw [hfe]; exact mirror hf₀
    · exact absurd h hE
    · exact absurd ⟨hE, h⟩ hZ
  let G : ∀ i : Fin pal'.left.length, RawDrawing S.b (pal'.left.get i).arity := fun i =>
    if hm : f i ∈ pal (pal'.left.get i).arity then (reads hm).choose else RawDrawing.edgeless _ _ 0
  let lam : Fin pal'.left.length → F.K := fun i =>
    if hm : f i ∈ pal (pal'.left.get i).arity then (reads hm).choose_spec.choose else 1
  have spec : ∀ i, ¬ IsEqRow pal' f i → ¬ IsZeroRow pal' f i → lam i ≠ 0 ∧
      ∀ x : Fin (pal'.left.get i).arity → S.Col,
        f i (List.ofFn fun j => S.κ (x j)) = F.complexEmbedding (lam i * (G i).value S.Mp x) := by
    intro i hE hZ
    have hm := member i hE hZ
    simp only [G, lam, dite_pos' hm]
    exact (reads hm).choose_spec.choose_spec
  have hc : ∀ s i, scales pal' f lam s i ≠ 0 := by
    intro s i
    cases s
    · show scaleOf pal' f lam i ≠ 0
      unfold scaleOf
      split_ifs with h
      · exact one_ne_zero
      · push Not at h
        exact inv_ne_zero (spec i h.1 h.2).1
    · exact one_ne_zero
  obtain ⟨A⟩ := S.accessL
  exact atomPaletteAccess_of_scaled host (exactPresentation F pal') (scales pal' f lam) hc
    ⟨A.comp (partQuery S cube pal' f G lam hr (fun i l hl => hfv i l hl) hR spec he)⟩


end SymPlGH.Paper.SeveralArguments
