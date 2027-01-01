module

public import SymPlGH.Paper.InsertableTogether
public import SymPlGH.Paper.PrintedFirstE3

/-!
# The modulus does not depend on the bits, in full (Lemma 37.3)

Lemma 37.3 with "insertable" as printed (Section 31) for the named matrices of the network that
realises a function of two cables (Section 37.2): their readings are an insertable list on indices
(`PrintedNetworkFull`). The proof is that of `modulus_const_printed`; the named matrices of the
network and the stock labels are insertable together with the palette of the list
(`ClassTogether`), which gives their physical labels (`exists_physicalLabels_together`).

* `PrintedNetworkFull`: a network realising a function of two cables, with insertable named matrices.
* `modulus_const_full`: **Lemma 37.3(a)**.
* `PrintedFirstE.lemma_37_3_printed_full`: **Lemma 37.3**, both clauses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments PlanarCounting.Statement
open SymPlGH.GHStatement SymPlGH.Drawn SymPlGH.HolantNetwork SymPlGH.Cable SymPlGH.Paper.PhysicalCable
open SymPlGH.Paper.IndexInsertable PlanarHom
open scoped ComplexConjugate

section PhysicalTogether

variable {q : ℕ} {P : Presentation q}

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
  SymPlGH.Hardness.Ordinary.ProductPullback in
/-- **Physical access of the named matrices, `P₊` and `P₋`**, for named matrices insertable together
with a palette carrying the edge: all plane graphs over them, with no promise on charges, are
evaluated with the host. -/
theorem exists_basePhysical_together (L : OrdLift P) (Pal₀ : ClassPalette P)
    (hedge : Pal₀.Carries (edgeQbar P)) {m : ℕ}
    (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hR : ∀ i, SymPlGH.Paper.Together.ClassTogether L Pal₀ (R i)) :
    ∃ (F₀ : ExactFieldPresentation) (Mb : Fin (m + 2) → Matrix (Fin q) (Fin q) F₀.K),
      BinaryPaletteAccessU P F₀ Mb (fun _ => 0) ∧
      ∀ k x y, F₀.complexEmbedding (Mb k x y) = physMatrix L R k x y := by
  classical
  obtain ⟨Pal₁, ext₁, h₁⟩ :=
    SymPlGH.Paper.Together.ClassTogether.exists_family hR Pal₀ (ClassPalette.Extends.refl Pal₀)
  have edge₁ : Pal₁.Carries (edgeQbar P) := ext₁ _ hedge
  have hpos : 0 < L.period := L.toPeriodicLift.period_pos
  have h2 : 2 ≤ L.period := L.toPeriodicLift.two_le_period
  obtain ⟨Pal₂, ext₂, bundle₂⟩ := Pal₁.exists_carries_edgePower edge₁ (L.period - 2)
  obtain ⟨γc, hγc⟩ := exists_qbar_reading (isAlgebraic_scale L)
  obtain ⟨Pal₃, ext₃, hp₃⟩ := Pal₂.exists_smul (ext₂ _ edge₁) γc⁻¹
  obtain ⟨Pal₄, ext₄, hm₄⟩ := Pal₃.exists_smul (ext₃ _ bundle₂) (γc⁻¹ ^ (L.period - 1))
  have cls₄ : ∀ j, Pal₄.Carries (classPullback L (R j)) := fun j =>
    (ext₂.trans (ext₃.trans ext₄)) _ (h₁ j)
  obtain ⟨lp, hlp, readp⟩ := ext₄ _ hp₃
  obtain ⟨lm, hlm, readm⟩ := hm₄
  choose lc hlc readc using fun j => cls₄ j
  let ι := Pal₄.F.complexEmbedding
  have ιq (k : Pal₄.F.K) : ι k = SymPlGH.Bridge.qbarComplexEmbedding (Pal₄.F.intoQbar k) := rfl
  have scale0 : L.scale ≠ 0 := L.scale_ne_zero
  have edge_c (x y : Fin q) : SymPlGH.Bridge.qbarComplexEmbedding (edgeQbar P x y) =
      L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) :=
    edge_entry P L x y
  have ιp (x y : Fin q) : ι (Pal₄.M lp x y) =
      L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
    rw [ιq, readp, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hγc, edge_c]
    field_simp
  have phaseInv (x : Fin q) : L.rowPhase x ^ (L.period - 1) = (L.rowPhase x)⁻¹ := by
    have h1 := phase_pow_period P L x
    rw [← Nat.sub_add_cancel hpos, pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have core_conj (a b : Fin L.order) : L.core a b ^ (L.period - 1) = conj (L.core a b) :=
    (SymPlGH.Assembly.star_eq_pow_pred_of_torsion hpos (L.core_torsion' a b)).symm
  have ιm (x y : Fin q) : ι (Pal₄.M lm x y) =
      (L.rowPhase x)⁻¹ * (L.rowPhase y)⁻¹ * conj (L.core (L.rowClass x) (L.rowClass y)) := by
    rw [ιq, readm]
    show SymPlGH.Bridge.qbarComplexEmbedding (γc⁻¹ ^ (L.period - 1) * edgeQbar P x y ^ (L.period - 2 + 1)) = _
    rw [map_mul, map_pow, map_inv₀, hγc, map_pow, edge_c, show L.period - 2 + 1 = L.period - 1 by omega,
      mul_pow, mul_pow, mul_pow, phaseInv, phaseInv, core_conj]
    have := phase_ne_zero P L x
    have := phase_ne_zero P L y
    have := pow_ne_zero (L.period - 1) scale0
    field_simp
    rw [← mul_pow, one_div_mul_cancel scale0, one_pow, one_mul]
  let labels : Fin (m + 2) → Fin Pal₄.b := fun i => Fin.addCases (motive := fun _ => Fin Pal₄.b) lc ![lp, lm] i
  have placed : ∀ l, Pal₄.B (labels l) Pal₄.tag Pal₄.tag := by
    intro l
    refine Fin.addCases (fun j => ?_) (fun i => ?_) l
    · simpa only [labels, Fin.addCases_left] using hlc j
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [show labels (Fin.natAdd m 0) = lp from by simp only [labels]; rw [Fin.addCases_right]; rfl]; exact hlp
      · rw [show labels (Fin.natAdd m 1) = lm from by simp only [labels]; rw [Fin.addCases_right]; rfl]; exact hlm
  refine ⟨Pal₄.F, fun l => Pal₄.M (labels l), ?_, fun k x y => ?_⟩
  · obtain ⟨access⟩ := Pal₄.access
    have domain := constantDomainStructuredFiniteQuery Pal₄.F.planarHomBasis Pal₄.M Pal₄.U Pal₄.dom
      Pal₄.B Pal₄.T labels Pal₄.tag placed
    have values : (fun l (i j : Pal₄.dom Pal₄.tag) => Pal₄.M (labels l) i.val j.val :
        Fin (m + 2) → Matrix (Pal₄.dom Pal₄.tag) (Pal₄.dom Pal₄.tag) Pal₄.F.K) =
        binaryProductColourPullback (fun x : Pal₄.dom Pal₄.tag => x.val) (fun _ => 1) (fun _ => 0)
          (fun l => Pal₄.M (labels l)) := by
      funext l i j
      simp [binaryProductColourPullback]
    rw [values] at domain
    have fibres : ∀ i : Fin q, Nat.card {x : Pal₄.dom Pal₄.tag // x.val = i} = 1 := by
      intro i
      have hi : i ∈ Pal₄.dom Pal₄.tag := by rw [Pal₄.full]; trivial
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩, ⟨⟨⟨i, hi⟩, rfl⟩⟩⟩
      exact Subtype.ext (Subtype.ext (a.2.trans b.2.symm))
    exact ⟨access.comp (domain.comp
      (uniformProductColourPullbackStructuredFiniteQuery Pal₄.F.planarHomBasis
        (fun x : Pal₄.dom Pal₄.tag => x.val) (fun _ => 1) (fun _ => 0) 1 one_pos fibres
        (fun l => Pal₄.M (labels l)) (UndirectedPlaneValid (fun _ : Fin (m + 2) => (0 : ℤ)))
        (fun g h => ⟨h.1, ProductPullback.incidenceChargeBalanced_of_encoded g h.1.1 _ h.2⟩)))⟩
  · refine Fin.addCases (fun j => ?_) (fun i => ?_) k
    · show Pal₄.F.complexEmbedding (Pal₄.M (labels (Fin.castAdd 2 j)) x y) = _
      rw [show labels (Fin.castAdd 2 j) = lc j from by simp only [labels]; rw [Fin.addCases_left], physMatrix_left]
      exact (ιq _).trans (by rw [readc j]; rfl)
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · show Pal₄.F.complexEmbedding (Pal₄.M (labels (Fin.natAdd m 0)) x y) = _
        rw [show labels (Fin.natAdd m 0) = lp from by simp only [labels]; rw [Fin.addCases_right]; rfl, physMatrix_hp]
        exact ιp x y
      · show Pal₄.F.complexEmbedding (Pal₄.M (labels (Fin.natAdd m 1)) x y) = _
        rw [show labels (Fin.natAdd m 1) = lm from by simp only [labels]; rw [Fin.addCases_right]; rfl, physMatrix_hm]
        exact ιm x y

end PhysicalTogether

section LabelsTogether

variable {q : ℕ} {P : Presentation q}

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
  PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork in
/-- **Every finite family of class matrices insertable together with a palette carrying the edge
has physical labels.** -/
theorem exists_physicalLabels_together (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1)
    (Pal₀ : ClassPalette P) (hedge : Pal₀.Carries (edgeQbar P)) {m : ℕ}
    (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (hR : ∀ i, SymPlGH.Paper.Together.ClassTogether L Pal₀ (R i)) :
    Nonempty (PhysicalLabels L R) := by
  obtain ⟨F₀, Mb, access, read⟩ := exists_basePhysical_together L Pal₀ hedge R hR
  let Ix := Fin (m + 2) × Fin L.period × Fin L.period
  let eqv : Fin (Fintype.card Ix) ≃ Ix := (Fintype.equivFin Ix).symm
  let hp : Fin (m + 2) := Fin.natAdd m 0
  let new : Fin (Fintype.card Ix) → Template := fun t =>
    ofColoredTwoTerminal (loadedEdge (eqv t).2.1.val (eqv t).2.2.val)
      (loadedLabel (eqv t).2.1.val (eqv t).2.2.val (eqv t).1 hp)
  obtain ⟨pay⟩ := exists_promisePaidNeutralTemplateFamily undirectedPromise F₀.planarHomBasis Mb
    (fun _ => 0) new (fun t => ofColoredTwoTerminal_valid _ _) (fun t => rfl) (fun _ => 1)
    (fun t => ofColoredTwoTerminal_planar _ _ (loadedEdge_planar _ _))
    (fun t => carriesU_neutral _ _ (fun _ => (0 : ℤ)) (fun _ => rfl))
  obtain ⟨query⟩ := access
  let Mfull := appendFamily Mb (fun i => (1 : F₀.K) • templateInteraction (new i) Mb Fin.elim0)
  have charges : appendFamily (fun _ : Fin (m + 2) => (0 : ℤ)) (fun _ : Fin (Fintype.card Ix) => 0) =
      fun _ => 0 := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l <;> simp
  have accessFull : BinaryPaletteAccessU P F₀ Mfull (fun _ => 0) := by
    rw [← charges]
    exact ⟨query.comp pay⟩
  obtain ⟨queryFull⟩ := accessFull
  let φ := F₀.conjugateExtensionMap
  have hφ : ∀ z, F₀.conjugateExtension.complexEmbedding (φ z) = F₀.complexEmbedding z :=
    Hardness.Ordinary.Channel.conjugateExtensionMap_complex F₀
  refine ⟨{
    F := F₀.conjugateExtension
    nb := m + 2 + Fintype.card Ix
    M := fun l x y => φ (Mfull l x y)
    access := ⟨queryFull.comp (promiseFieldMapStructuredFiniteQuery undirectedPromise
      F₀.planarHomBasis F₀.conjugateExtension.planarHomBasis φ Mfull (fun _ => 0))⟩
    conjClosed := Hardness.Ordinary.Channel.conj_mem_coeffField_conjugateExtension F₀
    load := fun k i j => Fin.natAdd (m + 2) (eqv.symm (k, i, j))
    loadRead := fun k i j x y => ?_ }⟩
  rw [hφ]
  simp only [Mfull, appendFamily_new, one_smul, Equiv.apply_symm_apply, new,
    templateInteraction_colored, loadedEdge_signature, map_mul, map_pow, read]
  have hd : ∀ z : Fin q, physMatrix L R hp z z = L.rowPhase z ^ 2 := by
    intro z
    rw [physMatrix_hp, hdiag, mul_one, sq]
  rw [hd, hd, ← pow_mul, ← pow_mul]
  ring

end LabelsTogether

section PrintedFull

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **A network realising a function of two cables** (Section 37.2): a drawn plane graph with the
four marked vertices `a₁, a'₁, a₂, a'₂` on its outer face, in this cyclic order, whose edges carry
`H`, `H̄` or named matrices on indices that are insertable (a list `R` whose readings are an insertable
list on indices, `IndexListInsertable`); every marked vertex is even (the number of ends at
it of edges `H`, `H̄` is even); every other vertex is even or carries the moment of a degree of the
parity of this number; and its value at indices `a_i` of the positions `ρ_i` and `a'_i` of the outer
parts `j_i` is a fixed positive rational number times `F((ρ₁, j₁), (ρ₂, j₂))`. -/
structure PrintedNetworkFull (C : SeparatedChart P L X) (F : CableArg C → CableArg C → ℂ) where
  m : ℕ
  R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar
  insertable : SymPlGH.Paper.IndexInsertable.IndexListInsertable L
    (fun j a b => SymPlGH.Bridge.qbarComplexEmbedding (R j a b))
  net : Gadget (m + 2) 4
  moment : net.V → Option ℕ
  marked_even : ∀ p, Even (hEnds net (.inl p))
  inner_parity : ∀ v, hEnds net (.inr v) % 2 = (moment v).elim 0 id % 2
  c : ℚ
  c_pos : 0 < c
  value : ∀ a₁ a₁' a₂ a₂' : Fin L.order, printedValue L R net moment ![a₁, a₁', a₂, a₂'] =
    (c : ℂ) * F (cableAt C a₁ a₁') (cableAt C a₂ a₂')

end PrintedFull

section PairLiftFull

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

variable (C : SeparatedChart P L X) {F : CableArg C → CableArg C → ℂ} (N : PrintedNetworkFull C F)
  {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
  (pi : PhysIndex C R) (b : Cable C) (ι : Fin N.m → Fin m)
  (ℓ : (relabelGadget (liveGadget N.net) (relabelNet ι)).E ⊕
    (relabelGadget (liveGadget N.net) (relabelNet ι)).E → Fin L.period) (iτ : Fin m)

open scoped Classical in
theorem pairTable_full (hι : ∀ j, R (ι j) = N.R j)
    (hport : ∀ p, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inl p) ≡ 0
      [ZMOD L.period])
    (hinner : ∀ v, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inr v) ≡
      ((N.moment v.1).elim 0 id : ℕ) [ZMOD L.period])
    (τ σ : ℂ) (readτ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iτ u v) = if u = v then τ else 0)
    (hσ : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x)
    (hτ : τ * (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card = σ)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin q))) :
    PL.F.complexEmbedding ((pairGadget PL N.net ι ℓ iτ).value PL.M (strandPins (physColour q) false x)) =
      (N.c : ℂ) * F (cableAt C (L.rowClass (physColour q (x 0) 0)) (L.rowClass (physColour q (x 0) 1)))
        (cableAt C (L.rowClass (physColour q (x 1) 0)) (L.rowClass (physColour q (x 1) 1))) := by
  classical
  rw [pairGadget_value PL N.net N.moment ι hι ℓ hport hinner iτ τ σ readτ hσ hτ _, physPins_two,
    ← N.value]
  congr 1
  funext t
  fin_cases t <;> rfl

open scoped Classical in
/-- **The lifted atom on the physical colours of a function of two cables realised by a network on
indices**, equal on the cables over the triple `b` to `u(s) u(s')`: the binary `v(s) v(s')` with
`v = w √c u`, `w` the multiplicity of the physical cable. -/
def pairLift_full (hF : SupportedOnTriples C F) (hι : ∀ j, R (ι j) = N.R j)
    (hport : ∀ p, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inl p) ≡ 0
      [ZMOD L.period])
    (hinner : ∀ v, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inr v) ≡
      ((N.moment v.1).elim 0 id : ℕ) [ZMOD L.period])
    (τ σ : ℂ) (readτ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iτ u v) = if u = v then τ else 0)
    (hσ : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x)
    (hτ : τ * (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card = σ)
    (u : Cube C.e → ℝ)
    (hu : ∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') :
    PhysLiftedAtom (physSetting C PL pi b) 2 (pairTensor C N.c u) where
  table x := (pairGadget PL N.net ι ℓ iτ).value PL.M (strandPins (physColour q) false x)
  draw := (pairGadget PL N.net ι ℓ iτ).toCable false _ rfl fun _ => rfl
  conn := toCable_conn _ _ _ rfl _ (pairUp_conn _ _ _ _ (liveGadget_portConnected N.net))
  bal := toCable_balanced _ _ _ rfl _ _ _ (tallied_zero _)
  inv x x' h := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable_full C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x,
      pairTable_full C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x']
    simp only [show ∀ p s, L.rowClass (physColour q (x p) s) = L.rowClass (physColour q (x' p) s) from h]
  local₀ x hx := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable_full C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x, map_zero]
    exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_base h))
  local₁ x hx := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable_full C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x, map_zero]
    exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_tag h))
  restrict y := by
    rw [pairTable_full C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ _]
    rw [cableAt_phys C b _ ((physSetting C PL pi b).emb (y 0)).2,
      cableAt_phys C b _ ((physSetting C PL pi b).emb (y 1)).2, hu]
    have hk : ∀ j, toZ ((physSetting C PL pi b).κ (y j)) =
        (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y j)).val 0))).2.2.1 := by
      intro j
      simp only [physSetting, physBits, toZ_ofZ]
      rfl
    simp only [pairTensor, pairWeight, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
      List.getD_cons_succ, hk]
    rw [show ((physSetting C PL pi b).w : ℂ) = ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℂ) from rfl]
    have hw : ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos; have h3 := L.rowSize_pos
      exact_mod_cast (show fibreSize C * L.rowSize ^ 2 ≠ 0 by unfold fibreSize; positivity)
    have hsq : (Real.sqrt N.c : ℂ) * Real.sqrt N.c = (N.c : ℂ) := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ N.c by exact_mod_cast N.c_pos.le)
      exact_mod_cast this
    have hf : (fibreSize C : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos
      exact_mod_cast (show fibreSize C ≠ 0 by unfold fibreSize; positivity)
    have ht : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    push_cast
    field_simp
    linear_combination (-(u (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y 0)).val 0))).2.2.1 *
      u (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y 1)).val 0))).2.2.1) : ℂ) * hsq

end PairLiftFull

section MainFull

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Paper.ComponentTestSeveral

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

open scoped Classical in
/-- **Lemma 37.3(a)** (the modulus does not depend on the bits), for a network whose named matrices
are insertable as printed. Suppose that the problem is not
`#P`-hard, and let `N` be an extremal pump, with the coordinates `C` of Theorem 35.1. Let a function
`F` of two cables be supported on triples and realised by a network, and suppose that on the cables
over a triple `(g, p, j)` it is the function `(s, s') ↦ u(s) u(s')`, for a vector `u` on `F₂^e` with
nonnegative real entries. Then `u` is constant. -/
theorem modulus_const_full (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {F : CableArg C → CableArg C → ℂ} (hF : SupportedOnTriples C F) (N : PrintedNetworkFull C F)
    (b : Cable C) (u : Cube C.e → ℝ) (nonneg : ∀ s, 0 ≤ u s)
    (hu : ∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') :
    ∀ s s', u s = u s' := by
  by_cases zero : ∀ s, u s = 0
  · intro s s'; rw [zero s, zero s']
  push Not at zero
  obtain ⟨s₀, hs₀⟩ := zero
  have hA := hX.1
  -- the value of the closed components
  obtain ⟨σ, hσ⟩ := weightedValue_live N.net.graph (fun e => netMatrix L N.R (N.net.kind e))
    (fun v => momentWeight L (N.moment v))
  have hσ' : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x := fun x => hσ x
  let a₀ := colour C b.1 b.2.1 s₀ b.1
  let a₀' := colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2
  have hcab : cableAt C a₀ a₀' = ((b.1, b.2.1, s₀), b.2.2) := by
    simp [a₀, a₀', cableAt, label_colour]
  have hc0 : (N.c : ℂ) ≠ 0 := by exact_mod_cast N.c_pos.ne'
  have hv0 : printedValue L N.R N.net N.moment ![a₀, a₀', a₀, a₀'] ≠ 0 := by
    rw [N.value, hcab, hu]
    exact mul_ne_zero hc0 (by exact_mod_cast mul_ne_zero hs₀ hs₀)
  have hl0 : printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) ![a₀, a₀', a₀, a₀'] ≠ 0 :=
    fun h => hv0 (by rw [hσ', h, mul_zero])
  have algPV : ∀ {n : ℕ} (g : Gadget (N.m + 2) n) (mo : g.V → Option ℕ) (x : Fin n → Fin L.order),
      IsAlgebraic ℚ (printedValue L N.R g mo x) := fun g mo x =>
    weightedValue_isAlgebraic _ _ _ (fun e => netMatrix_isAlgebraic N.R _) (fun v => momentWeight_isAlgebraic L _) x
  have hσalg : IsAlgebraic ℚ σ := by
    have e : σ = printedValue L N.R N.net N.moment ![a₀, a₀', a₀, a₀'] /
        printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) ![a₀, a₀', a₀, a₀'] := by
      rw [hσ', mul_div_cancel_right₀ _ hl0]
    rw [e, div_eq_mul_inv]
    exact (algPV _ _ _).mul (algPV _ _ _).inv
  let k := (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card
  have ht0 : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  let τ : ℂ := σ * ((L.rowSize : ℂ) ^ k)⁻¹
  have hτ : τ * (L.rowSize : ℂ) ^ k = σ := by
    simp only [τ]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0), mul_one]
  -- the stock labels of the cable setting on indices
  obtain ⟨RE, hRE, rE⟩ := exact_code (sameE_exactAdjoinable C hA)
  obtain ⟨RF, hRF, rF⟩ := exact_code (sameF_exactAdjoinable C hA)
  obtain ⟨RO, hRO, rO⟩ := exact_code (sameO_exactAdjoinable C hA)
  have aw : IsAlgebraic ℚ (fibreSize C : ℂ) := isAlgebraic_nat' _
  have ah : IsAlgebraic ℚ (C.h : ℂ) := isAlgebraic_nat' _
  have aS : IsAlgebraic ℚ (outerSize C : ℂ) := isAlgebraic_nat' _
  have aN := crossConst_isAlgebraic C
  obtain ⟨REs, hREs, rEs⟩ := scaled_code (sameE_exactAdjoinable C hA) ((aN.mul ah).inv)
  obtain ⟨RZ, hRZ, rZ⟩ := scaled_code (sameE_exactAdjoinable C hA) (isAlgebraic_zero (R := ℚ) (A := ℂ))
  obtain ⟨RE3, hRE3, rE3⟩ := scaled_code (sameE_exactAdjoinable C hA) (((aw.pow 3).mul (ah.mul aS)).inv)
  obtain ⟨RT, hRT, rT⟩ := pumpLabel_exists C hA (((aw.pow 2).mul (aN.mul ah)).inv)
  let Rs : Fin 7 → Matrix (Fin L.order) (Fin L.order) Qbar := ![RE, RF, RO, REs, RZ, RT, RE3]
  have hRs : ∀ j, ClassAdjoinable L (Rs j) := by
    intro j; fin_cases j
    exacts [hRE, hRF, hRO, hREs, hRZ, hRT, hRE3]
  obtain ⟨Lb⟩ := exists_chartLabels L Rs hRs
  let ci : CodeIndex C Rs := ⟨1, 2, rF, rO⟩
  let bi : BasicIndex C Rs :=
    { toCodeIndex := ci, iE := 0, iEs := 3, iZero := 4, readE := rE, readEs := rEs,
      readZero := fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding (RZ u v) = 0
        rw [rZ]; split_ifs <;> rfl }
  let ii : IsingIndex C Rs := { toBasicIndex := bi, iT := 5, readT := rT }
  let ei : Eq3Index C Rs := { toBasicIndex := bi, iE3 := 6, readE3 := rE3 }
  -- the scalars carried by loops
  let VI := Fintype.card (isingGadget C Lb ii).V
  let VE := Fintype.card (eq3Gadget C Lb ei).V
  let VZ := Fintype.card (pathGadget (Lb.lab bi.iZero)).V
  let VD := Fintype.card (identityGadget C Lb bi).V
  obtain ⟨γT, rγT⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize 1)
  obtain ⟨γτ, rγτ⟩ := qbar_scalar_read (L := L) (hσalg.mul (isAlgebraic_natPow_inv L.rowSize k))
  obtain ⟨γI, rγI⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VI + 2 * 2))
  obtain ⟨γE, rγE⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VE + 2 * 3))
  obtain ⟨γZ, rγZ⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VZ + 2 * 2))
  obtain ⟨γD, rγD⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize VD)
  let one : Matrix (Fin L.order) (Fin L.order) Qbar := 1
  let extras : Fin 7 → Matrix (Fin L.order) (Fin L.order) Qbar :=
    ![one, γT • one, γτ • one, γI • one, γE • one, γZ • one, γD • one]
  let RP : Fin (7 + 7 + N.m) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.append (Fin.append Rs extras) N.R
  let st : Fin 7 → Fin (7 + 7 + N.m) := fun j => Fin.castAdd N.m (Fin.castAdd 7 j)
  let ex : Fin 7 → Fin (7 + 7 + N.m) := fun j => Fin.castAdd N.m (Fin.natAdd 7 j)
  let ι : Fin N.m → Fin (7 + 7 + N.m) := fun j => Fin.natAdd (7 + 7) j
  have eqS : ∀ j, RP (st j) = Rs j := fun j => by
    simp only [RP, st]; rw [Fin.append_left, Fin.append_left]
  have eqX : ∀ j, RP (ex j) = extras j := fun j => by
    simp only [RP, ex]; rw [Fin.append_left, Fin.append_right]
  have eqN : ∀ j, RP (ι j) = N.R j := fun j => by
    simp only [RP, ι]; rw [Fin.append_right]
  obtain ⟨Pal₀, hedge, carried⟩ := exists_carried_of_indexListInsertable L N.insertable
  have insN : ∀ j, SymPlGH.Paper.Together.ClassTogether L Pal₀ (N.R j) := by
    intro j
    obtain ⟨R', hR', read'⟩ := carried j
    have e : R' = N.R j := by
      funext a b
      exact SymPlGH.Bridge.qbarComplexEmbedding.injective (read' a b)
    exact SymPlGH.Paper.Together.ClassTogether.of_carries (e ▸ hR')
  have hRP : ∀ j, SymPlGH.Paper.Together.ClassTogether L Pal₀ (RP j) := by
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j'
      · rw [show Fin.castAdd N.m (Fin.castAdd 7 i) = st i from rfl, eqS]
        exact SymPlGH.Paper.Together.ClassTogether.of_adjoinable hedge (hRs i)
      · rw [show Fin.castAdd N.m (Fin.natAdd 7 i) = ex i from rfl, eqX]
        refine SymPlGH.Paper.Together.ClassTogether.of_adjoinable hedge ?_
        fin_cases i
        exacts [classIdentity_adjoinable, (classIdentity_adjoinable (L := L)).smul γT,
          (classIdentity_adjoinable (L := L)).smul γτ, (classIdentity_adjoinable (L := L)).smul γI,
          (classIdentity_adjoinable (L := L)).smul γE, (classIdentity_adjoinable (L := L)).smul γZ,
          (classIdentity_adjoinable (L := L)).smul γD]
    · rw [show Fin.natAdd (7 + 7) j' = ι j' from rfl, eqN]; exact insN j'
  obtain ⟨PL⟩ := exists_physicalLabels_together L hdiag Pal₀ hedge RP hRP
  have readX : ∀ (i : Fin 7) (z : ℂ), (∀ u v : Fin L.order, SymPlGH.Bridge.qbarComplexEmbedding
      (extras i u v) = if u = v then z else 0) →
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (RP (ex i) u v) = if u = v then z else 0 :=
    fun i z h u v => by rw [eqX]; exact h u v
  let pi : PhysIndex C RP :=
    { iF := st 1, iO := st 2, iJ := ex 0, iT := ex 1
      readF := fun u v => by rw [eqS]; exact rF u v
      readO := fun u v => by rw [eqS]; exact rO u v
      readJ := readX 0 1 (fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding ((1 : Matrix (Fin L.order) (Fin L.order) Qbar) u v) = _
        by_cases h : u = v <;> simp [h, Matrix.one_apply])
      readT := readX 1 _ (fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding ((γT • one) u v) = _
        rw [rγT]; simp) }
  let S := physSetting C PL pi b
  let pre := preLb Lb st
  have hpreI : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_ising C Lb ii e)
  have hpreE : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_eq3 C Lb ei e)
  have hpreZ : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_path Lb bi.iZero e)
  have hpreD : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_identity C Lb bi e)
  have scal : ∀ (i : Fin 7) (γ : Qbar) (z : ℂ), extras i = γ • one →
      (∀ u v : Fin L.order, SymPlGH.Bridge.qbarComplexEmbedding ((γ • one) u v) = if u = v then z else 0) →
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (RP (ex i) u v) = if u = v then z else 0 :=
    fun i γ z hi h => readX i z (by rw [hi]; exact h)
  -- the lifted atoms of the cable setting, on the physical colours
  let AI := physLift C Lb ci PL pi b (n := 2) (isingGadget C Lb ii) (liftedIsing C Lb ii b) (fun _ => rfl)
    (drawingConn_of_linked _ (crossGadget_linked Lb _)) pre hpreI
    (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge])) (ex 3) (by norm_num)
    (scal 3 γI _ rfl rγI)
  let AE := physLift C Lb ci PL pi b (n := 3) (eq3Gadget C Lb ei) (liftedEq3 C Lb ei b) (fun _ => rfl)
    (drawingConn_of_linked _ (eq3Gadget_linked C Lb ei)) pre hpreE (eq3Gadget_tallied C Lb ei) (ex 4)
    (by norm_num) (scal 4 γE _ rfl rγE)
  let AZ := physLift C Lb ci PL pi b (n := 2) (pathGadget (Lb.lab bi.iZero)) (liftedZero C Lb bi b)
    (fun _ => rfl) (drawingConn_of_linked _ (pathGadget_linked _)) pre hpreZ
    (pathGadget_tallied _ _ (Lb.labCharge _)) (ex 5) (by norm_num) (scal 5 γZ _ rfl rγZ)
  let AD := physIdentity C Lb ci PL pi b (identityGadget C Lb bi) (liftedIdentity C Lb bi b) (fun _ => rfl)
    (drawingConn_of_linked _ (rot_linked _ (crossGadget_linked Lb _))) pre hpreD
    (rot_tallied_zero _ _ (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge])))
    (ex 6) (scal 6 γD _ rfl rγD)
  -- the loads of the network
  let G1 := relabelGadget (liveGadget N.net) (relabelNet ι)
  have hpar : ∀ w : Fin 4 ⊕ G1.V,
      ((Sum.elim (fun _ => 0) (fun v => (N.moment v.1).elim 0 id) w : ℕ) : ℤ) ≡ (hEnds G1 w : ℤ) [ZMOD 2] := by
    intro w
    rw [show hEnds G1 w = hEnds N.net (Sum.map id Subtype.val w) from
      (hEnds_relabelNet ι (liveGadget N.net) w).trans (hEnds_live N.net w)]
    rcases w with p | v
    · obtain ⟨r, hr⟩ := N.marked_even p
      simp only [Sum.elim_inl, Sum.map_inl, id]
      rw [hr]
      unfold Int.ModEq
      push_cast
      omega
    · have hp := N.inner_parity v.1
      simp only [Sum.elim_inr, Sum.map_inr]
      unfold Int.ModEq
      omega
  have hend : ∀ v : G1.V, (N.moment v.1).isSome → ∃ x, endPoint G1.graph x = .inr v := by
    intro v _
    obtain ⟨i, hi⟩ := SymPlGH.FiniteType.live_rooted N.net.graph (.inr v)
    exact exists_end_of_conn _ i v hi
  obtain ⟨ℓ, hport, hinner⟩ := exists_loads L G1 (fun v => N.moment v.1) hpar hend
  let AP := pairLift_full C N PL pi b ι ℓ (ex 2) hF eqN hport hinner τ σ (scal 2 γτ _ rfl rγτ) hσ' hτ u hu
  -- the palette of the binary and the active block
  let f := pairTensor C N.c u
  let pal : ℕ → Set (Cycles.Tensor C.e) := fun k => {z | k = 2 ∧ (z = f ∨ z = isingTensor C b.1)}
  have mirror_f : ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = 2 →
      f l = (fun l => conj (f l.reverse)) l := by
    intro l hl
    match l, hl with
    | [x, y], _ =>
      simp only [f, pairTensor, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal, mul_comm]
  have atoms : ∀ {k : ℕ} {z : Cycles.Tensor C.e}, AtomTensor pal k z → Nonempty (PhysLiftedAtom S k z) := by
    intro k z hz
    rcases hz with ⟨rfl, rfl | rfl⟩ | ⟨z₀, ⟨rfl, rfl | rfl⟩, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨AP⟩
    · exact ⟨AI⟩
    · exact ⟨physLiftedAtom_congr AP mirror_f⟩
    · exact ⟨physLiftedAtom_congr AI fun l hl => (mirror_ising C b.1 l hl).symm⟩
    · exact ⟨AE⟩
    · exact ⟨AZ⟩
  have access := atomAccess_of_physLifted SymPlGH.MixedRootedPair.pair_cable_cofacial
    SymPlGH.MixedRootedPair.pair_glue_cofacial S pal (fun hf => Classical.choice (atoms hf)) AD
    (Fintype.equivFin (PlanarHom.Boolean.Cube C.e)).symm
  have hpal : ∀ {k : ℕ} {z : Cycles.Tensor C.e}, z ∈ pal k → ∀ l : List (PlanarHom.Boolean.Cube C.e),
      l.length = k → z l ∈ coeffField PL.F := by
    intro k z hz l hl
    obtain ⟨A⟩ := atoms (Or.inl hz)
    exact physLiftedAtom_mem_coeffField A l hl
  have hT : isingTensor C b.1 ∈ pal 2 := ⟨rfl, Or.inr rfl⟩
  choose T hTv using fun x y => physLiftedAtom_mem_coeffField AI [x, y] rfl
  have hTmem : (Matrix.of fun x y => T x y) ∈ frameZero PL.F pal :=
    mem_frameZero_of_genPal (GenPal.atom hT) fun x y => (hTv x y).symm
  have hconst := const_of_atomAccess nh PL.conjClosed pal access hpal (Matrix.of fun x y => T x y) hTmem
    (C.ρ b.1) (fun c => ⟨C.ρ_pos _ c, C.ρ_lt_one _ c⟩)
    (fun x y => by
      simp only [Matrix.of_apply]
      rw [hTv x y]
      simp [isingTensor, ising_toZ])
    (pairWeight C N.c u) (fun x => by
      have := nonneg (toZ x)
      unfold pairWeight
      positivity) ⟨rfl, Or.inl rfl⟩
  intro s s'
  have e := hconst (ofZ s) (ofZ s')
  simp only [pairWeight, toZ_ofZ] at e
  have hpos : (0 : ℝ) < ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℝ) * Real.sqrt N.c := by
    refine mul_pos ?_ (Real.sqrt_pos.mpr (by exact_mod_cast N.c_pos))
    have h1 := C.two_le_h; have h2 := C.s_pos; have h3 := L.rowSize_pos
    exact_mod_cast (show 0 < fibreSize C * L.rowSize ^ 2 by unfold fibreSize; positivity)
  exact mul_left_cancel₀ hpos.ne' e

end MainFull

end SymPlGH.Paper.ModulusPrinted

namespace SymPlGH.Paper.PrintedFirstE

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

open Classical in
/-- **Lemma 37.3 (the modulus does not depend on the bits)**: if the problem is not #P-hard and `X`
is an extremal pump, (a) a function of two cables supported on triples and realised by a network
whose named matrices are insertable, that is `(s, s') ↦ u(s) u(s')` on the cables over a triple, for
`u` with nonnegative real entries, has `u` constant; (b) for every `d` and every cable `(g, p, j)`
the function `s ↦ |δ_d(g, p, j, s)|²` is constant. -/
theorem lemma_37_3_printed_full (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X) :
    (∀ {F : SymPlGH.Paper.ModulusPrinted.CableArg C →
        SymPlGH.Paper.ModulusPrinted.CableArg C → ℂ},
      SymPlGH.Paper.ModulusPrinted.SupportedOnTriples C F →
      SymPlGH.Paper.ModulusPrinted.PrintedNetworkFull C F →
      ∀ (b : Moments.Cable C) (u : Cube C.e → ℝ), (∀ s, 0 ≤ u s) →
        (∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') →
        ∀ s s', u s = u s') ∧
    (∀ (d : ℕ) (b : Moments.Cable C) (s s' : Cube C.e),
      Complex.normSq (Moments.cab C d b s) = Complex.normSq (Moments.cab C d b s')) :=
  ⟨fun hF N b u nonneg hu =>
      SymPlGH.Paper.ModulusPrinted.modulus_const_full hdiag nh hX C hF N b u nonneg hu,
    (lemma_37_3_printed_core hdiag nh hX C).2⟩

/-- **Lemma 37.3 (the modulus does not depend on the bits).** The printed statement: `lemma_37_3_printed_full`. -/
alias lemma_37_3_printed := lemma_37_3_printed_full

end SymPlGH.Paper.PrintedFirstE
