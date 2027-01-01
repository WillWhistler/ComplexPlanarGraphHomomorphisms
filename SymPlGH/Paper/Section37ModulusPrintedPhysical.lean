module

public import SymPlGH.Paper.Section37ModulusPrinted
public import SymPlGH.Hardness.Ordinary.ClassLevelAccessQ
public import SymPlGH.Hardness.Ordinary.DrawnFrameAccess
public import SymPlGH.Problem.WeightedCornerPath

/-!
# Physical labels for networks on indices (Section 37.2)

A network on indices (Section 34.1) has unmarked vertices that are even or carry a moment. It is
evaluated here on the physical colours, where the twins of an index are distinct colours with their
phases. The labels are the pullbacks of insertable named matrices, the forward edge
`P₊(x, y) = β(x) β(y) H(π x, π y)` and the backward edge `P₋(x, y) = β(x)⁻¹ β(y)⁻¹ H̄(π x, π y)`, where
`π` is the map to indices and `β` the phase. Each of them is also given *loaded* at its ends, multiplied
by `β(x)^{2i} β(y)^{2j}`: the edge with `i` loops `P₊` at its first end and `j` at its second, the
diagonal of `H` being `1`. A loaded end moves the moment read at a vertex by an even degree, without
a loop at that vertex.

* `physMatrix`: the physical matrices of the named matrices, `P₊` and `P₋`.
* `PhysicalLabels`: physical labels over a field closed under conjugation, with access to the host for
  all plane graphs over them, and the loaded labels.
* `exists_physicalLabels`: every finite family of insertable class matrices has physical labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary PlanarCounting.Statement SymPlGH.GHStatement PlanarHom
open scoped ComplexConjugate

/-! ### The loaded edge -/

section LoadedEdge

/-- The ends of the loops of a loaded edge: `i` loops at the first terminal, `j` at the second. -/
def loadedRoot (i j : ℕ) : Fin i ⊕ Fin j → Bool ⊕ Fin 0 :=
  Sum.elim (fun _ => .inl false) (fun _ => .inl true)

/-- The edge between the two terminals with `i` loops at the first and `j` at the second. -/
def loadedEdgeRaw (i j : ℕ) : TwoTerminal (Fin 0) (Fin 1 ⊕ (Fin i ⊕ Fin j)) :=
  FixedGadgetNetwork.singleFinEdge.addIndexedLoops (loadedRoot i j)

/-- The edge numbering of a loaded edge. -/
def loadedEdgeEquiv (i j : ℕ) : Fin 1 ⊕ (Fin i ⊕ Fin j) ≃ Fin (1 + (i + j)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- **The loaded edge**, with its edges numbered. -/
def loadedEdge (i j : ℕ) : TwoTerminal (Fin 0) (Fin (1 + (i + j))) :=
  (loadedEdgeRaw i j).reindexInternal (Equiv.refl _) (loadedEdgeEquiv i j)

theorem loadedEdgeRaw_planar (i j : ℕ) : TwoTerminal.PlanarEdgeGadget (loadedEdgeRaw i j) := by
  obtain ⟨_, face⟩ := FixedGadgetNetwork.singleFinEdge_planar
  have plane : (FixedGadgetNetwork.singleFinEdge.withEdge (.inl false) (.inl true)).Planar :=
    face.withEdge_planar (by simp)
  let e : (Fin 1 ⊕ Unit) ⊕ (Fin i ⊕ Fin j) ≃ (Fin 1 ⊕ (Fin i ⊕ Fin j)) ⊕ Unit :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  let inc : MultiGraph.IncidenceEquiv
      ((FixedGadgetNetwork.singleFinEdge.withEdge (.inl false) (.inl true)).addIndexedLoops
        (loadedRoot i j))
      ((loadedEdgeRaw i j).withEdge (.inl false) (.inl true)) := {
    vertex := Equiv.refl _
    edge := e
    src_eq := by rintro ((a | ⟨⟩) | (k | k)) <;> rfl
    dst_eq := by rintro ((a | ⟨⟩) | (k | k)) <;> rfl }
  exact SymPlGH.planarEdgeGadget_of_withEdge_planar _ (inc.planar_iff.mp (plane.addIndexedLoops _))

theorem loadedEdge_planar (i j : ℕ) : TwoTerminal.PlanarEdgeGadget (loadedEdge i j) :=
  TwoTerminal.reindexInternal_planar _ _ _ (loadedEdgeRaw_planar i j)

theorem loadedEdgeRaw_signature {C K : Type} [Fintype C] [Field K] (i j : ℕ) (A B : Matrix C C K)
    (x y : C) :
    TwoTerminal.coloredSignature (loadedEdgeRaw i j) (Sum.elim (fun _ => A) (fun _ => B)) (fun _ => 1) x y =
      A x y * B x x ^ i * B y y ^ j := by
  simp only [TwoTerminal.coloredSignature, Finset.univ_unique, Finset.prod_const_one, one_mul,
    Fintype.prod_sum_type, Finset.sum_singleton, loadedEdgeRaw, MultiGraph.addIndexedLoops,
    loadedRoot, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [FixedGadgetNetwork.singleFinEdge, TwoTerminal.extend, mul_assoc]

theorem loadedEdgeRaw_signature' {C K : Type} [Fintype C] [Field K] {b : ℕ} (i j : ℕ)
    (M : Fin b → Matrix C C K) (k h : Fin b) (x y : C) :
    TwoTerminal.coloredSignature (loadedEdgeRaw i j)
        (fun e => M (Sum.elim (fun _ => k) (fun _ => h) e)) (fun _ => 1) x y =
      M k x y * M h x x ^ i * M h y y ^ j := by
  have e : (fun e => M (Sum.elim (fun _ => k) (fun _ => h) e)) =
      Sum.elim (fun _ : Fin 1 => M k) (fun _ : Fin i ⊕ Fin j => M h) := by
    funext e; rcases e with e | e <;> rfl
  rw [e, loadedEdgeRaw_signature]

/-- The labels of a loaded edge: `k` on the edge and `h` on every loop. -/
def loadedLabel {b : ℕ} (i j : ℕ) (k h : Fin b) : Fin (1 + (i + j)) → Fin b :=
  fun f => Sum.elim (fun _ => k) (fun _ => h) ((loadedEdgeEquiv i j).symm f)

theorem loadedEdge_signature {C K : Type} [Fintype C] [Field K] {b : ℕ} (i j : ℕ)
    (M : Fin b → Matrix C C K) (k h : Fin b) (x y : C) :
    TwoTerminal.coloredSignature (loadedEdge i j) (fun f => M (loadedLabel i j k h f)) (fun _ => 1) x y =
      M k x y * M h x x ^ i * M h y y ^ j := by
  have := TwoTerminal.coloredSignature_reindexInternal (loadedEdgeRaw i j) (Equiv.refl _)
    (loadedEdgeEquiv i j) (fun e => M (Sum.elim (fun _ => k) (fun _ => h) e)) (fun _ => 1)
  rw [← loadedEdgeRaw_signature' i j M k h x y, ← this]
  rfl

end LoadedEdge

/-! ### The physical matrices and their access -/

section Physical

variable {q : ℕ} {P : Presentation q}

/-- The physical matrices of a network: the pullbacks of the named matrices `R j`, the forward edge
`P₊(x, y) = β(x) β(y) H(π x, π y)` and the backward edge `P₋(x, y) = β(x)⁻¹ β(y)⁻¹ H̄(π x, π y)`. -/
def physMatrix (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) :
    Fin (m + 2) → Matrix (Fin q) (Fin q) ℂ := fun k x y =>
  Fin.addCases (motive := fun _ => ℂ)
    (fun j => SymPlGH.Bridge.qbarComplexEmbedding (R j (L.rowClass x) (L.rowClass y)))
    ![L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y),
      (L.rowPhase x)⁻¹ * (L.rowPhase y)⁻¹ * conj (L.core (L.rowClass x) (L.rowClass y))] k

theorem physMatrix_left (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (j : Fin m) (x y : Fin q) :
    physMatrix L R (Fin.castAdd 2 j) x y =
      SymPlGH.Bridge.qbarComplexEmbedding (R j (L.rowClass x) (L.rowClass y)) := by
  unfold physMatrix; rw [Fin.addCases_left]

theorem physMatrix_hp (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (x y : Fin q) :
    physMatrix L R (Fin.natAdd m 0) x y = L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
  unfold physMatrix; rw [Fin.addCases_right]; rfl

theorem physMatrix_hm (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar)
    (x y : Fin q) :
    physMatrix L R (Fin.natAdd m 1) x y =
      (L.rowPhase x)⁻¹ * (L.rowPhase y)⁻¹ * conj (L.core (L.rowClass x) (L.rowClass y)) := by
  unfold physMatrix; rw [Fin.addCases_right]; rfl

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
  SymPlGH.Hardness.Ordinary.ProductPullback in
/-- **Physical access of the named matrices, `P₊` and `P₋`**: all plane graphs over them, with no
promise on charges, are evaluated with the host. -/
theorem exists_basePhysical (L : OrdLift P) {m : ℕ}
    (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) (hR : ∀ i, ClassAdjoinable L (R i)) :
    ∃ (F₀ : ExactFieldPresentation) (Mb : Fin (m + 2) → Matrix (Fin q) (Fin q) F₀.K),
      BinaryPaletteAccessU P F₀ Mb (fun _ => 0) ∧
      ∀ k x y, F₀.complexEmbedding (Mb k x y) = physMatrix L R k x y := by
  classical
  obtain ⟨Pal₁, ext₁, h₁⟩ := ClassPalette.exists_carries_family (fun j => classPullback L (R j))
    (fun j Pal hedge => ClassAdjoinable.exists_palette L (hR j) Pal hedge)
    (initialPalette P) (initialPalette_carries_edge P)
  have edge₁ : Pal₁.Carries (edgeQbar P) := ext₁ _ (initialPalette_carries_edge P)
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

end Physical

/-! ### Physical labels with loaded ends -/

section Labels

variable {q : ℕ} {P : Presentation q}

/-- **Physical labels** for the named matrices `R`: matrices on the physical colours over a field
closed under conjugation, with access to the host for all plane graphs over them, among which, for
each physical matrix `k` of `physMatrix L R` and `i, j` below the period, the matrix `k` loaded at
its ends, `β(x)^{2i} β(y)^{2j} k(x, y)`. -/
structure PhysicalLabels (L : OrdLift P) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) where
  F : ExactFieldPresentation
  nb : ℕ
  M : Fin nb → Matrix (Fin q) (Fin q) F.K
  access : BinaryPaletteAccessU P F M (fun _ => 0)
  conjClosed : ∀ z ∈ Hardness.Sorted.Cycles.coeffField F, conj z ∈ Hardness.Sorted.Cycles.coeffField F
  load : Fin (m + 2) → Fin L.period → Fin L.period → Fin nb
  loadRead : ∀ k i j x y, F.complexEmbedding (M (load k i j) x y) =
    L.rowPhase x ^ (2 * i.val) * L.rowPhase y ^ (2 * j.val) * physMatrix L R k x y

open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
  PlanarHom.EdgeSubstitution PlanarHom.FixedGadgetNetwork in
/-- **Every finite family of insertable class matrices has physical labels.** -/
theorem exists_physicalLabels (L : OrdLift P) (hdiag : ∀ a, L.core a a = 1) {m : ℕ}
    (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) (hR : ∀ i, ClassAdjoinable L (R i)) :
    Nonempty (PhysicalLabels L R) := by
  obtain ⟨F₀, Mb, access, read⟩ := exists_basePhysical L R hR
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

end Labels

end SymPlGH.Paper.ModulusPrinted
