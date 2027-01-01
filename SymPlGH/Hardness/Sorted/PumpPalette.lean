module

public import SymPlGH.Hardness.Sorted.PumpAccess

/-!
# (Section 28): the compressed palette on the cube colours

See Section 28. On the colours of the block `l₀` the right physical
signature is the identity binary of the cube colours pulled back along the
cube colour map `κ` (`physRight_restrict`), so the restricted physical
presentation is the fine presentation of the palette whose left signatures
are the compressions of the restricted physical left signatures
(`restrict_eq_finePresentation`). Access passes to that compressed palette
(`compressedPalette_access`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Compress
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- The cube colour of a numbered colour of the block. -/
def PumpAtomData.kappa (i : Fin (Fintype.card P.BlockColour)) : Fin P.d :=
  P.cube.symm (P.lab (P.D.quotientClass (P.blockEquiv i).1)).1.2

/-- The identity binary on the cube colours. -/
def idBinary (K : Type) [Field K] (d : ℕ) : SymPlGH.Statement.Signature K d where
  arity := 2
  table x := if x 0 = x 1 then 1 else 0

/-- The value of the right physical signature. -/
theorem physRight_table (z : Fin 2 → Fin (P.l + P.r)) :
    (physRight P).table z = P.M P.blockTieLabel (z 0) (z 1) * P.M P.labelTieLabel (z 0) (z 1) := by
  have hw : (fun ε => P.M (Sum.elim (fun _ : Unit => P.labelTieLabel) (fun _ => P.blockTieLabel) ε)) =
      Sum.elim (fun _ : Unit => P.M P.labelTieLabel) (fun _ : Fin (2 - 1) => P.M P.blockTieLabel) := by
    funext y
    rcases y <;> rfl
  change boundaryGraphValue (rimGraph boundaryEdgeGraph) _ (fun _ => 1) z = _
  rw [hw, boundaryGraphValue_rim]
  congr 1
  · simp [PlanarHom.Fisher.pathSource, PlanarHom.Fisher.pathTarget]
  · simp [boundaryGraphValue, boundaryEdgeGraph]

/-- On two colours of the base block, the product of the block and label ties is the indicator of
    equal cube labels. -/
theorem physRight_block_value (u v : Fin (P.l + P.r)) (h0 : P.blockOf u = .inl P.l₀)
    (h1 : P.blockOf v = .inl P.l₀) :
    P.M P.blockTieLabel u v * P.M P.labelTieLabel u v =
      if P.cube.symm (P.lab (P.D.quotientClass u)).1.2 =
        P.cube.symm (P.lab (P.D.quotientClass v)).1.2 then 1 else 0 := by
  have hb0 := P.tag_of_blockOf h0
  have hb1 := P.tag_of_blockOf h1
  have hbt : P.M P.blockTieLabel u v = 1 := by
    rw [P.blockTie u v, h0, h1]
    simp
  rw [hbt, one_mul, P.labelTie u v hb0 hb1]
  have hl0 : (P.lab (P.D.quotientClass u)).1.1 = P.l₀ := by
    rw [P.blockOf_eq] at h0
    simp only [hb0, ↓reduceIte, Sum.inl.injEq] at h0
    exact h0
  have hl1 : (P.lab (P.D.quotientClass v)).1.1 = P.l₀ := by
    rw [P.blockOf_eq] at h1
    simp only [hb1, ↓reduceIte, Sum.inl.injEq] at h1
    exact h1
  by_cases hc : (P.lab (P.D.quotientClass v)).1.2 = (P.lab (P.D.quotientClass u)).1.2
  · have : (P.lab (P.D.quotientClass u)).1 = (P.lab (P.D.quotientClass v)).1 :=
      Prod.ext (hl0.trans hl1.symm) hc.symm
    simp [this, hc]
  · have : (P.lab (P.D.quotientClass u)).1 ≠ (P.lab (P.D.quotientClass v)).1 :=
      fun h => hc (congrArg Prod.snd h).symm
    have hc' : P.cube.symm (P.lab (P.D.quotientClass u)).1.2 ≠
        P.cube.symm (P.lab (P.D.quotientClass v)).1.2 :=
      fun h => hc (P.cube.symm.injective h).symm
    simp [this, hc']

/-- **On the block the right physical signature is the pulled-back identity
binary.** -/
theorem physRight_restrict :
    restrictDomainSignature (fun y => (P.blockEquiv y).val) (physRight P) =
      pullSignature P.kappa (idBinary F.K P.d) := by
  change (⟨2, _⟩ : SymPlGH.Statement.Signature F.K _) = ⟨2, _⟩
  congr 1
  funext y
  refine (physRight_table P _).trans ?_
  change P.M P.blockTieLabel (P.blockEquiv (y (0 : Fin 2))).val (P.blockEquiv (y (1 : Fin 2))).val *
      P.M P.labelTieLabel (P.blockEquiv (y (0 : Fin 2))).val (P.blockEquiv (y (1 : Fin 2))).val =
    if P.kappa (y (0 : Fin 2)) = P.kappa (y (1 : Fin 2)) then 1 else 0
  generalize y (0 : Fin 2) = a
  generalize y (1 : Fin 2) = b
  exact physRight_block_value P _ _ (P.blockEquiv a).2 (P.blockEquiv b).2

/-- The physical left signatures restricted to the colours of the block. -/
abbrev restrictedLeft {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    List (SymPlGH.Statement.Signature F.K (Fintype.card P.BlockColour)) :=
  (physPalette P entries rc).left.map (restrictDomainSignature fun y => (P.blockEquiv y).val)

/-- **The compressed palette** on the cube colours: the compressions of the
restricted physical left signatures and `rc` identity binaries. -/
def compressedPalette {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    SymPlGH.Statement.Palette F.K P.d :=
  coarsePalette P.kappa (restrictedLeft P entries rc) (List.replicate rc (idBinary F.K P.d))

/-- **The restricted physical presentation is the fine presentation of the
compressed palette.** -/
theorem restrict_eq_finePresentation {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    restrictPresentation (physPresentation P entries rc) P.blockOf (Equiv.refl (Fin (P.l + P.r)))
        (.inl P.l₀) P.blockEquiv =
      finePresentation (Cycles.exactPresentation F (compressedPalette P entries rc)) P.kappa
        (restrictedLeft P entries rc) (List.replicate rc (idBinary F.K P.d)) := by
  have hright : (List.replicate rc (physRight P)).map
      (restrictDomainSignature fun y => (P.blockEquiv y).val) =
      (List.replicate rc (idBinary F.K P.d)).map (pullSignature P.kappa) := by
    rw [List.map_replicate, List.map_replicate, physRight_restrict]
  simp only [restrictPresentation, finePresentation, physPresentation, Cycles.exactPresentation,
    restrictDomainPalette, finePalette, physPalette, compressedPalette]
  rw [hright]
  rfl

/-- **Access for the compressed palette** from access for the physical labels. -/
theorem compressedPalette_access
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F P.M)
    (c₀ : Fin (P.l + P.r)) (hc₀ : P.blockOf c₀ = .inl P.l₀) {m : ℕ} (entries : Fin m → P.PhysEntry) (rc : ℕ) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (Cycles.exactPresentation F (compressedPalette P entries rc)) := by
  have hacc := physPalette_restrictAccess P access c₀ hc₀ entries rc
  rw [restrict_eq_finePresentation] at hacc
  exact atomPaletteAccess_of_compress host (Cycles.exactPresentation F (compressedPalette P entries rc))
    P.kappa (restrictedLeft P entries rc) rfl hacc

/-- **The compressed atom** reads, times the widths of the private vertices,
as the drawn signature at the block `l₀` times the read constants and the
width of the ports' shore to the power of the arity. -/
theorem compressed_atom_table {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f)
    (y : Fin A.sig.arity → Fin P.d) :
    (∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) *
        F.complexEmbedding ((compressSignature P.kappa
          (restrictDomainSignature (fun y => (P.blockEquiv y).val) (physSignature P A))).table y) =
      F.complexEmbedding (∏ ε, P.readScale (A.drawing.kind ε)) *
        ((P.w P.tag₀ : ℂ) ^ A.sig.arity * A.sig.table y P.l₀) := by
  rw [← physSignature_compress P A y]
  change (∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) * F.complexEmbedding
      (∑ x : Fin A.sig.arity → Fin (Fintype.card P.BlockColour),
        (physSignature P A).table (fun p => (P.blockEquiv (x p)).val) *
          ∏ p, compressKernel P.kappa (x p) (y p)) = _
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) P.blockEquiv) _ _ fun x => ?_
  have hprod : (∏ p, F.complexEmbedding (compressKernel P.kappa (x p) (y p))) =
      if ∀ p, P.kappa (x p) = y p then 1 else 0 := by
    by_cases hall : ∀ p, P.kappa (x p) = y p
    · rw [Finset.prod_eq_one (fun p _ => by simp [compressKernel, hall p])]
      simp only [hall, implies_true, ↓reduceIte]
    · have hne := hall
      push Not at hall
      obtain ⟨p, hp⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [compressKernel, hp])]
      simp only [hne, ↓reduceIte]
  rw [map_mul, map_prod, hprod]
  split_ifs with h1 h2 h2
  · change _ = 1 * ((∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) *
      F.complexEmbedding ((physSignature P A).table fun p => (P.blockEquiv (x p)).val))
    ring
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

end SymPlGH.Hardness.Sorted.Pump
