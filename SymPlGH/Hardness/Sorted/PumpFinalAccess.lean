module

public import SymPlGH.Hardness.Sorted.PumpPalette

/-!
# (Section 28): access for palettes of drawn atoms on the bit labels

Theorem 28.6: the palette `{D, T, T⁺}` on the bit labels has
nonhard plane CSP. Let `palT` be a palette on the cube colours whose left
signatures are drawn atoms of a `PumpAtomData` (read through the complex
embedding at the block `l₀`) and whose right signatures are identity
binaries. The compressed palette of the same atoms is `palT` with every left
signature multiplied by a nonzero constant (the read constants, the widths
and the scale of the drawing), so access for the physical labels gives access
for `palT` (`atomPaletteAccess_pumpPalette`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace SymPlGH.Hardness.Sorted.Pump

open PlanarHom SymPlGH SymPlGH.TwoSorted SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarCounting.Statement Channel SymPlGH.HolantNetwork
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Sorted.Compress SymPlGH.Bridge
open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

/-- Two signatures with equal arities and equal tables are equal. -/
theorem signature_ext' {K : Type} {d : ℕ} {σ τ : SymPlGH.Statement.Signature K d}
    (h : σ.arity = τ.arity) (ht : ∀ x : Fin σ.arity → Fin d, σ.table x = τ.table (x ∘ Fin.cast h.symm)) :
    σ = τ := by
  cases σ with
  | mk a t =>
    cases τ with
    | mk a' t' =>
      simp only at h
      subst h
      simp only [SymPlGH.Statement.Signature.mk.injEq, heq_eq_eq, true_and]
      funext x
      exact ht x

variable {h : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation} {e : ℕ}
  {pal : ℕ → Set (Cycles.Tensor e)} (P : PumpAtomData host F pal)

/-- The scalar relating a compressed atom to its reading on the cube colours. -/
def atomScalar {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f) : F.K :=
  (∏ ε, P.readScale (A.drawing.kind ε)) * ((P.w P.tag₀ : F.K) ^ A.sig.arity) *
    A.scale_mem.choose * ((∏ v, (P.w (1 - A.drawing.side (.inr v)) : F.K)))⁻¹

/-- The scalar of every atom of the palette is nonzero. -/
theorem atomScalar_ne {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f) : atomScalar P A ≠ 0 := by
  have : CharZero F.K := F.charZero
  have hw : ∀ s, (P.w s : F.K) ≠ 0 := fun s => Nat.cast_ne_zero.mpr (P.w_ne s)
  have hsc : A.scale_mem.choose ≠ 0 := by
    intro h0
    have := A.scale_mem.choose_spec
    rw [h0, map_zero] at this
    exact A.scale_ne this.symm
  unfold atomScalar
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ (hw _))) hsc)
    (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => hw _))
  exact Finset.prod_ne_zero_iff.mpr fun ε _ => P.readScale_ne _

/-- **The compressed atom is the reading times its scalar.** -/
theorem compressed_atom_eq {n : ℕ} {f : Cycles.Tensor e} (A : P.Atom n f)
    (σ : SymPlGH.Statement.Signature F.K P.d) (harity : A.sig.arity = σ.arity)
    (hread : ∀ y : Fin A.sig.arity → Fin P.d,
      F.complexEmbedding (σ.table (y ∘ Fin.cast harity.symm)) = f (List.ofFn fun p => P.cube (y p)))
    (y : Fin A.sig.arity → Fin P.d) :
    (compressSignature P.kappa
      (restrictDomainSignature (fun y => (P.blockEquiv y).val) (physSignature P A))).table y =
      atomScalar P A * σ.table (y ∘ Fin.cast harity.symm) := by
  apply F.complexEmbedding.injective
  have hw : (∏ v, (P.w (1 - A.drawing.side (.inr v)) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => by exact_mod_cast P.w_ne _
  have key := compressed_atom_table P A y
  rw [A.table y, ← hread y] at key
  have hsc := A.scale_mem.choose_spec
  rw [mul_comm] at key
  rw [← mul_left_inj' hw]
  rw [key]
  simp only [atomScalar, map_mul, map_prod, map_pow, map_natCast, map_inv₀, hsc]
  field_simp

/-- The identity binary read through any arity equality. -/
theorem idBinary_eq_of {K : Type} [Field K] {d : ℕ} (σ : SymPlGH.Statement.Signature K d)
    (h : σ.arity = 2) (ht : ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    scaledSignature 1 σ = idBinary K d := by
  refine signature_ext' h fun x => ?_
  change 1 * σ.table x = if (x ∘ Fin.cast h.symm) 0 = (x ∘ Fin.cast h.symm) 1 then 1 else 0
  exact (one_mul _).trans (ht x)

/-- **Access for a palette of physical left signatures on the bit labels**
Theorem 28.6: access for the physical labels gives access for every palette on
the cube colours whose left signatures are, up to nonzero constants, the
compressions of the restricted physical left signatures and whose right
signatures are identity binaries. -/
theorem atomPaletteAccess_entryPalette
    (access : BinaryPaletteAccessOn (UndirectedTallyPlaneValid (fun _ : Fin P.b => (0 : ℤ))) host F P.M)
    (c₀ : Fin (P.l + P.r)) (hc₀ : P.blockOf c₀ = .inl P.l₀)
    (palT : SymPlGH.Statement.Palette F.K P.d) (entries : Fin palT.left.length → P.PhysEntry)
    (scal : Fin palT.left.length → F.K) (hscal : ∀ i, scal i ≠ 0)
    (harity : ∀ i, (entries i).sig.arity = (palT.left.get i).arity)
    (heq : ∀ i (y : Fin (entries i).sig.arity → Fin P.d),
      (compressSignature P.kappa
        (restrictDomainSignature (fun y => (P.blockEquiv y).val) (entries i).sig)).table y =
        scal i * (palT.left.get i).table (y ∘ Fin.cast (harity i).symm))
    (hright : ∀ σ ∈ palT.right, ∃ h : σ.arity = 2,
      ∀ x, σ.table x = if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 1 else 0) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host (Cycles.exactPresentation F palT) := by
  let c : (s : Bool) → Fin (paletteSide palT s).length → F.K := fun s =>
    match s with
    | false => fun i => scal i
    | true => fun _ => 1
  have hc : ∀ s i, c s i ≠ 0 := by
    intro s i
    cases s
    · exact hscal i
    · exact one_ne_zero
  refine atomPaletteAccess_of_scaled host (Cycles.exactPresentation F palT) c hc ?_
  have hpal : scaledPalette palT c = compressedPalette P entries palT.right.length := by
    change (⟨_, _⟩ : SymPlGH.Statement.Palette F.K P.d) = ⟨_, _⟩
    congr 1
    · change List.ofFn (fun i => scaledSignature (scal i) (palT.left.get i)) =
        ((List.ofFn fun i => (entries i).sig).map
          (restrictDomainSignature fun y => (P.blockEquiv y).val)).map (compressSignature P.kappa)
      rw [List.map_ofFn, List.map_ofFn]
      congr 1
      funext i
      refine signature_ext' (harity i).symm fun x => ?_
      change scal i * (palT.left.get i).table x =
        (compressSignature P.kappa (restrictDomainSignature (fun y => (P.blockEquiv y).val)
          (entries i).sig)).table (x ∘ Fin.cast (harity i))
      exact (heq i (x ∘ Fin.cast (harity i))).symm
    · change List.ofFn (fun i => scaledSignature 1 (palT.right.get i)) =
        List.replicate palT.right.length (idBinary F.K P.d)
      refine List.ext_get (by simp) fun k hk₁ hk₂ => ?_
      rw [List.get_ofFn]
      simp only [List.get_eq_getElem, List.getElem_replicate]
      obtain ⟨h2, ht⟩ := hright _ (List.get_mem _ _)
      exact idBinary_eq_of _ h2 ht
  have heq' : (Cycles.exactPresentation F palT).withPalette
      (scaledPalette (Cycles.exactPresentation F palT).palette c) =
      Cycles.exactPresentation F (compressedPalette P entries palT.right.length) := by
    rw [← hpal]
    rfl
  rw [heq']
  exact compressedPalette_access P access c₀ hc₀ entries palT.right.length

end SymPlGH.Hardness.Sorted.Pump
