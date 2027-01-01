module

public import SymPlGH.Even.Direct.FuseScale
public import SymPlGH.Even.Direct.White.WhiteBigonMove

/-!
# The scale of the move of tag 3 as a ledger

Theorem 14.10 and Lemmas 14.23 and 14.37 (the count; the group `S_D`). The scale of the move of tag
3 is the scale of the gather of the interior of its chord: the scale of
the fusion of its one disk, or the product of the scales of the fusions of its two disks (`chordGatherScale`,
`tag3Scale`). When the scale factors of the extraction are finitely many values of a ledger, they are values of ledgers
with bounded exponents (`factorsRep_of_finite`), so the scale is the value of a ledger whose exponents are at most a
fixed multiple of the square of the interior (`FactorsRep.chordGatherScale_rep`). A faithful ledger multiplied by the
scale and by the inverse of `q` then grows by at most the bits of the torsion tags and a multiple of these exponents
(`ledger_size_step`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.UnitEquation

section Ledger

open scoped Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

/-- **A faithful ledger multiplied by the scale of a move and the inverse of `q`** grows by at most the bits of the
torsion tags and `2k` times the bounds on the exponents of the ledgers of the scale and of `q`, and three. -/
theorem ledger_size_step {K : Type} [Field K] {val : ScalarLedger G k →* K} (inj : Function.Injective val)
    {a u : ScalarLedger G k} {sc q : K} {n m : ℕ} (hsc : LedgerRep val n sc) (hq : LedgerRep val m q)
    (hu : val u = val a * sc * q⁻¹) :
    (scalarLedgerBits G k).size u ≤ (scalarLedgerBits G k).size a +
      2 * (∑ t : CommGroup.torsion G, (finiteTypeBitEncoding (CommGroup.torsion G)).size t) +
        2 * (k * (n + m + 3)) := by
  obtain ⟨f, hf, hmag⟩ := hsc.mul hq.inv
  have e : u = a * f := inj (by rw [map_mul, hf, hu, mul_assoc])
  subst e
  have g := scalarLedgerBits_size_mul_le a f
  have hs : Nat.size (ledgerMagnitude f) ≤ n + m := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hmag
  have : k * (Nat.size (ledgerMagnitude f) + 3) ≤ k * (n + m + 3) := Nat.mul_le_mul_left _ (by omega)
  omega

end Ledger

namespace ReplayTable.FoldedExtraction

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K} (X : T.FoldedExtraction)
  {G : Type} [CommGroup G] {k : ℕ} {val : ScalarLedger G k →* K}

/-- **Finitely many scale factors, each the value of a ledger**, are values of ledgers with a common bound on their
exponents. -/
theorem factorsRep_of_finite (hΦ : X.scaleFactors.Finite)
    (hval : ∀ φ ∈ X.scaleFactors, ∃ g : ScalarLedger G k, val g = φ) : ∃ C, FactorsRep X val C := by
  refine ⟨hΦ.toFinset.attach.sup fun φ => ledgerMagnitude (Classical.choose (hval φ.1 (hΦ.mem_toFinset.mp φ.2))),
    fun φ hφ => ⟨Classical.choose (hval φ hφ), Classical.choose_spec (hval φ hφ), ?_⟩⟩
  exact Finset.le_sup
    (f := fun φ : hΦ.toFinset => ledgerMagnitude (Classical.choose (hval φ.1 (hΦ.mem_toFinset.mp φ.2))))
    (Finset.mem_attach _ ⟨φ, hΦ.mem_toFinset.mpr hφ⟩)

variable {X} {C : ℕ}

/-- **The scale of the gather of the interior of a chord is the value of a ledger** whose exponents are at most `C`
times forty times the square of the ports, the nodes and the internal ribbons of the interior. -/
theorem FactorsRep.chordGatherScale_rep (h : FactorsRep X val C) (M : LiveMap) (D : ClearData) (d b u w : ℕ)
    (O rest : List MacroVertex) (IO : List ℕ) :
    LedgerRep val (2 * (C * (20 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 2)))
      (X.chordGatherScale M D d b u w O rest IO) := by
  have part : ∀ {O' : List MacroVertex} {IO' : List ℕ}, O'.Sublist O → IO'.Sublist IO →
      C * (20 * (nodeSum (fun v => v.2.length) O' + O'.length + IO'.length + 1) ^ 2) ≤
        C * (20 * (nodeSum (fun v => v.2.length) O + O.length + IO.length + 1) ^ 2) := by
    intro O' IO' sO sIO
    have e₁ := nodeSum_sublist_le (fun v => v.2.length) sO
    have e₂ := sO.length_le
    have e₃ := sIO.length_le
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  unfold chordGatherScale
  split_ifs
  · exact (h.fusedNode_rep D.m O IO _).mono (by omega)
  · have m₁ := h.fusedNode_rep D.m (unlinkedPart O u) (unlinkedNames IO O u) [(w, true)]
    have m₂ := h.fusedNode_rep (X.ownerGatherD M D d b 8 (unlinkedPart O u) (linkedPart O u ++ rest)
      (unlinkedNames IO O u) [(w, true)]).1.m (linkedPart O u) (linkedNames IO O u) [(u, false)]
    have b₁ := part (O' := unlinkedPart O u) (IO' := unlinkedNames IO O u) List.filter_sublist List.filter_sublist
    have b₂ := part (O' := linkedPart O u) (IO' := linkedNames IO O u) List.filter_sublist List.filter_sublist
    exact (m₁.mul m₂).mono (by omega)

end ReplayTable.FoldedExtraction

end SymPlGH.Record.Direct
