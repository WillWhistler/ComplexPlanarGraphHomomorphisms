module

public import SymPlGH.Even.Direct.Even.EvenRouteCoactionRoots
public import SymPlGH.Evaluation.Odd.Record.PaletteRanges

/-!
# The coactions of the currents of a bank

Lemma 13.23 (on a saturated current `M = W Q_s` the right action of
`Q_s` is a reader whose carried reader is the left action `X ↦ P_g X`), Lemmas 13.19 and 14.32.

A current of a bank sits on the two sites of the strand of its shore, `End(A_s) = A_s ⊗ A_s`, with the
carried atom chart `K` (column `g` is `W P_g`, normalized). Its reader by its own code is the left action of
the atoms, and the left action of an atom `P_b` on the chart is the diagonal unit at the matched atom
(`bankAtomReader_chart`). The point reader of the passage of the code through the strand at its vacuum
point `r` reads the atoms on the first site. So the coaction of the reader of the current is the coaction of
that point reader on the first site, with the identity on the second, compressed to the chart:
`δ_M = (1 ⊗ K)ᴴ (δ_r ⊗ 1) K` (`coactionPorts_firstSite`). The genuine mate of the current is carried by
the reversed conjugate chart `K'`, column `g` the matrix `P_g Wᴴ` (`reverseDualProbeChart_pins`), on which
the left action of the atoms is again diagonal (`bankDualReader_chart`): the reader of the dual.

* `orderedProductChart_sitePins`: the two sites of a strand are the physical channel pins.
* `bankCurrentPlacement`, `bankCurrentLocalPlacement`: a current of a bank on the two sites, with the
  current `0` and its physical carried atom chart.
* `bankName_coactionMem`: the coactions of the two orientations of a current, moved to the letter
  coordinates and at the genuine mate, are members of the local palette with extended coefficients, when
  the state of the vacuum point of the code is a member.

At the entrance the codes are `Q_R`, `Q_L` at their roots, and the state of the vacuum point is the root state of
`rootPoint_mem`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

section Pins

variable {q : ℕ} {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin q ⊕ Fin q)

/-- **The two sites of a strand are the physical channel pins.** -/
theorem orderedProductChart_sitePins :
    orderedProductChart (physicalPinChart (singleHostNumbering colour))
        (physicalPinChart (singleHostNumbering colour)) =
      physicalPinChart (physicalChannelNumbering colour) := by
  ext z ⟨i, j⟩
  obtain ⟨⟨u, w⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective z
  change orderedProductChart (physicalPinChart (singleHostNumbering colour))
      (physicalPinChart (singleHostNumbering colour)) (Fin.append u w) (i, j) =
    physicalPinChart (physicalChannelNumbering colour) (Fin.append u w) (i, j)
  rw [PortPlacement.orderedProductChart_apply_append]
  have hu : (u = singleHostNumbering colour i) ↔ u 0 = colour i := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext k
      fin_cases k
      exact h
  have hw : (w = singleHostNumbering colour j) ↔ w 0 = colour j := by
    constructor
    · rintro rfl
      rfl
    · intro h
      funext k
      fin_cases k
      exact h
  have hz : (Fin.append u w = physicalChannelNumbering colour (i, j)) ↔ (u 0 = colour i ∧ w 0 = colour j) := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h1, h2⟩
      funext k
      fin_cases k
      · exact h1
      · exact h2
  simp only [physicalPinChart, Matrix.of_apply]
  by_cases h1 : u 0 = colour i <;> by_cases h2 : w 0 = colour j <;> simp [hu, hw, hz, h1, h2]

/-- **The reversed conjugate of a chart through the channel pins** exchanges the two sites and conjugates. -/
theorem reverseDualProbeChart_pins {Y : Type} (Kc : Matrix (I × I) Y ℂ) :
    reverseDualProbeChart (physicalPinChart (physicalChannelNumbering colour) * Kc) =
      physicalPinChart (physicalChannelNumbering colour) * Matrix.of (fun (p : I × I) (y : Y) => star (Kc (p.2, p.1) y)) := by
  have selected : ∀ (N : Matrix (I × I) Y ℂ) (i : I × I) (a : Y),
      (physicalPinChart (physicalChannelNumbering colour) * N) (physicalChannelNumbering colour i) a = N i a := by
    intro N i a
    simp [Matrix.mul_apply, physicalPinChart, (physicalChannelNumbering colour).injective.eq_iff, ite_mul]
  have zero : ∀ (N : Matrix (I × I) Y ℂ) (p : Fin 2 → Fin q ⊕ Fin q) (a : Y),
      p ∉ Set.range (physicalChannelNumbering colour) →
        (physicalPinChart (physicalChannelNumbering colour) * N) p a = 0 := by
    intro N p a outside
    simp only [Matrix.mul_apply, physicalPinChart, Matrix.of_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (fun h => outside ⟨i, h.symm⟩), zero_mul]
  have reversed : ∀ i j : I, physicalChannelNumbering colour (i, j) ∘ Fin.rev = physicalChannelNumbering colour (j, i) := by
    intro i j
    funext k
    fin_cases k <;> rfl
  ext p a
  change star ((physicalPinChart (physicalChannelNumbering colour) * Kc) (p ∘ Fin.rev) a) = _
  by_cases inside : p ∈ Set.range (physicalChannelNumbering colour)
  · obtain ⟨⟨i, j⟩, rfl⟩ := inside
    rw [reversed, selected, selected]
    rfl
  · have outside : p ∘ Fin.rev ∉ Set.range (physicalChannelNumbering colour) := by
      rintro ⟨⟨i, j⟩, h⟩
      apply inside
      refine ⟨(j, i), ?_⟩
      rw [← reversed, h]
      funext k
      simp
    rw [zero _ _ _ outside, zero _ _ _ inside, star_zero]

end Pins

section FirstSite

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {X I Y : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]

/-- **The coaction of a reader of a letter on the two sites of a strand from the coaction on the first
site** Lemmas 13.19 and 14.32: if a reader `ρ_s` of the strand acts on the first site of the isometric
chart `Kc` of the letter as the reader `ρ`, `(ρ_s z ⊗ 1) Kc = Kc ρ_z`, the coaction of `ρ` is the coaction of
`ρ_s` on the first site compressed to the chart, a member when the coaction of `ρ_s` and the identity of the
letter are. -/
theorem coactionPorts_firstSite (codePl : PortPlacement R X) (rail : PortPlacement R I) {ρs : X → Matrix I I ℂ}
    (hs : CoactionPorts codePl rail ρs) (Kc : Matrix (I × I) Y ℂ) (Kiso : Kcᴴ * Kc = 1)
    {u : Fin (rail.n + rail.n) → Bool} {p : Fin (rail.n + rail.n) → R.PortCurrent}
    {A : Matrix (Fin (rail.n + rail.n) → Fin q ⊕ Fin q) Y ℂ}
    (hu : u = Fin.append rail.shore rail.shore) (hp : p = Fin.append rail.current rail.current)
    (hA : A = orderedProductChart rail.chart rail.chart * Kc)
    (wire : (1 : Matrix Y Y ℂ) ∈ R.currentCodeMapBank u u p p A A)
    {ρ : X → Matrix Y Y ℂ} (chart : ∀ z, (ρs z ⊗ₖ (1 : Matrix I I ℂ)) * Kc = Kc * ρ z) :
    SymPlGH.Evaluation.Frames.coactionMatrix ρ ∈ R.currentCodeMapBank u (Fin.append codePl.shore u) p
      (Fin.append codePl.current p) A (orderedProductChart codePl.chart A) := by
  subst hu hp hA
  have isoPair : (orderedProductChart rail.chart rail.chart)ᴴ * orderedProductChart rail.chart rail.chart = 1 := by
    convert orderedProductChart_isometry rail.chart rail.chart rail.iso rail.iso
  have isoOut : (orderedProductChart codePl.chart (orderedProductChart rail.chart rail.chart))ᴴ *
      orderedProductChart codePl.chart (orderedProductChart rail.chart rail.chart) = 1 := by
    convert orderedProductChart_isometry codePl.chart _ codePl.iso isoPair
  have proj : Kc * Kcᴴ ∈ R.currentCodeMapBank (Fin.append rail.shore rail.shore) (Fin.append rail.shore rail.shore)
      (Fin.append rail.current rail.current) (Fin.append rail.current rail.current)
      (orderedProductChart rail.chart rail.chart) (orderedProductChart rail.chart rail.chart) := by
    have k := (R.currentCodeMapBank_rechart _ _ Kc Kc 1).mp wire
    rwa [Matrix.mul_one] at k
  have h1 := R.currentCodeMapBank_parallel (show SymPlGH.Evaluation.Frames.coactionMatrix ρs ∈ _ from hs) rail.wire
  have h2 := R.currentCodeMapBank_assocOutputRight h1
  have projOut := R.currentCodeMapBank_rangeProj_oneLeft codePl.wire proj
  have h3 := R.currentCodeMapBank_compress isoPair isoOut proj h2 projOut
  rw [← orderedProductChart_mul_right] at h3
  convert h3 using 1
  have e0 : (SymPlGH.Evaluation.Frames.coactionMatrix ρs ⊗ₖ (1 : Matrix I I ℂ)).submatrix
      (Equiv.prodAssoc X I I).symm id * Kc =
      ((1 : Matrix X X ℂ) ⊗ₖ Kc) * SymPlGH.Evaluation.Frames.coactionMatrix ρ := by
    ext ⟨z, i, j⟩ g
    have hc := congrFun (congrFun (chart z) (i, j)) g
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Equiv.prodAssoc_symm_apply,
      Matrix.kroneckerMap_apply, SymPlGH.Evaluation.Frames.coactionMatrix, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc ⊢
    exact hc
  rw [Matrix.mul_assoc, e0, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Kiso, Matrix.one_kronecker_one, Matrix.one_mul]

end FirstSite

section Bank

variable {q : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀} (D : FramedProductData P₀ R₀)
  {σ : Type} [Fintype σ] [DecidableEq σ] (E : ExchangeFamily D.residuePalette σ)
  (M : MarkedMirrorPlacement D.residuePalette)
  (edge : ∀ i j, D.presentation.field.complexEmbedding (D.presentation.block i j ^ (M.period - 1)) =
    star (D.presentation.field.complexEmbedding (D.presentation.block i j)))
  (left : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.leftFields.get (M.leftLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.leftFields.get i a)))
  (right : ∀ i a, D.presentation.field.complexEmbedding (D.presentation.rightFields.get (M.rightLabel i) a) =
    star (D.presentation.field.complexEmbedding (D.presentation.rightFields.get i a)))
  (conjK : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ z, D.presentation.field.complexEmbedding (conjK z) = star (D.presentation.field.complexEmbedding z))
  (finite : ∀ m (word : Fin m → Bool), (ResidueBoundaryGadget.rays D.residuePalette word).Finite)
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  {C : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}
  (Bk : NativeBankShoreData C)
  (U : ∀ s, NativeProbePlacement D.residuePalette colour D.presentation.field.complexEmbedding side (E.word s)
    (E.chart s))
  {Ex : ExactFieldPresentation} (period : ℕ) (lift : D.presentation.field.K →+* Ex.K)
  (keepLift : ∀ z, Ex.complexEmbedding (lift z) = D.presentation.field.complexEmbedding z)

/-- **The placed identity of a current of a bank** (Lemma 14.13): the projector of its packet. -/
theorem bankCurrent_wire (x : Bk.Label) :
    (1 : Matrix (Fin C.split.blockCount) (Fin C.split.blockCount) ℂ) ∈ D.residuePalette.currentCodeMapBank
      (neutralChannelWord side) (neutralChannelWord side) 0 0
      (C.physicalCarriedAtomChart x.selected.representative Bk.root)
      (C.physicalCarriedAtomChart x.selected.representative Bk.root) := by
  refine ⟨(Bk.labelPacketCut x).projector, (Bk.labelPacketCut x).projectorScale,
    (Bk.labelPacketCut x).projectorScale.ne_zero, ?_⟩
  rw [(Bk.labelPacketCut x).projectorRead, Bk.labelPacketCut_chart x, Matrix.mul_one]

/-- The physical carried atom chart of a current is an isometry. -/
theorem bankCurrent_iso (x : Bk.Label) :
    (C.physicalCarriedAtomChart x.selected.representative Bk.root)ᴴ *
      C.physicalCarriedAtomChart x.selected.representative Bk.root = 1 := by
  have h := (Bk.labelPacketCut x).isometry
  rwa [Bk.labelPacketCut_chart x] at h

/-- **A current of a bank on the two sites of its strand**, on the residue palette: the current `0` and its
physical carried atom chart. -/
def bankCurrentPlacement (x : Bk.Label) : PortPlacement D.residuePalette (Fin C.split.blockCount) :=
  PortPlacement.ofWire 2 (neutralChannelWord side) 0 (C.physicalCarriedAtomChart x.selected.representative Bk.root)
    (bankCurrent_iso D Bk x) (bankCurrent_wire D Bk x)

/-- **A current of a bank on the two sites of its strand**, on the local palette with extended coefficients. -/
def bankCurrentLocalPlacement (x : Bk.Label) :
    PortPlacement (localExt D.residuePalette period lift) (Fin C.split.blockCount) :=
  PortPlacement.ofWire 2 (neutralChannelWord side) 0 (C.physicalCarriedAtomChart x.selected.representative Bk.root)
    (bankCurrent_iso D Bk x) (currentCodeMapBank_toLocal period lift keepLift (bankCurrent_wire D Bk x))

/-- **The left action of an atom on the chart of a current is its reader** (Lemma 14.32): the block of the
passage of the own code through the strand at the vacuum point, on the first site of the carried atom
chart, is the diagonal unit of the left atom reader. -/
theorem bankAtomReader_chart (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) (z : E.X s) :
    (passageBlock (U s).passage r z ⊗ₖ (1 : Matrix I I ℂ)) * C.carriedAtomProbeChart x.selected.representative Bk.root =
      C.carriedAtomProbeChart x.selected.representative Bk.root *
        (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj z := by
  have blocks := checkerboardBlockProjections_of_copyNatural (U s).passage (U s).iso (U s).coiso
    (U s).copyNatural (U s).probeUnit
  let τ : Equiv.Perm (E.X s) := (ψ.symm.trans (bankAtomPerm Bk x)).trans ψ
  have sat : ∀ g, x.selected.representative * passageBlock (U s).passage r g * x.selected.representativeᴴ =
      passageBlock (U s).passage r (τ g) := by
    intro g
    rw [vacuum, vacuum, bankAtomPerm_spec]
    simp [τ]
  rw [leftAtom_chart (fun a b => blocks.rowProduct r a b) x.selected.representative x.selected.iso τ sat
    (C.carriedAtomProbeChart x.selected.representative Bk.root) ψ (C.codeAtomLength Bk.root)⁻¹
    (fun y i j => by rw [C.carriedAtomProbeChart_entry, vacuum]; simp) z]
  congr 1
  ext u v
  have he : ψ.symm (τ.symm z) = bankAtomEquiv Bk x ψ z := by
    simp [τ, bankAtomEquiv]
  change _ = embeddedOperator (diagonalReaderOf (bankAtomEquiv Bk x ψ)) z u v
  rw [he, embeddedOperator_diagonalReaderOf]
  rfl

/-- **The chart of the genuine mate of a current** in the host coordinates: column `g` the matrix
`P_g Wᴴ`, normalized, the carried chart with the two sites exchanged and conjugated. -/
def bankDualAtomChart (x : Bk.Label) : Matrix (I × I) (Fin C.split.blockCount) ℂ :=
  Matrix.of fun p g => star (C.carriedAtomProbeChart x.selected.representative Bk.root (p.2, p.1) g)

/-- The entries of the bank dual atom chart, in closed form. -/
theorem bankDualAtomChart_entry (x : Bk.Label) (i j : I) (g : Fin C.split.blockCount) :
    bankDualAtomChart D Bk x (i, j) g =
      (C.codeAtomLength Bk.root)⁻¹ * (C.split.codeAtom g * (x.selected.representative)ᴴ) i j := by
  have hP := C.split.codeAtom_hermitian g
  have real : star (C.codeAtomLength Bk.root) = C.codeAtomLength Bk.root := Complex.conj_ofReal _
  change star (C.carriedAtomProbeChart x.selected.representative Bk.root (j, i) g) = _
  rw [C.carriedAtomProbeChart_entry, star_mul', star_inv₀, real]
  congr 1
  rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul, hP.eq]

/-- The physical chart of the genuine mate of a current is the pin chart after the mate chart. -/
theorem bankCurrent_mateChart (x : Bk.Label) :
    reverseDualProbeChart (C.physicalCarriedAtomChart x.selected.representative Bk.root) =
      physicalPinChart (physicalChannelNumbering colour) * bankDualAtomChart D Bk x :=
  reverseDualProbeChart_pins colour _

/-- The bank dual atom chart is an isometry. -/
theorem bankDualAtomChart_iso (x : Bk.Label) : (bankDualAtomChart D Bk x)ᴴ * bankDualAtomChart D Bk x = 1 := by
  have h := reverseDualProbeChart_isometry _ (bankCurrent_iso D Bk x)
  rw [bankCurrent_mateChart, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (physicalPinChart _)ᴴ,
    physicalPinChart_isometry, Matrix.one_mul] at h
  exact h

/-- **The left action of an atom on the chart of the mate of a current is the reader of the dual**
(Lemma 14.32): on the column `P_g Wᴴ` the atom `P_b` acts by `[b = g]`, the diagonal unit of the dual reader. -/
theorem bankDualReader_chart (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r) (z : E.X s) :
    (passageBlock (U s).passage r z ⊗ₖ (1 : Matrix I I ℂ)) * bankDualAtomChart D Bk x =
      bankDualAtomChart D Bk x * (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj z := by
  rw [vacuum]
  ext ⟨i, j⟩ g
  have lhs : ((C.split.codeAtom (ψ.symm z) ⊗ₖ (1 : Matrix I I ℂ)) * bankDualAtomChart D Bk x) (i, j) g =
      (C.codeAtomLength Bk.root)⁻¹ *
        (C.split.codeAtom (ψ.symm z) * (C.split.codeAtom g * (x.selected.representative)ᴴ)) i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, bankDualAtomChart_entry]
    rw [Matrix.mul_apply (M := C.split.codeAtom (ψ.symm z)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [lhs, ← Matrix.mul_assoc, C.split.codeAtom_mul]
  change _ = ∑ g', bankDualAtomChart D Bk x (i, j) g' * embeddedOperator (diagonalReaderOf ψ.symm) z g' g
  simp only [embeddedOperator_diagonalReaderOf, mul_ite, mul_one, mul_zero]
  by_cases hg : ψ.symm z = g
  · subst hg
    simp [bankDualAtomChart_entry]
  · have hg' : ¬ g = ψ.symm z := fun h => hg h.symm
    simp [hg, hg']

/-- **The coaction of the reader of a current is a member** Lemmas 13.19 and 14.32 on the residue palette:
the coaction of the point reader of the strand at the vacuum point on the first site, compressed to the
carried atom chart. -/
theorem bankAtomReader_coactionPorts (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r)
    (point : codePointColumn r ∈ D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (E.word s) 0 0
      (emptyChart q) (E.chart s)) :
    CoactionPorts (ExchangeFamily.residuePlacement E s) (bankCurrentPlacement D Bk x)
      (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj :=
  coactionPorts_firstSite (u := (bankCurrentPlacement D Bk x).shore) (p := (bankCurrentPlacement D Bk x).current)
    (A := (bankCurrentPlacement D Bk x).chart) (ExchangeFamily.residuePlacement E s)
    (railPinPlacement D Bk.control)
    (railReader_coactionPorts D E M edge left right conjK keep finite Bk.control U s r flips point)
    (C.carriedAtomProbeChart x.selected.representative Bk.root)
    (C.carriedAtomProbeChart_isometry _ x.selected.iso x.selected.coiso Bk.root)
    rfl (append_zero_currents 1 1).symm
    (by
      simp only [bankCurrentPlacement, railPinPlacement, PortPlacement.ofWire, orderedProductChart_sitePins]
      rfl)
    (bankCurrentPlacement D Bk x).wire
    (fun z => bankAtomReader_chart D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips z)

/-- **The coaction of the reader of the dual of a current is a member** Lemmas 13.19 and 14.32 on the
residue palette, at the genuine mate of the placement of the current. -/
theorem bankDualReader_coactionPorts (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r)
    (point : codePointColumn r ∈ D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (E.word s) 0 0
      (emptyChart q) (E.chart s)) :
    CoactionPorts (ExchangeFamily.residuePlacement E s) (bankCurrentPlacement D Bk x).mate
      (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips).proj :=
  coactionPorts_firstSite (u := (bankCurrentPlacement D Bk x).mate.shore)
    (p := (bankCurrentPlacement D Bk x).mate.current) (A := (bankCurrentPlacement D Bk x).mate.chart)
    (ExchangeFamily.residuePlacement E s) (railPinPlacement D Bk.control)
    (railReader_coactionPorts D E M edge left right conjK keep finite Bk.control U s r flips point)
    (bankDualAtomChart D Bk x) (bankDualAtomChart_iso D Bk x)
    (by
      funext k
      fin_cases k <;> rfl)
    (by
      rw [show (railPinPlacement D Bk.control).current = 0 from rfl, append_zero_currents]
      funext k
      exact neg_zero)
    (by
      simp only [bankCurrentPlacement, railPinPlacement, PortPlacement.ofWire, PortPlacement.mate,
        orderedProductChart_sitePins]
      exact bankCurrent_mateChart D Bk x)
    (bankCurrentPlacement D Bk x).mate.wire
    (fun z => bankDualReader_chart D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips z)

/-- **The coactions of the two orientations of a current are members** (Lemma 13.23 and Section 14) of
the local palette with extended coefficients: the left atom reader at the current moved to the letter
coordinates, the dual reader at its genuine mate, when the state of the vacuum point of the code is a
member. -/
theorem bankName_coactionMem (x : Bk.Label) (s : σ) (ψ : Fin C.split.blockCount ≃ E.X s) (r : E.X s)
    (vacuum : ∀ a, passageBlock (U s).passage r a = C.split.codeAtom (ψ.symm a))
    (flips : (exchangeCodes D E M edge left right conjK keep finite).PointFlips s r)
    (point : codePointColumn r ∈ D.residuePalette.currentCodeMapBank (fun i : Fin 0 => i.elim0) (E.word s) 0 0
      (emptyChart q) (E.chart s))
    {n : ℕ} (V : Matrix (Fin n) (Fin C.split.blockCount) ℂ) (iso : Vᴴ * V = 1) (coiso : V * Vᴴ = 1) (o : Bool) :
    CoactionMem (ExchangeFamily.localPlacement E period lift keepLift s)
      (cond o ((bankCurrentLocalPlacement D Bk period lift keepLift x).conj V iso coiso).mate
        ((bankCurrentLocalPlacement D Bk period lift keepLift x).conj V iso coiso))
      ((bankNameCarriers D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips V iso coiso).reader o).proj := by
  have hc : (ExchangeFamily.localPlacement E period lift keepLift s).current =
      D.residuePalette.loosenCurrent period ∘ (0 : Fin (E.len s) → D.residuePalette.PortCurrent) := by
    funext i
    exact (D.residuePalette.loosenCurrent_zero period).symm
  have hl : (bankCurrentLocalPlacement D Bk period lift keepLift x).current =
      D.residuePalette.loosenCurrent period ∘ (0 : Fin 2 → D.residuePalette.PortCurrent) := by
    funext i
    exact (D.residuePalette.loosenCurrent_zero period).symm
  have hl' : (bankCurrentLocalPlacement D Bk period lift keepLift x).mate.current =
      D.residuePalette.loosenCurrent period ∘ (bankCurrentPlacement D Bk x).mate.current := by
    funext i
    show (-0 : (localExt D.residuePalette period lift).PortCurrent) = D.residuePalette.loosenCurrent period (-0)
    rw [neg_zero, neg_zero, D.residuePalette.loosenCurrent_zero period]
  have forward := coactionMem_localExt period lift keepLift (ExchangeFamily.localPlacement E period lift keepLift s)
    (bankCurrentLocalPlacement D Bk period lift keepLift x) _ _ hc hl
    (bankAtomReader_coactionPorts D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips point)
  have mate := coactionMem_localExt period lift keepLift (ExchangeFamily.localPlacement E period lift keepLift s)
    (bankCurrentLocalPlacement D Bk period lift keepLift x).mate _ _ hc hl'
    (bankDualReader_coactionPorts D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips point)
  unfold bankNameCarriers
  exact NameCarriers.ofCarrier_coactionMem (bankCarrier D E M edge left right conjK keep finite Bk U x) V iso coiso s
    (bankAtomReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips)
    (bankDualReader D E M edge left right conjK keep finite Bk U x s ψ r vacuum flips) True True _ _ _ _
    (ExchangeFamily.localPlacement E period lift keepLift s) (bankCurrentLocalPlacement D Bk period lift keepLift x)
    forward mate o

end Bank

end SymPlGH.Record.Direct
