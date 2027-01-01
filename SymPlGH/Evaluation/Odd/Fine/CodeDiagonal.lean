module

public import SymPlGH.Evaluation.Odd.Fine.CodeCross
public import SymPlGH.Problem.NativeFine.NativeFineDiagram
public import SymPlGH.Problem.NativeFine.NativeFineSeed
public import SymPlGH.Problem.NativeFine.NativeFineCodeProduct
public import SymPlGH.Problem.NativeFine.NativeFineCodeStates
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost
public import SymPlGH.Evaluation.Frames.PlacedDiagonal

/-!
# The self-crossing of a fine code fixes its coproduct (Lemma 15.16)

See Section 15.

The literal code generators of a fine code (its atom projector, product, unit, vacuum atom and
self-crossing) are actual in the atom chart, each up to a nonzero complex factor (the factors are
powers of the atom length `√size`, which need not lie in the field of the palette). They form a
`NativeCodeDiagramPlacement` (`FineCodeData.exists_codePlacement`), so finite raw type of the
palette places every literal code diagram. The self-crossing is unitary and self-adjoint
(`cross_self`), and the unit and vacuum atom pass it by the flips (`selfCodeSeed_laws`); these
are the hypotheses of the diagonal lemma of Section 13 with the vacuum atom as its point, and the
four positive-power conditions are the finite rays of four placed literal diagrams
(`NativeCodeDiagramPlacement.exchange_copy_invariant`). Hence `σ Δ = Δ` (`cross_fixesCopy`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open SymPlGH.ChannelProjection (entries)
open scoped Classical Matrix Kronecker

section Scaled

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- A placement read with a complex factor is a supported neutral operator. -/
theorem nonempty_supportedNeutral_of_read {a b : ℕ} {side : Bool} {u : Fin a → Bool} {v : Fin b → Bool}
    {A B : Type} [Fintype A] [Fintype B] {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} {T : Matrix B A ℂ}
    (G : MarkedRectangularOperator R u v 0 0) (z : ℂ) (live : z ≠ 0)
    (read : G.table.map P.field.complexEmbedding = z • (K * T * Jᴴ))
    (input : u = fun _ => side) (output : v = fun _ => side) :
    Nonempty (SupportedNeutralOperator (R := R) (side := side) P.field.complexEmbedding J K T) := by
  refine ⟨⟨G.castWordsAndCurrents input output rfl rfl, z, live, ?_⟩⟩
  rwa [table_castWordsAndCurrents]

/-- A bank member gives supported neutral data. -/
theorem nonempty_supportedNeutral_of_mem {a b : ℕ} {side : Bool} {u : Fin a → Bool} {v : Fin b → Bool}
    {A B : Type} [Fintype A] [Fintype B] {J : Matrix (Fin a → Fin l ⊕ Fin r) A ℂ}
    {K : Matrix (Fin b → Fin l ⊕ Fin r) B ℂ} {T : Matrix B A ℂ} (c : ℂ) (hc : c ≠ 0)
    (placed : c • T ∈ R.currentCodeMapBank u v 0 0 J K)
    (input : u = fun _ => side) (output : v = fun _ => side) :
    Nonempty (SupportedNeutralOperator (R := R) (side := side) P.field.complexEmbedding J K T) := by
  obtain ⟨G, s, live, read⟩ := placed
  refine nonempty_supportedNeutral_of_read G (P.field.complexEmbedding s * c)
    (mul_ne_zero ((map_ne_zero _).mpr live) hc) ?_ input output
  rw [read, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

end Scaled

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL)

set_option maxHeartbeats 3000000 in
/-- **The literal code generators of a fine code are placed** in its atom chart. -/
theorem exists_codePlacement (s : Bool) :
    ∃ L : NativeCodeDiagramPlacement X.palette (d.F.shore s) 2 X.presentation.field.complexEmbedding
        (SymPlGH.ordinaryCodeSeed (d.root s) (d.cross s s)),
      L.inclusion 1 = codePairInclusion (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) 1 := by
  have := d.nonempty
  have := d.nonempty_colour
  have αLive : ((d.D s).atomColumnLength (d.root s)) ≠ 0 := (d.D s).atomColumnLength_ne_zero (d.root s)
  have bIso : (d.B s)ᴴ * (d.B s) = 1 := d.B_isometry s
  have kIso : (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ * (orderedProductChart (d.F.chart s) (d.F.chart s)) = 1 := orderedProductChart_isometry (d.F.chart s) (d.F.chart s) (d.F.isometry s) (d.F.isometry s)
  have hIso : (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)ᴴ * (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (d.B s)ᴴ, ← Matrix.mul_assoc (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ, kIso, Matrix.one_mul, bIso]
  -- the atom projector
  have projector : (1 : Matrix (Fin (d.s s)) (Fin (d.s s)) ℂ) ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore s))
      (neutralChannelWord (d.F.shore s)) 0 0 (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) := by
    obtain ⟨G, c, live, read⟩ := d.code s
    refine ⟨G, c, live, ?_⟩
    change G.table.map X.presentation.field.complexEmbedding = X.presentation.field.complexEmbedding c • (((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s)) * 1 * ((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s))ᴴ)
    rw [read, ← d.B_projection s, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  -- the product, up to the atom length
  have product : ((d.D s).atomColumnLength (d.root s))⁻¹ • (coordinateCopy (C := (Fin (d.s s))))ᴴ ∈ X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))) (neutralChannelWord (d.F.shore s)) 0 0
      (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) := by
    have hostProduct := X.palette.currentCodeMapBank_fineMatrixProduct (d.F.chart s) (d.real s) (d.F.wire s)
      X.mirror X.conj X.keep X.edge X.left X.right
    obtain ⟨Q, c, cLive, qRead⟩ := d.code s
    have included : Q.table.map X.presentation.field.complexEmbedding = X.presentation.field.complexEmbedding c • ((orderedProductChart (d.F.chart s) (d.F.chart s)) * ((d.B s) * (d.B s)ᴴ) * (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ) := by
      rw [d.B_projection s]
      exact qRead
    have enter : (d.B s) ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))
        0 0 (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s)) := by
      refine ⟨Q, c, cLive, ?_⟩
      change _ = _ • ((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s) * ((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s))ᴴ)
      rw [included, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have exit : (d.B s)ᴴ ∈ X.palette.currentCodeMapBank (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))
        0 0 (orderedProductChart (d.F.chart s) (d.F.chart s)) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) := by
      refine ⟨Q, c, cLive, ?_⟩
      change _ = _ • (((orderedProductChart (d.F.chart s) (d.F.chart s)) * (d.B s)) * (d.B s)ᴴ * (orderedProductChart (d.F.chart s) (d.F.chart s))ᴴ)
      rw [included]
      simp only [Matrix.mul_assoc]
    have inIso := orderedProductChart_isometry (orderedProductChart (d.F.chart s) (d.F.chart s)) (orderedProductChart (d.F.chart s) (d.F.chart s)) kIso kIso
    have zeroAppend : Fin.append (0 : Fin 2 → X.palette.PortCurrent) (0 : Fin 2 → X.palette.PortCurrent) = 0 := by
      funext i
      exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
    have first : (d.B s) ⊗ₖ (d.B s) ∈ X.palette.currentCodeMapBank
        (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s)))
        (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))) 0 0
        (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)) (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s)) (orderedProductChart (d.F.chart s) (d.F.chart s))) := by
      simpa only [zeroAppend] using X.palette.currentCodeMapBank_parallel enter enter
    have paid := X.palette.currentCodeMapBank_series (B := (orderedProductChart (d.F.chart s) (d.F.chart s))) (by convert kIso)
      (X.palette.currentCodeMapBank_series (B := orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s)) (orderedProductChart (d.F.chart s) (d.F.chart s))) (by convert inIso) first
        hostProduct) exit
    have hostRead := normalizedFineCodeMultiplication_read (d.D s) (d.root s)
    have productRead := congrArg ((d.B s)ᴴ * ·) hostRead
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, bIso, Matrix.one_mul] at productRead
    rw [← productRead]
    exact paid
  -- the unit and the vacuum, up to the atom length
  have cup := X.palette.currentCodeMapBank_fineCup (d.F.chart s) (d.real s) (d.F.wire s)
  have unitRead := normalizedFineCodeCup_read (d.D s) (d.root s)
  have unit : ∃ G : MarkedRectangularOperator X.palette Fin.elim0 (neutralChannelWord (d.F.shore s)) 0 0,
      ∃ z : ℂ, z ≠ 0 ∧ G.table.map X.presentation.field.complexEmbedding = z • ((orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) * (Matrix.of fun (_ : (Fin (d.s s))) (_ : Unit) => (1 : ℂ)) *
        (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)ᴴ) := by
    obtain ⟨G, c, live, read⟩ := cup
    refine ⟨G, X.presentation.field.complexEmbedding c * ((d.D s).atomColumnLength (d.root s)), mul_ne_zero ((map_ne_zero _).mpr live) αLive, ?_⟩
    rw [read, unitRead, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
  have vacuum : ∃ G : MarkedRectangularOperator X.palette Fin.elim0 (neutralChannelWord (d.F.shore s)) 0 0,
      ∃ z : ℂ, z ≠ 0 ∧ G.table.map X.presentation.field.complexEmbedding = z • ((orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) * Matrix.single (d.root s) () (1 : ℂ) *
        (emptyPacketChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)ᴴ) := by
    obtain ⟨G, c, live, read⟩ := d.vacuumState s
    refine ⟨G, X.presentation.field.complexEmbedding c * ((d.D s).atomColumnLength (d.root s)), mul_ne_zero ((map_ne_zero _).mpr live) αLive, ?_⟩
    have value : (Matrix.of fun p (_ : Unit) => entries ((d.D s).codeAtom (d.root s)) p) =
        ((d.D s).atomColumnLength (d.root s)) • ((d.B s) * Matrix.single (d.root s) () (1 : ℂ)) := by
      ext p t
      cases t
      have column : ((d.B s) * Matrix.single (d.root s) () (1 : ℂ)) p () = (d.B s) p (d.root s) := by
        simp [Matrix.mul_apply, Matrix.single_apply]
      change entries ((d.D s).codeAtom (d.root s)) p = ((d.D s).atomColumnLength (d.root s)) * ((d.B s) * Matrix.single (d.root s) () (1 : ℂ)) p ()
      rw [column]
      exact congrFun ((d.D s).uniformAtomChart_scaled (d.root s) (d.root s)) p
    rw [read, value, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp only [Matrix.mul_assoc]
  -- the self-crossing
  have cross : d.cross s s ∈ X.palette.currentCodeMapBank
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s)))
      (Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s))) 0 0
      (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)) (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)) := by
    obtain ⟨_, _, _, _, inverse, _, _⟩ := d.F.paid_selfCodeInverse s (d.D s) (d.root s) (d.one s)
      (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
      X.keep X.edge X.left X.right (d.finite_word s)
    obtain ⟨placed, _, _⟩ := d.F.paid_selfPairedCodeExchange s (d.D s) (d.root s) (d.one s)
      (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
      X.keep X.edge X.left X.right (d.finite_word s)
    have eq : d.pass s s = (restrictBetweenCurrentCharts (d.B s) (d.B s)
        (successiveCarrierPassage (d.exch s s) (d.exch s s)))ᴴ := by
      rw [pass, strandPass, mixedProbePassage_eq_carrierPassage]
    rw [cross, eq, ← inverse]
    exact placed
  -- the placement
  let Sd := SymPlGH.ordinaryCodeSeed (d.root s) (d.cross s s)
  let e₀ := Equiv.ofUnique (CodeWordIndex (Fin (d.s s)) 0) Unit
  let e₁ := Equiv.funUnique (Fin 1) (Fin (d.s s))
  let e₂ := finTwoArrowEquiv (Fin (d.s s))
  have emptyWord : (Fin.elim0 : Fin 0 → Bool) = fun _ => (d.F.shore s) := funext fun i => i.elim0
  have oneWord := neutralChannelWord_constant (d.F.shore s)
  have pairWord : Fin.append (neutralChannelWord (d.F.shore s)) (neutralChannelWord (d.F.shore s)) = fun _ => (d.F.shore s) := by
    rw [oneWord]
    funext i
    exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i
  obtain ⟨p⟩ := nonempty_supportedNeutral_of_mem 1 one_ne_zero (by rwa [one_smul]) oneWord oneWord
  obtain ⟨m⟩ := nonempty_supportedNeutral_of_mem ((d.D s).atomColumnLength (d.root s))⁻¹ (inv_ne_zero αLive) product pairWord oneWord
  obtain ⟨Gu, zu, uLive, uRead⟩ := unit
  obtain ⟨u⟩ := nonempty_supportedNeutral_of_read Gu zu uLive uRead emptyWord oneWord
  obtain ⟨Gv, zv, vLive, vRead⟩ := vacuum
  obtain ⟨v⟩ := nonempty_supportedNeutral_of_read Gv zv vLive vRead emptyWord oneWord
  obtain ⟨x⟩ := nonempty_supportedNeutral_of_mem 1 one_ne_zero (by rwa [one_smul]) pairWord pairWord
  let emptyChart : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ := emptyPacketChart
  have h₀ : codePairInclusion (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) 0 = emptyChart.submatrix id e₀ := rfl
  have h₁ : codePairInclusion (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) 1 = (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s).submatrix id e₁ := codePairInclusion_one (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)
  have h₂ : codePairInclusion (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) 2 = (orderedProductChart (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s)).submatrix id e₂ := by
    rw [← codePairInclusion_concatenate (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) 1 1, codePairInclusion_one]
    rfl
  have mulRead : ((coordinateCopy (C := (Fin (d.s s))))ᴴ).submatrix e₁ e₂ = Sd.mul := by
    ext y z
    change star (if (z 0, z 1) = (y 0, y 0) then (1 : ℂ) else 0) =
      if z 0 = z 1 ∧ y 0 = z 0 then 1 else 0
    simp only [apply_ite star, star_one, star_zero, Prod.mk.injEq]
    apply if_congr ?_ rfl rfl
    exact ⟨fun ⟨h, k⟩ => ⟨h.trans k.symm, h.symm⟩, fun ⟨h, k⟩ => ⟨k.symm, h.symm.trans k.symm⟩⟩
  have vacRead : (Matrix.single (d.root s) () (1 : ℂ)).submatrix e₁ e₀ = Sd.vacuum := by
    ext y t
    change (Matrix.single (d.root s) () (1 : ℂ) : Matrix (Fin (d.s s)) Unit ℂ) (y 0) () =
      if y 0 = d.root s then 1 else 0
    simp only [Matrix.single_apply, and_true]
    exact if_congr eq_comm rfl rfl
  refine ⟨NativeCodeDiagramPlacement.ofPairInclusion (S := Sd) (orderedProductChart (d.F.chart s) (d.F.chart s) * d.B s) hIso ?_ ?_ ?_ ?_ ?_, rfl⟩
  · rw [h₁]
    have paid := p.reindex e₁ e₁
    rw [Matrix.submatrix_one_equiv] at paid
    exact paid
  · rw [h₁, h₂, ← mulRead]
    exact m.reindex e₂ e₁
  · rw [h₀, h₁]
    exact u.reindex e₀ e₁
  · rw [h₀, h₁, ← vacRead]
    exact v.reindex e₀ e₁
  · rw [h₂]
    exact x.reindex e₂ e₂

set_option maxHeartbeats 3000000 in
/-- **Lemma 15.16**: the self-crossing of a fine code fixes its coproduct, `σ Δ = Δ` (the diagonal
lemma of Section 13, as in Lemma 15.16). -/
theorem cross_fixesCopy (s : Bool) :
    d.cross s s * Frames.copyMatrix (Fin (d.s s)) = Frames.copyMatrix (Fin (d.s s)) := by
  have := d.nonempty
  have := d.nonempty_colour
  obtain ⟨L, _⟩ := d.exists_codePlacement s
  obtain ⟨_, _, _, _, inverse, _, _⟩ := d.F.paid_selfCodeInverse s (d.D s) (d.root s) (d.one s)
    (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
    X.keep X.edge X.left X.right (d.finite_word s)
  have eq : d.pass s s = (restrictBetweenCurrentCharts (d.B s) (d.B s)
      (successiveCarrierPassage (d.exch s s) (d.exch s s)))ᴴ := by
    rw [pass, strandPass, mixedProbePassage_eq_carrierPassage]
  obtain ⟨-, -, nat⟩ := d.F.selfCodeSeed_laws s (d.D s) (d.root s) (d.one s)
    (fun a => d.sizes s a (d.root s)) (d.code s) (d.native s) (d.common s) (d.real s) X.mirror X.conj
    X.keep X.edge X.left X.right (d.finite_word s) (d.line s)
  have crossEq : d.cross s s = restrictProbePassage (d.B s) (successiveCarrierPassage
      (((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ d.B s)ᴴ *
        (successiveCablePassage (d.exch s s) (d.exch s s) *
          (d.B s ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ))))
      (((1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ) ⊗ₖ d.B s)ᴴ *
        (successiveCablePassage (d.exch s s) (d.exch s s) *
          (d.B s ⊗ₖ (1 : Matrix (FineProbeLabel S T s) (FineProbeLabel S T s) ℂ))))) := by
    rw [cross, eq, ← inverse]
  rw [← crossEq] at nat
  have exactEdge a b : X.presentation.block a b ^ (X.mirror.period - 1) =
      X.conj (X.presentation.block a b) :=
    X.presentation.field.complexEmbedding.injective ((X.edge a b).trans (X.keep _).symm)
  have exact_left j a : X.presentation.leftFields.get (X.mirror.leftLabel j) a =
      X.conj (X.presentation.leftFields.get j a) :=
    X.presentation.field.complexEmbedding.injective ((X.left j a).trans (X.keep _).symm)
  have exact_right j b : X.presentation.rightFields.get (X.mirror.rightLabel j) b =
      X.conj (X.presentation.rightFields.get j b) :=
    X.presentation.field.complexEmbedding.injective ((X.right j b).trans (X.keep _).symm)
  exact L.exchange_copy_invariant X.mirror X.conj exactEdge exact_left exact_right X.keep
    (fun _ => X.finite _) (d.cross_self s).1 (d.cross_self s).2 nat

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
