module

public import SymPlGH.Core.GradedCarryReaderSupport
public import SymPlGH.Core.Checkerboard.CheckerboardClassReaderLaws
public import SymPlGH.Core.PoweredSelfRatioAnchor
public import SymPlGH.Problem.Native.NativeGradedRightCarryReader
public import SymPlGH.Problem.Marked.MarkedChargedRightRangeMarginal

/-!
# The original neutral class range passes the charged carry

The genuine inverse and the charged right trace supply the
physical finite-ray marginal. The matched class columns identify
the transported projection with the original neutral projection.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeCarryChart

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I J C : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C] {colour : I ↪ (Fin l ⊕ Fin r)} {embed : P.field.K →+* ℂ}
  {d : R.PortCurrent} (T : NativeCarryChart true R colour embed d J C)

local notation "site" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append site site
local notation "p[" z "]" => (fun _ : Fin 1 => z)
local notation "H" => physicalPinChart (singleHostNumbering colour)
local notation "W" => (H * T.carryChart)

/-- The original matched own passage preserves the original
neutral class projection on its base strand. -/
theorem rightClassReader_laws_of_frt
    (A : Matrix (J × I) (I × J) ℂ) (laws : CheckerboardBlockProjections A)
    (matched : ∀ y, A *ᵥ Pi.single (y,T.fine y) 1 = Pi.single (T.fine y,y) 1)
    (G : MarkedRectangularOperator R two two (Fin.append p[0] p[d]) (Fin.append p[d] p[0]))
    (s : P.field.K) (sLive : s ≠ 0)
    (read : G.table.map embed = embed s • (orderedProductChart W H * A * (orderedProductChart H W)ᴴ))
    (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m x, embed (P.rightFields.get (mirror.rightLabel m) x) = star (embed (P.rightFields.get m x)))
    (complete : ∀ x, shoreSide x = true → x ∈ Set.range colour)
    (finite : (ResidueBoundaryGadget.rays R (operatorContour site site)).Finite) :
    let V := T.neutralChart
    let Q := V * Vᴴ
    let B := rightCarryClassPassage V A
    A * (Q ⊗ₖ (1 : Matrix J J ℂ)) = ((1 : Matrix J J ℂ) ⊗ₖ Q) * A ∧
    CheckerboardBlockProjections B ∧
    (∀ j, B *ᵥ Pi.single (j,j) 1 = Pi.single (j,j) 1) ∧
    (T.placedClassPassage G mirror).table.map embed = embed (T.classPassageScale conj s) •
      (orderedProductChart W (H*V) * B * (orderedProductChart (H*V) W)ᴴ) := by
  intro V Q B
  let _ : Nonempty J := ‹Nonempty I›.map T.fine
  let η : I → ℂ := fun _ => 1
  let α := (balancedCopyScale T.fineWidth)⁻¹
  have αLive : α ≠ 0 := inv_ne_zero (balancedCopyScale_ne_zero _ T.finePositive)
  have vIso : Vᴴ * V = 1 := T.neutralChart_isometry
  have prep : V *ᵥ (fun _ => 1) = α • η :=
    phasedClassChart_neutral_uniform T.fine T.fineWidth
  have anchored' : Q *ᵥ (V *ᵥ (fun _ => 1)) = V *ᵥ (fun _ => 1) := by
    change (V * Vᴴ) *ᵥ (V *ᵥ (fun _ => 1)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,vIso,Matrix.mul_one]
  rw [prep,Matrix.mulVec_smul] at anchored'
  have anchored : Q *ᵥ η = η :=
    (smul_right_injective (M := I → ℂ) αLive) anchored'
  have ηLive : η ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.choice ‹Nonempty I›))
  have hIso := physicalPinChart_isometry (singleHostNumbering colour)
  have wIso := physicalChart_isometry (colour := colour) T.carryChart T.carryChart_isometry
  have back : (G.adjoint mirror).table.map embed = embed (conj s) •
      (orderedProductChart H W * Aᴴ * (orderedProductChart W H)ᴴ) := by
    rw [G.table_map_adjoint mirror embed edge left right, read, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ← compatible,Matrix.mul_assoc]
  have qRead : T.fineProj.table.map embed = embed T.fineScale • (H * Q * Hᴴ) := by
    change _ = embed T.fineScale • (H * (V * Vᴴ) * Hᴴ)
    rw [T.fineRead,Matrix.conjTranspose_mul]
    simp only [V,Matrix.mul_assoc]
  let w := T.carryIdentityScale conj
  have wRead := T.placedCarryIdentity_table mirror conj compatible edge left right complete
  have wLive := T.carryIdentityScale_ne_zero conj
  obtain ⟨marginal,bRead⟩ := exists_placedChargedRightRangeMarginal H W hIso wIso Q Aᴴ
    T.fineProj (T.placedCarryIdentity mirror) (G.adjoint mirror) mirror embed conj compatible
    edge left right T.fineScale w (conj s) qRead wRead back
  let payment := (conj s) * ((w * T.fineScale) * conj (conj s)) * (Fintype.card J : P.field.K)
  have cardLive : (Fintype.card J : P.field.K) ≠ 0 :=
    (map_ne_zero embed).mp (by rw [map_natCast]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have scaleLive : payment ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero conj).mpr sLive)
      (mul_ne_zero (mul_ne_zero wLive T.fineLive) ((map_ne_zero conj).mpr ((map_ne_zero conj).mpr sLive)))) cardLive
  have power := marginal.finite_serialPowerRays_of_supportedRead embed H hIso (anchoredProjectionMarginal Aᴴ Q)
    (embed payment) ((map_ne_zero embed).mpr scaleLive) bRead finite
  have support := rightCarryClassProjection_commutes_of_finiteMarginal A laws V vIso T.fine
    (by intro x j off; simp [V,phasedClassChart,off]) matched ηLive anchored power
  have onto (j : J) : ∃ x, T.fine x = j := by
    obtain ⟨x,mark⟩ := Finset.card_pos.mp ((T.fineCount j).symm ▸ T.finePositive)
    exact ⟨x,(Finset.mem_filter.mp mark).2⟩
  exact ⟨support,rightCarryClassPassage_blocks A laws T.fine onto _ T.finePositive T.fineCount support,
    T.classPassage_at_matched A matched,
    T.placedClassPassage_table G mirror conj compatible edge left right complete A s read⟩

end SymPlGH.TwoSorted.NativeCarryChart
