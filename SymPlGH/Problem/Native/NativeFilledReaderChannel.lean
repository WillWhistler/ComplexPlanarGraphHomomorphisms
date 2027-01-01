module

public import SymPlGH.Core.Native.NativeFilledReaderGram
public import SymPlGH.Problem.Marked.MarkedFilledReaderCut
public import SymPlGH.Problem.Marked.MarkedNativeFactorGram
public import SymPlGH.Problem.NativeField.NativeFieldExpectation

/-!
# The anchored channel of one marked filled passage

Turn the actual filled rectangle to the original matrix ports,
sew it to its true adjoint, and divide by the squared state norm.
The field multiplier is read from that same sewn table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Kronecker ComplexOrder

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I X Y : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype X] [DecidableEq X] [Fintype Y]
  {side : Bool} {word : Fin n → Bool}

local notation "Colour" => Fin l ⊕ Fin r

/-- The original physical map after inserting the filled state
at one port of the whole passage. -/
abbrev filledReaderResponse (pass : Matrix (X × I) (I × X) ℂ) (ψ : X → ℂ) :
    Matrix (X × I) I ℂ :=
  fun p x => filledReaderKraus pass ψ p.1 p.2 x

omit [Nonempty I] [DecidableEq X] [Fintype Y] in
private theorem filledReaderResponse_chart
    (pass : Matrix (X × I) (I × X) ℂ) (ψ : X → ℂ)
    (J : Matrix Y X ℂ) (t : Y) (z x : I) :
    ((J ⊗ₖ (1 : Matrix I I ℂ)) * filledReaderResponse pass ψ) (t,z) x =
      (filledReaderFactor pass ψ * (J.map (starRingEnd ℂ))ᴴ) (x,z) t := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Matrix.conjTranspose_apply,Matrix.map_apply,starRingEnd_apply,star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A placed filled passage gives the two normalized anchored
channels on its neutral host. Reversing the auxiliary ports negates
their currents, and the Gram sews them with the exact opposite cut. -/
theorem nativeChannels_of_markedFilledResponseWithCurrents
    (colour : I ↪ Colour) (aux : Y ↪ (Fin n → Colour))
    (complete : ∀ a, (∀ i, shoreSide (a i) = word i) → a ∈ Set.range aux)
    (embed : P.field.K →+* ℂ) (mirror : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (compatible : ∀ z, embed (conj z) = star (embed z))
    (edge : ∀ x y, embed (P.block x y ^ (mirror.period - 1)) = star (embed (P.block x y)))
    (left : ∀ m x, embed (P.leftFields.get (mirror.leftLabel m) x) = star (embed (P.leftFields.get m x)))
    (right : ∀ m z, embed (P.rightFields.get (mirror.rightLabel m) z) = star (embed (P.rightFields.get m z)))
    {currents : Fin (n + 1) → R.PortCurrent}
    (G : MarkedRectangularOperator R (fun _ : Fin 1 => side) (Fin.snoc word side) 0 currents)
    (host : currents (Fin.last n) = 0)
    {pass : Matrix (X × I) (I × X) ℂ} (blocks : CheckerboardBlockProjections pass)
    (ψ : X → ℂ) (ψLive : ψ ≠ 0) (J : Matrix Y X ℂ) (iso : Jᴴ * J = 1)
    (s : P.field.Kˣ)
    (read : (G.table.submatrix (fun p : Y × I => Fin.snoc (aux p.1) (colour p.2))
        (fun x : I => (fun _ : Fin 1 => colour x))).map embed =
      embed (s : P.field.K) • ((J ⊗ₖ (1 : Matrix I I ℂ)) * filledReaderResponse pass ψ)) :
    let F := filledReaderFactor pass ψ
    let T := (star ψ ⬝ᵥ ψ)⁻¹ • adjacentChoiOperator (F * Fᴴ)
    NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed T ∧
    NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed Tᴴ := by
  intro F T
  let K := J.map (starRingEnd ℂ)
  let reader := G.filledReaderCutWithCurrents (fun j => -currents j.castSucc)
    (fun _ => (neg_neg _).symm) host
  have kIso : Kᴴ * K = 1 := by
    have same := congrArg (fun M : Matrix X X ℂ => M.map (starRingEnd ℂ)) iso
    rwa [Matrix.map_mul,Matrix.conjTranspose_map (starRingEnd ℂ) (fun _ => rfl),
      Matrix.map_one _ (map_zero _) (map_one _)] at same
  have factor :
      (reader.table.submatrix (physicalChannelNumbering colour) aux).map embed =
        embed (s : P.field.K) • (F * Kᴴ) := by
    ext ⟨x,z⟩ t
    change embed (reader.table ![colour x, colour z] (aux t)) =
      embed (s : P.field.K) * (F * Kᴴ) (x,z) t
    rw [show reader.table ![colour x,colour z] (aux t) = _ from
      G.table_filledReaderCutWithCurrents _ _ _ _ _ _]
    have atEntry := congrArg (fun M : Matrix (Y × I) I ℂ => M (t,z) x) read
    exact atEntry.trans (congrArg (embed (s : P.field.K) * ·) (filledReaderResponse_chart pass ψ J t z x))
  obtain ⟨c,unitMass,normalization⟩ := exists_filledReaderGramNormalization (pass := pass) ψ ψLive
  change T = normalizedGramChannel (filledReaderFactor pass (c • ψ)) 1 at normalization
  have anchors := filledReaderGram_anchors blocks (c • ψ) unitMass
  rw [← normalization] at anchors
  have mass_live : star ψ ⬝ᵥ ψ ≠ 0 := fun zero => ψLive (dotProduct_star_self_eq_zero.mp zero)
  have placed := reader.exists_nativeFactorChannelPlacement colour aux embed mirror
    complete edge left right F K (s : P.field.K) s.ne_zero mass_live kIso factor anchors.1
  let H : NativeAnchoredChannel R (neutralChannelWord side) (physicalChannelNumbering colour) embed T :=
    ⟨placed,⟨X,inferInstance,filledReaderFactor pass (c • ψ),1,Nat.one_pos,normalization⟩,
      anchors.1,anchors.2.1,anchors.2.2.1⟩
  exact ⟨H,H.mate mirror conj compatible edge left right⟩

end SymPlGH.TwoSorted
