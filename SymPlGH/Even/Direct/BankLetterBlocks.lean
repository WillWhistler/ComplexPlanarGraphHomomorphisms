module

public import SymPlGH.Even.Direct.Table.TableProductsR

/-!
# The blocks of a bank letter in its matrix coordinates

See Section 14 (the own passage of a current, `R_(zx)(a', a) = q conj(M_(a')(x, z)) M_a(x, z)`;
the opposite passage of a current is the restriction of the cable of the crossing through `End(A_s)`) and
Theorem 14.1. The coordinate `a` of the letter of a
current `M` of the bank of the shore `s` is a matrix `M_a` on the colours of `A_s`: its entry at `(u, v)` is the
coordinate of the letter at the physical colouring of the pair `(u, v)`. In these matrix coordinates the own
blocks of the letter are the rank-one blocks of Section 14 and the opposite blocks of a current of `Bank_L` are the
compressed cable `X ↦ Σ_l s_(l y) X s_(l c)` of the crossing at the source one.

* `coord_comparison`: the chart read through the comparison of the coordinates is the matrix coordinate.
* `EvenTableLetters.chartCoordL`, `chartCoordR`, `bankOwnBlockL`, `bankOwnBlockR`: the own blocks.
* `EvenTableLetters.bankOppositeBlockL`, `bankOppositeBlockR`: the opposite blocks (the mirror with the inverse
  crossing).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  FieldReaderCycle
open scoped BigOperators Matrix Kronecker

/-- **The chart read through the comparison of the coordinates** (Theorem 14.1): for a chart `K Jc` (`K`
isometric) and coordinates `J` with the same range, `Jc (Jᴴ K Jc)ᴴ = Kᴴ J`. -/
theorem coord_comparison {Bw I S A : Type} [Fintype Bw] [Fintype I] [Fintype S] [Fintype A] [DecidableEq I]
    [DecidableEq S]
    (K : Matrix Bw I ℂ) (hK : Kᴴ * K = 1) (Jc : Matrix I A ℂ) (J : Matrix Bw S ℂ) (hJ : Jᴴ * J = 1)
    (range : J * Jᴴ = (K * Jc) * (K * Jc)ᴴ) : Jc * (Jᴴ * (K * Jc))ᴴ = Kᴴ * J :=
  calc Jc * (Jᴴ * (K * Jc))ᴴ = Jc * ((K * Jc)ᴴ * J) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (Kᴴ * K) * Jc * ((K * Jc)ᴴ * J) := by rw [hK, Matrix.one_mul]
    _ = Kᴴ * ((K * Jc) * (K * Jc)ᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = Kᴴ * (J * Jᴴ * J) := by rw [range]
    _ = Kᴴ * J := by rw [Matrix.mul_assoc J, hJ, Matrix.mul_one]

/-- **The product of a renumbered comparison with a rank-one block** : with `T(a, g) = B(f a, g)`, the entry
`(a', a)` of `T (c vvᴴ) Tᴴ`, `v = conj (Jc(p, ·))`, is `c conj((Jc Bᴴ)(p, f a')) (Jc Bᴴ)(p, f a)`. -/
theorem rankOne_transport {X S P : Type} [Fintype X] [Fintype S] {d : ℕ} (B : Matrix S X ℂ) (f : Fin d → S)
    (Jc : Matrix P X ℂ) (p : P) (c : ℂ) (a' a : Fin d) :
    ((Matrix.of fun (b : Fin d) g => B (f b) g) *
        (c • Matrix.vecMulVec (fun g => star (Jc p g)) (star fun g => star (Jc p g))) *
        (Matrix.of fun (b : Fin d) g => B (f b) g)ᴴ) a' a =
      c * star ((Jc * Bᴴ) p (f a')) * (Jc * Bᴴ) p (f a) := by
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, star_star, smul_eq_mul, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun g' _ => ?_
  ring

/-- **A compressed block through a renumbered comparison** : with `T(a, g) = B(f a, g)`, the entry `(a', a)` of
`T (Jcᴴ Mb Jc) Tᴴ` is `Σ_(p p') conj((Jc Bᴴ)(p, f a')) Mb(p, p') (Jc Bᴴ)(p', f a)`. -/
theorem compressed_transport {X S P : Type} [Fintype X] [Fintype S] [Fintype P] {d : ℕ} (B : Matrix S X ℂ)
    (f : Fin d → S) (Jc : Matrix P X ℂ) (Mb : Matrix P P ℂ) (a' a : Fin d) :
    ((Matrix.of fun (b : Fin d) g => B (f b) g) * (Jcᴴ * Mb * Jc) * (Matrix.of fun (b : Fin d) g => B (f b) g)ᴴ) a' a =
      ∑ p, ∑ p', star ((Jc * Bᴴ) p (f a')) * Mb p p' * (Jc * Bᴴ) p' (f a) := by
  set Tm := Matrix.of fun (b : Fin d) g => B (f b) g
  have e : Tm * (Jcᴴ * Mb * Jc) * Tmᴴ = (Jc * Tmᴴ)ᴴ * Mb * (Jc * Tmᴴ) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have col : ∀ p (b : Fin d), (Jc * Tmᴴ) p b = (Jc * Bᴴ) p (f b) := by
    intro p b
    simp only [Tm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [e, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, col]
  exact Finset.sum_comm

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableLetters

variable (E : EvenTableLetters D DL DR C)

/-- The chart of a current of `Bank_L` read through the comparison of the coordinates is the matrix
coordinate (Theorem 14.1). -/
theorem chartCoordL (M : TableBank DL DR false) :
    L.carriedAtomProbeChart (show DL.Label from M).selected.representative DL.root * (E.bankBL M)ᴴ =
      (physicalPinChart (physicalChannelNumbering (bankShoreColour q false)))ᴴ * E.bankJL M := by
  have range := E.range (bankKey DL DR false M)
  have iso := E.iso (bankKey DL DR false M)
  change E.bankJL M * (E.bankJL M)ᴴ = (DL.labelPacketCut M).chart * (DL.labelPacketCut M).chartᴴ at range
  rw [DL.labelPacketCut_chart M] at range
  unfold bankBL
  rw [DL.labelPacketCut_chart M]
  exact coord_comparison _ (physicalPinChart_isometry _) _ _ iso range

/-- **The own blocks of the letter of a current of `Bank_L`** (Section 14): in the matrix coordinates `M_a` of the
letter, `h_(z x)(a', a) = q conj(M_(a')(x, z)) M_a(x, z)`. -/
theorem bankOwnBlockL (M : TableBank DL DR false) (z x a' a : ℕ) (hz : z < q) (hx : x < q)
    (ha' : a' < E.dim (E.bankN false M)) (ha : a < E.dim (E.bankN false M)) :
    E.pass false (E.bankN false M, false) z x a' a =
      (q : E.K.K) * star (E.embed (E.bankN false M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (⟨x, hx⟩, ⟨z, hz⟩)))) *
        E.embed (E.bankN false M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (⟨x, hx⟩, ⟨z, hz⟩))) := by
  apply E.K.complexEmbedding_injective
  have hT := congrFun (congrFun ((E.bankOwnTransportL M).block ⟨z, hz⟩ ⟨x, hx⟩) ⟨a', ha'⟩) ⟨a, ha⟩
  change E.K.complexEmbedding (E.pass false (E.bankN false M, false) z x a' a) = _ at hT
  rw [hT, (bankPacketL (C := C) M).ownRead, checkerboardCurrentOppositePassage_block]
  rw [show E.bankTL M = Matrix.of fun (b : Fin (E.dim (E.bankN false M))) g =>
    E.bankBL M ((E.eX (bankKey DL DR false M)).symm (Fin.cast (E.dim_index (bankKey DL DR false M)) b)) g from rfl]
  rw [rankOne_transport, E.chartCoordL M]
  simp only [map_mul, map_natCast, E.star_emb]
  have e1 := E.embed_read (bankKey DL DR false M) (Fin.cast (E.dim_index (bankKey DL DR false M)) ⟨a', ha'⟩)
    (physicalChannelNumbering (bankShoreColour q false) (⟨x, hx⟩, ⟨z, hz⟩))
  have e2 := E.embed_read (bankKey DL DR false M) (Fin.cast (E.dim_index (bankKey DL DR false M)) ⟨a, ha⟩)
    (physicalChannelNumbering (bankShoreColour q false) (⟨x, hx⟩, ⟨z, hz⟩))
  simp only [Fin.val_cast] at e1 e2
  erw [e1, e2, pinChart_conjTranspose_mul, pinChart_conjTranspose_mul]
  have hs : star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) =
      (q : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  rw [hs]

/-- The chart of a current of `Bank_R` read through the comparison of the coordinates is the matrix
coordinate (Theorem 14.1). -/
theorem chartCoordR (M : TableBank DL DR true) :
    T.carriedAtomProbeChart (show DR.Label from M).selected.representative DR.root * (E.bankBR M)ᴴ =
      (physicalPinChart (physicalChannelNumbering (bankShoreColour q true)))ᴴ * E.bankJR M := by
  have range := E.range (bankKey DL DR true M)
  have iso := E.iso (bankKey DL DR true M)
  change E.bankJR M * (E.bankJR M)ᴴ = (DR.labelPacketCut M).chart * (DR.labelPacketCut M).chartᴴ at range
  rw [DR.labelPacketCut_chart M] at range
  unfold bankBR
  rw [DR.labelPacketCut_chart M]
  exact coord_comparison _ (physicalPinChart_isometry _) _ _ iso range

/-- **The own blocks of the letter of a current of `Bank_R`** (Section 14): in the matrix coordinates `M_a` of the
letter, `h_(z x)(a', a) = q conj(M_(a')(x, z)) M_a(x, z)`. -/
theorem bankOwnBlockR (M : TableBank DL DR true) (z x a' a : ℕ) (hz : z < q) (hx : x < q)
    (ha' : a' < E.dim (E.bankN true M)) (ha : a < E.dim (E.bankN true M)) :
    E.pass true (E.bankN true M, false) z x a' a =
      (q : E.K.K) * star (E.embed (E.bankN true M) a'
          (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (⟨x, hx⟩, ⟨z, hz⟩)))) *
        E.embed (E.bankN true M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (⟨x, hx⟩, ⟨z, hz⟩))) := by
  apply E.K.complexEmbedding_injective
  have hT := congrFun (congrFun ((E.bankOwnTransportR M).block ⟨z, hz⟩ ⟨x, hx⟩) ⟨a', ha'⟩) ⟨a, ha⟩
  change E.K.complexEmbedding (E.pass true (E.bankN true M, false) z x a' a) = _ at hT
  rw [hT, (bankPacketR (C := C) M).ownRead, checkerboardCurrentOppositePassage_block]
  rw [show E.bankTR M = Matrix.of fun (b : Fin (E.dim (E.bankN true M))) g =>
    E.bankBR M ((E.eX (bankKey DL DR true M)).symm (Fin.cast (E.dim_index (bankKey DL DR true M)) b)) g from rfl]
  rw [rankOne_transport, E.chartCoordR M]
  simp only [map_mul, map_natCast, E.star_emb]
  have e1 := E.embed_read (bankKey DL DR true M) (Fin.cast (E.dim_index (bankKey DL DR true M)) ⟨a', ha'⟩)
    (physicalChannelNumbering (bankShoreColour q true) (⟨x, hx⟩, ⟨z, hz⟩))
  have e2 := E.embed_read (bankKey DL DR true M) (Fin.cast (E.dim_index (bankKey DL DR true M)) ⟨a, ha⟩)
    (physicalChannelNumbering (bankShoreColour q true) (⟨x, hx⟩, ⟨z, hz⟩))
  simp only [Fin.val_cast] at e1 e2
  erw [e1, e2, pinChart_conjTranspose_mul, pinChart_conjTranspose_mul]
  have hs : star ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) * ((Real.sqrt (Fintype.card (Fin q) : ℝ) : ℂ)) =
      (q : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  rw [hs]

/-- **The opposite blocks of the letter of a current of `Bank_L`** (Section 14 at the source one): in the matrix
coordinates `M_a` of the letter, the block from `y` to `c` of the passage of `A_R` is the compressed cable of the
crossing, `h_(c y)(a', a) = ⟨M_(a'), Σ_l s_(l y) M_a s_(l c)⟩`, `s_(l y)(f, x) = s_1(f, l; y, x)`. -/
theorem bankOppositeBlockL (M : TableBank DL DR false) (c y a' a : ℕ) (hc : c < q) (hy : y < q)
    (ha' : a' < E.dim (E.bankN false M)) (ha : a < E.dim (E.bankN false M)) :
    E.pass true (E.bankN false M, false) c y a' a =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.embed (E.bankN false M) a' (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u, v)))) *
          ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
            unitCrossing D E.ι 1 u.val l.val y u'.val *
              E.embed (E.bankN false M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q false) (u', v'))) *
              unitCrossing D E.ι 1 v'.val l.val c v.val := by
  apply E.K.complexEmbedding_injective
  have hT := congrFun (congrFun ((E.bank_opp_transport_l M).block ⟨c, hc⟩ ⟨y, hy⟩) ⟨a', ha'⟩) ⟨a, ha⟩
  change E.K.complexEmbedding (E.pass true (E.bankN false M, false) c y a' a) = _ at hT
  rw [hT, (bankPacketL (C := C) M).oppositeRead, restrictProbePassage_block]
  rw [show E.bankTL M = Matrix.of fun (b : Fin (E.dim (E.bankN false M))) g =>
    E.bankBL M ((E.eX (bankKey DL DR false M)).symm (Fin.cast (E.dim_index (bankKey DL DR false M)) b)) g from rfl]
  rw [compressed_transport, E.chartCoordL M, Fintype.sum_prod_type]
  simp only [map_sum, map_mul, E.star_emb]
  refine Finset.sum_congr rfl fun (u : Fin q) _ => Finset.sum_congr rfl fun (v : Fin q) _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have e1 := E.embed_read (bankKey DL DR false M) (Fin.cast (E.dim_index (bankKey DL DR false M)) ⟨a', ha'⟩)
    (physicalChannelNumbering (bankShoreColour q false) (u, v))
  simp only [Fin.val_cast] at e1
  erw [e1, pinChart_conjTranspose_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (u' : Fin q) _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (v' : Fin q) _ => ?_
  have e2 := E.embed_read (bankKey DL DR false M) (Fin.cast (E.dim_index (bankKey DL DR false M)) ⟨a, ha⟩)
    (physicalChannelNumbering (bankShoreColour q false) (u', v'))
  simp only [Fin.val_cast] at e2
  erw [e2, pinChart_conjTranspose_mul]
  rw [passageBlock, mixedProbePassage_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (l : Fin q) _ => ?_
  have s1 := unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large) u l ⟨y, hy⟩ u'
  have s2 := unitCrossing_map D DL DR C E.ι E.star_emb E.ι_emb (nativeSourceOne C.large) v' l ⟨c, hc⟩ v
  simp only at s1 s2
  erw [s1, s2]
  simp only [passageBlock]
  ring


/-- **The opposite blocks of the letter of a current of `Bank_R`** (Section 14, the mirror at the source
one): in the matrix coordinates `M_a` of the letter, the block from `y` to `c` of the passage of `A_L` is the
compressed cable of the inverse crossing, `h_(c y)(a', a) = ⟨M_(a'), Σ_l t_(l y) M_a t_(l c)⟩`,
`t_(l y)(f, x) = conj s_1(y, x; f, l)`. -/
theorem bankOppositeBlockR (M : TableBank DL DR true) (c y a' a : ℕ) (hc : c < q) (hy : y < q)
    (ha' : a' < E.dim (E.bankN true M)) (ha : a < E.dim (E.bankN true M)) :
    E.pass false (E.bankN true M, false) c y a' a =
      ∑ u : Fin q, ∑ v : Fin q,
        star (E.embed (E.bankN true M) a' (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u, v)))) *
          ∑ l : Fin q, ∑ u' : Fin q, ∑ v' : Fin q,
            star (unitCrossing D E.ι 1 y u'.val u.val l.val) *
              E.embed (E.bankN true M) a (List.ofFn (physicalChannelNumbering (bankShoreColour q true) (u', v'))) *
              star (unitCrossing D E.ι 1 c v.val v'.val l.val) := by
  apply E.K.complexEmbedding_injective
  have hT := congrFun (congrFun ((E.bank_opp_transport_r M).block ⟨c, hc⟩ ⟨y, hy⟩) ⟨a', ha'⟩) ⟨a, ha⟩
  change E.K.complexEmbedding (E.pass false (E.bankN true M, false) c y a' a) = _ at hT
  rw [hT, (bankPacketR (C := C) M).oppositeRead, restrictProbePassage_block]
  rw [show E.bankTR M = Matrix.of fun (b : Fin (E.dim (E.bankN true M))) g =>
    E.bankBR M ((E.eX (bankKey DL DR true M)).symm (Fin.cast (E.dim_index (bankKey DL DR true M)) b)) g from rfl]
  rw [compressed_transport, E.chartCoordR M, Fintype.sum_prod_type]
  simp only [map_sum, map_mul, E.star_emb]
  refine Finset.sum_congr rfl fun (u : Fin q) _ => Finset.sum_congr rfl fun (v : Fin q) _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have e1 := E.embed_read (bankKey DL DR true M) (Fin.cast (E.dim_index (bankKey DL DR true M)) ⟨a', ha'⟩)
    (physicalChannelNumbering (bankShoreColour q true) (u, v))
  simp only [Fin.val_cast] at e1
  erw [e1, pinChart_conjTranspose_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (u' : Fin q) _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun (v' : Fin q) _ => ?_
  have e2 := E.embed_read (bankKey DL DR true M) (Fin.cast (E.dim_index (bankKey DL DR true M)) ⟨a, ha⟩)
    (physicalChannelNumbering (bankShoreColour q true) (u', v'))
  simp only [Fin.val_cast] at e2
  erw [e2, pinChart_conjTranspose_mul]
  rw [passageBlock, mixedProbePassage_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun (l : Fin q) _ => ?_
  have s1 := E.mirrorCrossing_map u l ⟨y, hy⟩ u'
  have s2 := E.mirrorCrossing_map v' l ⟨c, hc⟩ v
  rw [E.star_emb] at s1 s2
  simp only at s1 s2
  erw [s1, s2]
  simp only [passageBlock]
  ring


end EvenTableLetters

end SymPlGH.Record.Direct
