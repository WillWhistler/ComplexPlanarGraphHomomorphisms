module

public import SymPlGH.Decision.Spaces.Pair.CornerSumAlphabet
public import SymPlGH.Decision.Bounded.PairSym
public import SymPlGH.Decision.Bounded.PairSumInts

/-!
# Sizes of the alphabet of a sum of corners (Theorem 43.9)

See Section 44. For a realization `G` of the symmetric ranges of
the sum of a separated family of corners, the flattened letters and restricted remainders of each corner have the sizes
of Theorem 43.9 from the sizes of the restricted words and restricted central letters of that corner
(`card_flatS_letter_le`, `card_flatS_remO_le`, `card_flatS_dualRemO_le`), as for one corner
(`card_flat_letter_true_le` …), since the flattening into the sum keeps tensor products, isomorphisms, isometries and
orthogonal sums (`flatSM`, `flatSOrthDecomp`) and the flattened unit of a corner lies isometrically in the unit
(`card_flatS_unit_le`). An orthogonal sum over the corners has at most the sum of the sizes of its summands
(`card_cornerSumObj_le`), so the letters and remainders of a sum of at most `k` corners have the
sizes of Theorem 43.9 at
the integers `sumInts` (`card_sumLetter_le`, `card_sumRem_le`, `card_sumDualRem_le`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Bounded

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))] (hsep : CornerSep o)

/-! ### The flattening into the sum keeps the structure -/

section Flat

variable (κ : ι)

/-- **The flattening of an arrow of ranges of the corner of `o_κ` into the symmetric ranges of the sum.** -/
def flatSM {Y Y' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : Y ⟶ Y') :
    flatS o hsep κ Y ⟶ flatS o hsep κ Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f.hom.f.hom,
    ObjectProperty.hom_ext _ (congrArg (fun g => g.hom) f.hom.comm)⟩

/-- Flattening at a sum preserves composition. -/
theorem flatSM_comp {Y Y' Y'' : TargetRanges (Corner.dagger (d := d) (o := o κ))} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    flatSM hsep κ (f ≫ g) = flatSM hsep κ f ≫ flatSM hsep κ g := rfl

/-- Flattening at a sum preserves identities. -/
theorem flatSM_id (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) :
    flatSM hsep κ (𝟙 Y) = 𝟙 (flatS o hsep κ Y) := rfl

/-- The flattening of an isomorphism. -/
def flatSIso {X Y : TargetRanges (Corner.dagger (d := d) (o := o κ))} (e : X ≅ Y) :
    flatS o hsep κ X ≅ flatS o hsep κ Y where
  hom := flatSM hsep κ e.hom
  inv := flatSM hsep κ e.inv
  hom_inv_id := by rw [← flatSM_comp, e.hom_inv_id, flatSM_id]
  inv_hom_id := by rw [← flatSM_comp, e.inv_hom_id, flatSM_id]

/-- A corner isomorphism as an isomorphism of symmetric ranges of the sum. -/
def cornerSIso {X Y : Corner d (o κ)} (e : X ≅ Y) : cornerS o hsep κ X ≅ cornerS o hsep κ Y where
  hom := ObjectProperty.homMk e.hom.hom
  inv := ObjectProperty.homMk e.inv.hom
  hom_inv_id := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) e.hom_inv_id)
  inv_hom_id := ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) e.inv_hom_id)

/-- **The flattening of an orthogonal decomposition of a range of the corner of `o_κ` into the sum.** -/
def flatSOrthDecomp {X : TargetRanges (Corner.dagger (d := d) (o := o κ))} {n : ℕ}
    {A : Fin n → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) X n A) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))) (flatS o hsep κ X) n
      (fun j => flatS o hsep κ (A j)) :=
  OrthDecomp.symUnretag (symRange_retag hsep κ) (X := flatS o hsep κ X) (A := fun j => flatS o hsep κ (A j))
    (flatOrthDecomp (o κ) O)

/-- **The inclusion of the flattened unit of the corner of `o_κ` into the unit of the sum.** -/
def flatSUnitι :
    flatS o hsep κ (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))) ⟶
      𝟙_ (TargetRanges (symDagger d (oSum o))) :=
  symUnretagM (symRange_retag hsep κ) (Y := flatS o hsep κ (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))))
    (Y' := 𝟙_ _) (flatUnitι (o κ))

/-- The flat unit inclusion at a sum is an isometry. -/
theorem flatSUnitι_iso :
    flatSUnitι hsep κ ≫ (DaggerKaroubi.monoidalDagger (symDagger d (oSum o))).adjoint (flatSUnitι hsep κ) = 𝟙 _ := by
  apply symRetagM_injective (symRange_retag hsep κ)
  rw [symRetagM_comp, symRetagM_adjoint, symRetagM_id]
  exact (congrArg (flatUnitι (o κ) ≫ ·) flatUnitι_adjoint).trans flatUnitι_π

end Flat

/-! ### Sizes of the flattened alphabet of a corner -/

section Sizes

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F) (κ : ι)

/-- **The flattened unit of a corner** is realized within the reference. -/
theorem card_flatS_unit_le :
    Fintype.card (G.ranges.obj (flatS o hsep κ (𝟙_ (TargetRanges (Corner.dagger (d := d) (o := o κ)))))).bim.ι ≤
      F.k :=
  (card_le_of_isometry G.ranges (flatSUnitι hsep κ) (flatSUnitι_iso hsep κ)).trans (card_unit_ranges G).le

/-- **A flattened orthogonal sum** is realized within the sum of its flattened summands. -/
theorem card_flatS_orthDecomp {X : TargetRanges (Corner.dagger (d := d) (o := o κ))} {n : ℕ}
    {A : Fin n → TargetRanges (Corner.dagger (d := d) (o := o κ))}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o κ))) X n A) :
    Fintype.card (G.ranges.obj (flatS o hsep κ X)).bim.ι ≤
      ∑ j, Fintype.card (G.ranges.obj (flatS o hsep κ (A j))).bim.ι :=
  card_le_of_orthDecomp G.ranges (flatSOrthDecomp hsep κ O)

/-- The bimodule of the corner of a tensor has at most the product of the dimensions. -/
theorem card_cornerS_tensor_le (Y Y' : Corner d (o κ)) :
    Fintype.card (G.obj (cornerS o hsep κ (Y ⊗ Y'))).bim.ι ≤
      Fintype.card (G.obj (cornerS o hsep κ Y)).bim.ι * Fintype.card (G.obj (cornerS o hsep κ Y')).bim.ι :=
  card_tensor_obj_le G (cornerS o hsep κ Y) (cornerS o hsep κ Y')

/-- Isomorphic corner objects have bimodules of the same dimension. -/
theorem card_cornerS_iso {Y Y' : Corner d (o κ)} (e : Y ≅ Y') :
    Fintype.card (G.obj (cornerS o hsep κ Y)).bim.ι = Fintype.card (G.obj (cornerS o hsep κ Y')).bim.ι :=
  card_obj_eq G (cornerSIso hsep κ e)

/-- An isometry of corner objects does not increase the bimodule dimension. -/
theorem card_cornerS_isometry {Y Y' : Corner d (o κ)} (j : Y ⟶ Y')
    (hj : j ≫ (Corner.dagger (d := d) (o := o κ)).adjoint j = 𝟙 Y) :
    Fintype.card (G.obj (cornerS o hsep κ Y)).bim.ι ≤ Fintype.card (G.obj (cornerS o hsep κ Y')).bim.ι :=
  card_le_of_isometry G (ObjectProperty.homMk j.hom : cornerS o hsep κ Y ⟶ cornerS o hsep κ Y')
    (ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) hj))

/-- **Words of positive length of the corner** are realized with at most `c ^ |U|` coordinates. -/
theorem card_cornerS_real_le {L : Type} {D : L → Corner d (o κ)} {c : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (D a))).bim.ι ≤ c) (U : Word L) (hU : 0 < wlen U) :
    Fintype.card (G.obj (cornerS o hsep κ (real D U))).bim.ι ≤ c ^ wlen U :=
  real_le_pow_of (fun Y => Fintype.card (G.obj (cornerS o hsep κ Y)).bim.ι) (card_cornerS_tensor_le hsep G κ)
    (card_cornerS_iso hsep G κ) D c hc U hU

variable {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o κ)))

/-- If every letter corner realizes with at most `c` coordinates, every flattened summand realizes
    with at most `c * c` coordinates. -/
theorem card_flatS_summand_le {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c)
    (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.summand lt k))).bim.ι ≤ c * c := by
  change Fintype.card (G.ranges.obj
    (flatS o hsep κ (realizeObj U.Z (U.piece lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))))).bim.ι ≤ c * c
  refine (card_ranges_le G _).trans ?_
  rcases h : (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l)) (.letter (lt g))))).bim.ι ≤ c * c
    have := card_cornerS_real_le hsep G κ hc (.letter (lt g)) (by simp [Fibres.wlen])
    simp only [Fibres.wlen, pow_one] at this
    nlinarith
  · change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l))
      (.tensor (.letter (lt g)) (.letter (lt g')))))).bim.ι ≤ c * c
    have := card_cornerS_real_le hsep G κ hc (.tensor (.letter (lt g)) (.letter (lt g'))) (by simp [Fibres.wlen])
    simpa [Fibres.wlen, pow_two] using this

/-- **The size of a flattened letter `D` of a corner** (Theorem 43.9). -/
theorem card_flatS_letter_true_le {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.letter lt sums true))).bim.ι ≤
      (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (c * c) := by
  refine (card_flatS_orthDecomp hsep G κ (U.letterDecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum fun k _ => card_flatS_summand_le hsep G κ U lt hc1 hc k).trans ?_
  simp [Finset.sum_const, Fintype.card_sum, Fintype.card_prod]

/-- If every letter corner realizes with at most `c` coordinates, every flattened conjugate summand
    realizes with at most `c * c` coordinates. -/
theorem card_flatS_summandBar_le {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c)
    (k : Fin (Fintype.card (Γ ⊕ (Γ × Γ)))) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.summandBar lt k))).bim.ι ≤ c * c := by
  let _ := U.rigid
  have e := card_obj_eq G.ranges (flatSIso hsep κ
    (realizeIso (Y := (U.piece lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k))ᘁ)
      (rightDualIso (U.piecePair lt ((PairSetup.pieceEquiv (Γ := Γ)).symm k)).exactPairing inferInstance)))
  change Fintype.card (G.ranges.obj (flatS o hsep κ (realizeObj U.Z (U.piecePair lt _).dual))).bim.ι ≤ c * c
  rw [e]
  refine (card_ranges_le G _).trans ?_
  rcases (PairSetup.pieceEquiv (Γ := Γ)).symm k with g | ⟨g, g'⟩
  · change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l))
      (.letter (U.Q.conj (lt g)))))).bim.ι ≤ c * c
    have := card_cornerS_real_le hsep G κ hc (.letter (U.Q.conj (lt g))) (by simp [Fibres.wlen])
    simp only [Fibres.wlen, pow_one] at this
    nlinarith
  · change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l))
      (.tensor (.letter (U.Q.conj (lt g'))) (.letter (U.Q.conj (lt g))))))).bim.ι ≤ c * c
    have := card_cornerS_real_le hsep G κ hc (.tensor (.letter (U.Q.conj (lt g'))) (.letter (U.Q.conj (lt g))))
      (by simp [Fibres.wlen])
    simpa [Fibres.wlen, pow_two] using this

/-- **The size of a flattened letter `D̄` of a corner** (Theorem 43.9). -/
theorem card_flatS_letter_false_le {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.letter lt sums false))).bim.ι ≤
      (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (c * c) := by
  refine (card_flatS_orthDecomp hsep G κ (U.letterBarDecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum fun k _ => card_flatS_summandBar_le hsep G κ U lt hc1 hc k).trans ?_
  simp [Finset.sum_const, Fintype.card_sum, Fintype.card_prod]

/-- If every letter corner realizes with at most `c ≥ 1` coordinates, every flattened letter
    realizes with at most `(|Γ| + |Γ|^2) * c^2` coordinates. -/
theorem card_flatS_letter_le {c : ℕ} (hc1 : 1 ≤ c)
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) (b : Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.letter lt sums b))).bim.ι ≤
      (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * (c * c) := by
  cases b
  · exact card_flatS_letter_false_le hsep G κ U lt sums hc1 hc
  · exact card_flatS_letter_true_le hsep G κ U lt sums hc1 hc

/-- **The size of the flattened `L` of a corner.** -/
theorem card_flatS_L_le {c : ℕ} (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.Lobj lt sums))).bim.ι ≤ Fintype.card Γ * c := by
  refine (card_flatS_orthDecomp hsep G κ (U.Ldecomp lt sums)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => c) fun k _ => ?_).trans (by simp [Finset.sum_const])
  change Fintype.card (G.ranges.obj
    (flatS o hsep κ (realizeObj U.Z (U.negObj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))))).bim.ι ≤ c
  refine (card_ranges_le G _).trans ?_
  change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l)) (.letter (lt _))))).bim.ι ≤ c
  simpa [Fibres.wlen] using card_cornerS_real_le hsep G κ hc
    (.letter (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k))) (by simp [Fibres.wlen])

/-- **The size of a flattened power `L^ε` of a corner.** -/
theorem card_flatS_Lpow_le {c k : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) (hk : F.k ≤ k) (b : Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.Lpow lt sums b))).bim.ι ≤ max k (Fintype.card Γ * c) := by
  cases b
  · exact (card_flatS_unit_le hsep G κ).trans (hk.trans (le_max_left _ _))
  · exact (card_flatS_L_le hsep G κ U lt sums hc).trans (le_max_right _ _)

/-- **The flattened conjugate of a negative part** is realized within the conjugate letter. -/
theorem card_flatS_negPair_dual_le {c : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c)
    (k : Fin (Fintype.card Γ)) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.negPair lt k).dual)).bim.ι ≤ c := by
  let _ := U.rigid
  change Fintype.card (G.ranges.obj (flatS o hsep κ (realizeObj U.Z (U.negObj (lt _))ᘁ))).bim.ι ≤ c
  refine (card_ranges_le G _).trans ?_
  change Fintype.card (G.obj (cornerS o hsep κ (real (fun l => cmp (o κ) (Zl l))
    (.letter (U.Q.conj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k))))))).bim.ι ≤ c
  simpa [Fibres.wlen] using card_cornerS_real_le hsep G κ hc
    (.letter (U.Q.conj (lt ((PairSetup.letterEquiv (Γ := Γ)).symm k)))) (by simp [Fibres.wlen])

/-- **The size of the flattened conjugate of `L^ε` of a corner.** -/
theorem card_flatS_Lpair_dual_le {c k : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c) (hk : F.k ≤ k) (b : Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.Lpair lt sums b).dual)).bim.ι ≤ max k (Fintype.card Γ * c) := by
  cases b
  · exact (card_flatS_unit_le hsep G κ).trans (hk.trans (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    refine (card_flatS_orthDecomp hsep G κ (U.exists_Lbar lt sums).choose_spec.some).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => c) fun j _ => card_flatS_negPair_dual_le hsep G κ U lt hc j).trans ?_
    simp [Finset.sum_const]

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p)) {q k : ℕ}
  (hw : ∀ w : List Γ, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤ q ^ w.length * k)

include hw in
/-- **The size of the flattened dual of a restricted chain word of a corner**: it lies isometrically in the restricted
reversed word. -/
theorem card_flatS_cwordPair_dual_le (w : List Γ) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (PairSetup.cwordPair (o κ) Pc selfDual w).dual)).bim.ι ≤
      q ^ w.length * k := by
  obtain ⟨f, hf⟩ := PairSetup.exists_listPairT_dual Pc selfDual w
  refine (card_ranges_le G _).trans ((card_cornerS_isometry hsep G κ (cmpMap (o κ) f) (cmpMap_isometry hf)).trans ?_)
  simpa using hw w.reverse

include hw in
/-- **The size of a flattened restricted remainder of a corner** (Theorem 43.9). -/
theorem card_flatS_remO_le {c : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c)
    (hq1 : 1 ≤ q) (hk : F.k ≤ k) (x : Finset Γ × Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.remObjO lt sums Pc x))).bim.ι ≤
      max k (Fintype.card Γ * c) * (q ^ Fintype.card Γ * k) := by
  refine (card_tensor_obj_le G.ranges (flatS o hsep κ (U.Lpow lt sums x.2))
    (flatS o hsep κ (PairSetup.cword (o κ) Pc (x.1.sort (· ≤ ·))))).trans
    (Nat.mul_le_mul (card_flatS_Lpow_le hsep G κ U lt sums hc hk x.2) ?_)
  refine ((card_ranges_le G _).trans (hw _)).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hq1 ?_) le_rfl)
  simpa using x.1.card_le_univ

include hw in
/-- **The size of the flattened dual of a restricted remainder of a corner** (Theorem 43.9). -/
theorem card_flatS_dualRemO_le {c : ℕ}
    (hc : ∀ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ c)
    (hq1 : 1 ≤ q) (hk : F.k ≤ k) (x : Finset Γ × Bool) :
    Fintype.card (G.ranges.obj (flatS o hsep κ (U.dualRemO lt sums Pc selfDual (some x)))).bim.ι ≤
      max k (Fintype.card Γ * c) * (q ^ Fintype.card Γ * k) := by
  refine (card_tensor_obj_le G.ranges
    (flatS o hsep κ (PairSetup.cwordPair (o κ) Pc selfDual (x.1.sort (· ≤ ·))).dual)
    (flatS o hsep κ (U.Lpair lt sums x.2).dual)).trans ?_
  rw [Nat.mul_comm (max _ _)]
  refine Nat.mul_le_mul ?_ (card_flatS_Lpair_dual_le hsep G κ U lt sums hc hk x.2)
  refine (card_flatS_cwordPair_dual_le hsep G κ Pc selfDual hw _).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right hq1 ?_) le_rfl)
  simpa using x.1.card_le_univ

end Sizes

/-! ### Sizes of the alphabet of the sum -/

section SumSizes

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (G : BimFunctor (symDagger d (oSum o)) F)

/-- **An orthogonal sum over the corners** is realized within `|ι|` times a bound of its summands. -/
theorem card_cornerSumObj_le (sums : HasOrthSums d) (A : ι → TargetRanges (symDagger d (oSum o))) {c : ℕ}
    (hc : ∀ κ, Fintype.card (G.ranges.obj (A κ)).bim.ι ≤ c) :
    Fintype.card (G.ranges.obj (cornerSumObj o sums A)).bim.ι ≤ Fintype.card ι * c := by
  refine (card_le_of_orthDecomp G.ranges (cornerSumDecomp o sums A)).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => c) fun j _ => hc _).trans ?_
  simp [Finset.sum_const]

/-- The letter bound of Theorem 43.9 at a sum of at most `k` corners. -/
theorem pDl_sum_le {n p k m : ℕ} (hm : m ≤ k) :
    m * pDl n (p ^ 3) ≤ pDl (n + k) (k * (p ^ 3 + 1)) := by
  unfold pDl
  have h1 : n + n * n ≤ (n + k) + (n + k) * (n + k) :=
    Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have e1 : p ^ 3 * p ^ 3 + 1 ≤ (p ^ 3 + 1) * (p ^ 3 + 1) := by ring_nf; omega
  have h2 : k * (p ^ 3 * p ^ 3 + 1) ≤ k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1 := by
    have e2 : k * ((p ^ 3 + 1) * (p ^ 3 + 1)) ≤ k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) := by
      rw [show k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) = (k * k) * ((p ^ 3 + 1) * (p ^ 3 + 1)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_self k)
    exact (Nat.mul_le_mul_left k e1).trans (e2.trans (Nat.le_succ _))
  have h3 : m * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1)) ≤
      (k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1) * (k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1) := by
    calc m * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1))
        ≤ k * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1)) := Nat.mul_le_mul_right _ hm
      _ ≤ (k * (p ^ 3 * p ^ 3 + 1)) * (k * (p ^ 3 * p ^ 3 + 1)) := by
        rw [show (k * (p ^ 3 * p ^ 3 + 1)) * (k * (p ^ 3 * p ^ 3 + 1)) =
          (k * k) * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1)) by ring]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_self k)
      _ ≤ _ := Nat.mul_le_mul h2 h2
  calc m * ((n + n * n) * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1)))
      = (n + n * n) * (m * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1))) := by ring
    _ ≤ _ := Nat.mul_le_mul h1 h3

/-- The remainder bound of Theorem 43.9 at a sum of at most `k` corners. -/
theorem pRm_sum_le {n p k m : ℕ} (hm : m ≤ k) :
    m * pRm n (p ^ 3) k ≤ pRm (n + k) (k * (p ^ 3 + 1)) k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; rw [Nat.le_zero.1 hm, zero_mul]; exact Nat.zero_le _
  · unfold pRm
    have hle : p ^ 3 ≤ k * (p ^ 3 + 1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hk)
    have hP : p ^ 3 * p ^ 3 + 1 ≤ k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul hle hle) 1
    have hmax : max k (n * (p ^ 3 * p ^ 3 + 1)) ≤ max k ((n + k) * (k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1)) :=
      max_le_max le_rfl (Nat.mul_le_mul (by omega) hP)
    have hpow : m * (p ^ 3 + 1) ^ n ≤ (k * (p ^ 3 + 1) + 1) ^ (n + k) := by
      have hb : p ^ 3 + 1 ≤ k * (p ^ 3 + 1) + 1 := by omega
      have h2 : 2 ≤ k * (p ^ 3 + 1) + 1 := by
        have : 1 ≤ k * (p ^ 3 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
      have hk2 : m ≤ (k * (p ^ 3 + 1) + 1) ^ k :=
        hm.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left h2 k))
      rw [pow_add, mul_comm m]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hb n) hk2
    calc m * (max k (n * (p ^ 3 * p ^ 3 + 1)) * ((p ^ 3 + 1) ^ n * k))
        = max k (n * (p ^ 3 * p ^ 3 + 1)) * ((m * (p ^ 3 + 1) ^ n) * k) := by ring
      _ ≤ _ := Nat.mul_le_mul hmax (Nat.mul_le_mul_right _ hpow)

/-- `k` is at most the remainder bound at a sum of `k` corners. -/
theorem k_le_pRm_sum {n p k : ℕ} : k ≤ pRm (n + k) (k * (p ^ 3 + 1)) k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; exact Nat.zero_le _
  · unfold pRm
    have h1 : 1 ≤ max k ((n + k) * (k * (p ^ 3 + 1) * (k * (p ^ 3 + 1)) + 1)) := le_max_of_le_left hk
    have h2 : 1 ≤ (k * (p ^ 3 + 1) + 1) ^ (n + k) := Nat.one_le_pow _ _ (by omega)
    calc k = 1 * (1 * k) := by ring
      _ ≤ _ := Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h2)

variable (sums : HasOrthSums d) {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : ∀ κ, PairSetup (Corner.dagger (d := d) (o := o κ)) (fun l => cmp (o κ) (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ) {n p k : ℕ}

/-- **The size of a letter of the sum** (Theorem 43.9 at `sumInts`). -/
theorem card_sumLetter_le (hn : Fintype.card Γ ≤ n) (hι : Fintype.card ι ≤ k)
    (hz : ∀ κ l, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3) (b : Bool) :
    Fintype.card (G.ranges.obj (sumLetter hsep sums U lt b)).bim.ι ≤ pDl (n + k) (k * (p ^ 3 + 1)) := by
  have hc : ∀ κ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ p ^ 3 * p ^ 3 + 1 :=
    fun κ a => (hz κ a).trans (Nat.le_succ_of_le (Nat.le_mul_self _))
  have hm : (Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) * ((p ^ 3 * p ^ 3 + 1) * (p ^ 3 * p ^ 3 + 1)) ≤
      pDl n (p ^ 3) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add hn (Nat.mul_le_mul hn hn))
  refine (card_cornerSumObj_le G sums _ fun κ =>
    (card_flatS_letter_le hsep G κ (U κ) lt (corner_has_orth_sums sums) (by omega) (hc κ) b).trans hm).trans ?_
  exact pDl_sum_le hι

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The size of a remainder of the sum** (Theorem 43.9 at `sumInts`). -/
theorem card_sumRem_le (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k) (hι : Fintype.card ι ≤ k)
    (hw : ∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
      p ^ w.length * k)
    (hz : ∀ κ l, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (rem (sumRem hsep sums U lt Pc) i)).bim.ι ≤ pRm (n + k) (k * (p ^ 3 + 1)) k := by
  rcases i with _ | x
  · exact (card_unit_ranges G).le.trans (hk.trans k_le_pRm_sum)
  · have hp3 : p ≤ p ^ 3 + 1 := Nat.le_succ_of_le (Nat.le_self_pow (by norm_num) p)
    have hc : ∀ κ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ p ^ 3 * p ^ 3 + 1 :=
      fun κ a => (hz κ a).trans (Nat.le_succ_of_le (Nat.le_mul_self _))
    have hw' : ∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
        (p ^ 3 + 1) ^ w.length * k :=
      fun κ w => (hw κ w).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp3 _))
    have hRmono : max k (Fintype.card Γ * (p ^ 3 * p ^ 3 + 1)) * ((p ^ 3 + 1) ^ Fintype.card Γ * k) ≤
        pRm n (p ^ 3) k :=
      Nat.mul_le_mul (max_le_max le_rfl (Nat.mul_le_mul_right _ hn))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hn))
    refine (card_cornerSumObj_le G sums _ fun κ =>
      (card_flatS_remO_le hsep G κ (U κ) lt (corner_has_orth_sums sums) Pc (hw' κ) (hc κ) (by omega) hk x).trans
        hRmono).trans ?_
    exact pRm_sum_le hι

/-- **The size of the dual of a remainder of the sum** (Theorem 43.9 at `sumInts`). -/
theorem card_sumDualRem_le (hn : Fintype.card Γ ≤ n) (hk : F.k ≤ k) (hι : Fintype.card ι ≤ k)
    (hw : ∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
      p ^ w.length * k)
    (hz : ∀ κ l, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl l)))).bim.ι ≤ p ^ 3)
    (i : Option (Finset Γ × Bool)) :
    Fintype.card (G.ranges.obj (sumDualRem hsep sums U lt Pc selfDual i)).bim.ι ≤
      pRm (n + k) (k * (p ^ 3 + 1)) k := by
  rcases i with _ | x
  · exact (card_unit_ranges G).le.trans (hk.trans k_le_pRm_sum)
  · have hp3 : p ≤ p ^ 3 + 1 := Nat.le_succ_of_le (Nat.le_self_pow (by norm_num) p)
    have hc : ∀ κ a, Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (Zl a)))).bim.ι ≤ p ^ 3 * p ^ 3 + 1 :=
      fun κ a => (hz κ a).trans (Nat.le_succ_of_le (Nat.le_mul_self _))
    have hw' : ∀ κ (w : List Γ), Fintype.card (G.obj (cornerS o hsep κ (cmp (o κ) (listObj Pc w)))).bim.ι ≤
        (p ^ 3 + 1) ^ w.length * k :=
      fun κ w => (hw κ w).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp3 _))
    have hRmono : max k (Fintype.card Γ * (p ^ 3 * p ^ 3 + 1)) * ((p ^ 3 + 1) ^ Fintype.card Γ * k) ≤
        pRm n (p ^ 3) k :=
      Nat.mul_le_mul (max_le_max le_rfl (Nat.mul_le_mul_right _ hn))
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hn))
    refine (card_cornerSumObj_le G sums _ fun κ =>
      (card_flatS_dualRemO_le hsep G κ (U κ) lt (corner_has_orth_sums sums) Pc selfDual (hw' κ) (hc κ) (by omega)
        hk x).trans hRmono).trans ?_
    exact pRm_sum_le hι

end SumSizes

end SymPlGH.Decision.Bounded
