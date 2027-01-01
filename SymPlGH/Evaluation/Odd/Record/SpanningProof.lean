module

public import SymPlGH.Evaluation.Odd.Record.NeutralStates
public import SymPlGH.Evaluation.Odd.Record.PlacementRanks
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerAverageFacts
public import SymPlGH.Algebra.Descent

/-!
# The canonical spanning family of the corner states

See Section 15.

The classes are the pieces (`letterOf = id`) and the generators are the states of a finite list of
neutral tensors spanning the algebra of neutral states (`exists_spanning_generators`, through the
twisted embedding into the free graded-commutative algebra on the matrix units). For a corner state
`f = D f D` of the class projection `D`:

1. its operator `X` is fixed by the conjugations with the graded place permutations even on every
   class, so its tensor is invariant under the class-even permutations;
2. its tensor is a combination of placed exponent products (`mem_span_placedSet`), i.e. of the tensors
   of the routings of the exponent products `b₁^{k₁} ⋯ b_t^{k_t}` along letter-preserving bijections
   (`tvec_conj`);
3. cut by `D` on both sides, a routing is the canonical placement with the transposition variants of
   its coset (`classEven_coset`), since `D` absorbs the class-even place permutations;
4. the complex relation descends to the record field (`omega_faithful_span`, `mem_span_of_map_eq_sum`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Equiv
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteIdx SiteMatrix WordSiteIdx sgn)
open SymPlGH.Algebra.SuperPoly
open scoped BigOperators

namespace VerificationData
open VerShared (eFun repWord sitePar)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "S" => pieceSites V.spin V.parity

/-! ## Descent to the record field -/

/-- **Descent**: a map whose reading is a complex combination of the readings of actual maps is a
combination of them over the record field. -/
theorem mem_span_of_ω_mem_span {U W : List (Fin V.pieces)} (f : V.NMor U W) (T : Set (V.NMor U W))
    (h : f.ω ∈ Submodule.span ℂ (NMor.ω '' T)) :
    f.1 ∈ Submodule.span L.K ((fun m : V.NMor U W => m.1) '' T) := by
  classical
  obtain ⟨k, c, g, hg⟩ := Submodule.mem_span_set'.mp h
  choose m hmT hm using fun i => (g i).2
  set s : Finset (R.OMap (R.jflat V.base U) (R.jflat V.base W)) :=
    insert f.1 (Finset.univ.image fun i => (m i).1)
  set z : R.OMap (R.jflat V.base U) (R.jflat V.base W) → ℂ := fun x =>
    (∑ i ∈ Finset.univ.filter (fun i => (m i).1 = x), c i) - if x = f.1 then 1 else 0
  have hs : ∀ x ∈ s, x ∈ V.actual U W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact f.2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (m i).2
  have hexpand : ∀ {M : Type} [AddCommGroup M] [Module ℂ M]
      (Φ : R.OMap (R.jflat V.base U) (R.jflat V.base W) → M),
      ∑ x ∈ s, z x • Φ x = ∑ i, c i • Φ (m i).1 - Φ f.1 := by
    intro M _ _ Φ
    simp only [z, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    · rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => (m i).1) (t := s)
        (fun i _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    · simp only [ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq' s f.1 Φ, iteTrue _ _ (Finset.mem_insert_self _ _)]
  have hzero : ∑ x ∈ s, z x • V.omega U W (cplx x) = 0 := by
    rw [hexpand (fun x => V.omega U W (cplx x)), sub_eq_zero]
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm i]
    rfl
  have h2 := V.omega_faithful_span s z hs hzero
  rw [hexpand cplx, sub_eq_zero] at h2
  have hmap : f.1.map L.complexEmbedding = ∑ i, c i • ((m i).1).map L.complexEmbedding := h2.symm
  have hmem := SymPlGH.Algebra.mem_span_of_map_eq_sum L.complexEmbedding f.1 (fun i => (m i).1) c hmap
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨i, rfl⟩
  exact ⟨m i, hmT i, rfl⟩

/-! ## Coloured generators from states -/

/-- The generator of a state: its word with the letters as classes. -/
def stateGen {U : List (Fin V.pieces)} (f : V.NMor [] U) : V.ColouredGen (Fin V.pieces) id :=
  ⟨U, U.get, fun _ => rfl, f⟩

/-- The generator of a member of `stateSet`. -/
def genOf (F : Factor (Fin V.pieces) V.SiteVar) (hF : F ∈ V.stateSet) : V.ColouredGen (Fin V.pieces) id :=
  stateGen hF.choose_spec.choose

/-- The repeated colours of a generator are its repeated word. -/
theorem repColours_eq (g : V.ColouredGen (Fin V.pieces) id) :
    ∀ k, repColours (List.ofFn g.colour) k = repWord g.word k
  | 0 => rfl
  | k + 1 => by
    rw [repColours, repWord, repColours_eq g k]
    congr 1
    have h : g.colour = g.word.get := funext fun p => g.colour_letter p
    rw [h, List.ofFn_get]

/-- The exponentiated colours are the exponentiated word. -/
theorem expColours_eq : ∀ (gs : List (V.ColouredGen (Fin V.pieces) id)) (ks : List ℕ),
    expColours gs ks = expWord gs ks
  | g :: gs, k :: ks => by rw [expColours, expWord, repColours_eq, expColours_eq gs ks]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-! ## The routed exponent products -/

/-! ## Cutting by the class projection -/

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The operator of a sum of coordinates is the sum of the operators. -/
theorem opMat_add (U : List (Fin V.pieces)) (y y' : WordSiteIdx S U → ℂ) :
    opMat U (fun z => y z + y' z) = opMat U y + opMat U y' := by
  ext r c
  simp only [opMat, Matrix.of_apply, Matrix.add_apply, mul_add]

/-- The operator of scaled coordinates is the scaled operator. -/
theorem opMat_smul (U : List (Fin V.pieces)) (a : ℂ) (y : WordSiteIdx S U → ℂ) :
    opMat U (fun z => a * y z) = a • opMat U y := by
  ext r c
  simp only [opMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The cut of operator coordinates by an operator on both sides. -/
def cutLin (U : List (Fin V.pieces)) (P : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) :
    SiteMatrix ℂ S [] U →ₗ[ℂ] SiteMatrix ℂ S [] U where
  toFun y := opCoords U (P * opMat U (fun z => y z ()) * P)
  map_add' y y' := by
    change opCoords U (P * opMat U (fun z => y z () + y' z ()) * P) = _
    rw [opMat_add, Matrix.mul_add, Matrix.add_mul, opCoords_add]
  map_smul' a y := by
    change opCoords U (P * opMat U (fun z => a * y z ()) * P) = _
    rw [opMat_smul, Matrix.mul_smul, Matrix.smul_mul, opCoords_smul]
    rfl

end VerShared

namespace VerificationData
open VerShared (RouteValid classAverageOp classAverageOp_mul_permOp classPerms cutLin eFun eFun_val exists_opCoords
  gradedRoute gradedRoute_congr gradedRoute_mul letters_of_classEven mem_classPerms opCoords opCoords_injective
  opCoords_opMat opMat ordOf permOp permOp_conjTranspose permOp_eq_gradedRoute permOp_mul_classAverageOp routeValid_eFun
  siteCls sitePar tvec tvec_conj tvec_injective)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}
local notation "S" => pieceSites V.spin V.parity

/-- The fibre of a neutral state is the coordinates of its operator. -/
theorem ω_eq_opCoords {U : List (Fin V.pieces)} (ψ : V.NMor [] U) :
    ψ.ω = opCoords U (opMat U fun z => ψ.ω z ()) := by
  ext z u
  rw [opCoords_opMat]

/-- The linear cut of the fibre of a state is the fibre of its corner cut. -/
theorem cutLin_ω {U : List (Fin V.pieces)} (D ψ : V.NMor [] U)
    {P : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ} (hD : D.ω = opCoords U P) :
    cutLin U P ψ.ω = (V.cornerCut D ψ).ω := by
  change opCoords U (P * opMat U (fun z => ψ.ω z ()) * P) = _
  rw [cornerCut, ω_wordProd (ω_wordProd hD (ω_eq_opCoords ψ)) hD]

/-! ## The corner states -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
