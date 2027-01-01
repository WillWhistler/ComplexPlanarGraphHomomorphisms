module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LeafLine
public import SymPlGH.Evaluation.Ordinary.ProbeKetBra
public import SymPlGH.Evaluation.Ordinary.ClassWordChannel
public import SymPlGH.Evaluation.Ordinary.ClassCableReturn
public import SymPlGH.Evaluation.Ordinary.Palette.LineVecData
public import SymPlGH.Evaluation.Ordinary.ProbeOddLift

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram, positivity and projection hypotheses of the ordinary table

Section 43 (the conditions of the existence lemma: the projection
hypothesis is verified once for any actual unit vector `u` up to scale on an `A` word `Y`, the Gram condition is
automatic for the scalar line, and all row expressions are actual states on `A` words up to scale, since joins are
tensor products and the last row inserts a state between the outputs of a coordinate cup) and Lemma 17.8.

* **A placed unit state moves the aggregate probe by an isometric transport** (`placed_probeLaws`): the passage of the
  strand past the state is placed (`exists_placed_read_wordState`), hence so is its channel (`wordChannelPlace`); the
  return and the coreturn of the channel through the pinching are anchored expectations of the class library
  (`cableReturns_mem`), so `W_y* W_z` lies in the code and the blocks permute the code atoms (`cableCharge_spec`).
* **The projection onto an actual state is passed by the aggregate probe** (`placed_ketBra_pinchPasses`,
  `libRep_ketBra_pinchPasses`): the state is moved, and passed as a costate, by one isometric transport
  (`projPasses_ketBra_of_moves`); a nonzero represented state is a multiple of a placed unit state, and the zero state
  is generated.
* **The expressions of the line are represented** (`LeafExpr.eval_libRep`, `lineEval_libRep`) when the palette states
  and the cup are.
* **The hypotheses of the table on the scalar line**: the Gram of an expression is a scalar multiple of the identity of
  the unit (`ordLine_gram`), it vanishes only with the expression (`ordLine_pos`), and the projection onto every
  expression is natural for the aggregate detector of an ordinary lift (`natural_of_libRep`, `ordLine_proj`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open scoped Kronecker

/-! ### The projection onto a placed state -/

section Placed

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.Palette SymPlGH.Evaluation.Structural
  SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Assembly SymPlGH.FiniteType PlanarHom SymPlGH Word

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

include scale in
/-- **The passage blocks of a placed unit state of a word have the transport laws** (Lemma 17.8): unital
and trace preserving, `W_y* W_z` in the code, and one permutation of the code atoms. -/
theorem placed_probeLaws (Z : Word Unit) {t : Index (fun _ : Unit => L.order) Z → ℂ}
    (ht : ∑ x, star (t x) * t x = 1)
    (placed : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z)))) :
    KrausProbeLaws (liftAtoms L frt)
      (cableBlock (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t) := by
  have : NeZero L.order := ⟨L.order_pos.ne'⟩
  have hstar : ∀ m f, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  let tv : Matrix (Index (fun _ : Unit => L.order) Z) Unit ℂ := Matrix.of fun z _ => t z
  obtain ⟨F0⟩ := exists_placed_read_wordState (triangleDataOfLift L hdiag) Z tv L.order_pos hstar
    (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L) placed
    (wordStateWDiagram (triangleDataOfLift L hdiag) Z tv)
  have hcab : (wordCableS (triangleDataOfLift L hdiag) Z tv Z :
      Matrix (Index (fun _ : Unit => L.order) Z × Fin L.order)
        (Fin L.order × Index (fun _ : Unit => L.order) Z) ℂ) =
      wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z :=
    wordCableS_eq _ _ _ _ Z
  have F := F0.congr (by rw [read_wordStateWDiagram, hcab]; rfl :
    rectOf L.order ((wordStateAlphabet (triangleDataOfLift L hdiag) Z tv).read'
        (wordStateWDiagram (triangleDataOfLift L hdiag) Z tv)) =
      rectOf L.order (X := .letter ()) (Y := .tensor Z (.letter ()))
        (Matrix.of (cableW (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t)))
  have laws := wordCable_laws (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z
  let P := wordChannelPlace (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t F
    (conjPlace hstar F)
  obtain ⟨FK⟩ := code_pk_place L (liftCodeModel L frt)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  obtain ⟨mR, -⟩ := cableReturns_mem laws (liftAtoms L frt) hstar ht P FK fin4
  have kR := kraus_mem_code_of_member L (liftCodeModel L frt) _
    (cableReturn_forward laws _ ht) (cableReturn_backward laws _ ht) mR
  refine cable_probe_laws laws ht (cableCharge_spec L scale frt laws ht P) (fun y z => ?_)
  have e : (cableBlock (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t y)ᴴ *
      cableBlock (wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t z =
      ∑ a, cableReturnKraus (liftAtoms L frt)
        (c := wordCable (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) Z) t (y, (a, z)) := by
    simp only [cableReturnKraus]
    rw [← Matrix.mul_sum, ← Finset.sum_mul, (liftAtoms L frt).total, Matrix.one_mul]
  rw [e]
  exact Submodule.sum_mem _ fun a _ => kR (y, (a, z))

include scale in
/-- **The projection onto a placed unit state is passed by the aggregate probe** (for Theorem 43.9). -/
theorem placed_ketBra_pinchPasses (Z : Word Unit) {t : Index (fun _ : Unit => L.order) Z → ℂ}
    (ht : ∑ x, star (t x) * t x = 1)
    (placed : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z)))) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := Z) (Y := Z) (Matrix.of fun y x => t y * star (t x)) := by
  have hK := placed_probeLaws L hdiag scale frt Z ht placed
  have hm := probeMoves_of_laws (D := triangleDataOfLift L hdiag) (PK := codePK (liftAtoms L frt))
    (liftAtoms_transpose L frt) Z ht hK
  exact projPasses_ketBra_of_moves (pinchColumn_mem (liftAtoms L frt)) (pinch_natE L hdiag scale frt Z) hm hm
    (probeIso_of_laws hK (liftAtoms_transpose L frt))

/-- A projection passes a map with the entries of a map it passes. -/
theorem projPasses_of_eq {n : ℕ} {D : TriangleData n} {PK E : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ}
    {X Y : Word Unit} {g g' : Matrix (cI D PK Y) (cI D PK X) ℂ} (h : ProjPasses D PK E g)
    (e : ∀ y x, g' y x = g y x) : ProjPasses D PK E g' := by
  rw [show g' = g from Matrix.ext e]
  exact h

include scale in
/-- **The projection `t t*` onto a represented state is passed by the aggregate probe** (Section 43; any actual unit
vector `u` up to scale). -/
theorem libRep_ketBra_pinchPasses {Z : Word Unit}
    {t : Matrix (Index (fun _ : Unit => L.order) Z) (Index (fun _ : Unit => L.order) .empty) ℂ}
    (ht : LibRep (classLibrary L) (X := .empty) (Y := Z) t) :
    ProjPasses (triangleDataOfLift L hdiag) (codePK (liftAtoms L frt)) (pinchChannel (liftAtoms L frt))
      (X := Z) (Y := Z) (t * tᴴ) := by
  by_cases h0 : t = 0
  · rw [h0, Matrix.zero_mul]
    exact pinch_hgen L hdiag scale frt (Submodule.zero_mem _)
  · obtain ⟨z, hz⟩ : ∃ z, t z () ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (Matrix.ext fun z u => hc z)
    let v : Index (fun _ : Unit => L.order) Z → ℂ := fun z => t z ()
    have hν : normScalar v ≠ 0 := normScalar_ne_zero v hz
    have ok : LibOK (classLibrary L) :=
      ⟨L.order_pos, fun _ _ hf => classLibrary_star L scale hf, unit_mem L, wire_mem L⟩
    obtain ⟨F⟩ := placed_smul_of_rep ok ht h0 hν
    have placed : Nonempty (PlacedRectangular (classLibrary L) (RingHom.id ℂ)
        (rectOf L.order (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => normScalar v * v z))) :=
      ⟨F.congr (by congr 1)⟩
    have h := placed_ketBra_pinchPasses L hdiag scale frt Z (normScalar_norm v hz) placed
    have hc : normScalar v * star (normScalar v) ≠ 0 := mul_ne_zero hν (star_ne_zero.mpr hν)
    have hpt : ∀ y x : Index (fun _ : Unit => L.order) Z, (t * tᴴ) y x =
        (normScalar v * star (normScalar v))⁻¹ * (normScalar v * v y * star (normScalar v * v x)) := by
      intro y x
      rw [Matrix.mul_apply, Fintype.sum_unique, star_mul',
        show normScalar v * v y * (star (normScalar v) * star (v x)) =
          normScalar v * star (normScalar v) * (v y * star (v x)) by ring,
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rfl
    exact projPasses_of_eq (h.smul' (normScalar v * star (normScalar v))⁻¹) fun y x => hpt y x

end Placed

/-! ### The hypotheses of the table on the scalar line -/

section LineHyp

open SymPlGH.Evaluation.Ordinary.Palette PlanarHom SymPlGH Word
open scoped ComplexOrder

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

section LeafRep

variable {pw : ℕ → Word Unit} {pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k)}
  {cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ()))}

/-- **Represented palette states and a represented cup give represented values of all row expressions** (Section 43:
joins are tensor products, a bend inserts a state between the outputs of a cup). -/
theorem _root_.SymPlGH.Decision.Spaces.LeafExpr.eval_libRep
    (hpv : ∀ k, LibRep Lib (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) (e : LeafExpr) :
    LibRep Lib (X := .empty) (Y := e.word pw) (e.eval pw pv cup) := by
  induction e with
  | unit => exact LibRep.one .empty
  | pal k => exact hpv k
  | join a b iha ihb => exact (LibRep.unitL .empty).adj.comp (iha.kron ihb)
  | bend a ih =>
    exact (hcup.comp ((LibRep.unitR (.letter ())).adj.kron (LibRep.one (.letter ())))).comp
      (((LibRep.one (.letter ())).kron ih).kron (LibRep.one (.letter ())))
  | smul c a ih => exact ih.smul c

/-- A represented state carried to an equal word is represented. -/
theorem libRep_of_heq {Y Y' : Word Unit} (h : Y' = Y)
    {M : Matrix (Index (fun _ : Unit => n) Y) (Index (fun _ : Unit => n) .empty) ℂ}
    {M' : Matrix (Index (fun _ : Unit => n) Y') (Index (fun _ : Unit => n) .empty) ℂ}
    (e : HEq M' M) (hM : LibRep Lib (X := .empty) (Y := Y) M) : LibRep Lib (X := .empty) (Y := Y') M' := by
  subst h
  rw [eq_of_heq e]
  exact hM

end LeafRep

variable (N : ℕ) (pw : ℕ → Word Unit) (pv : ∀ k, Word.Mat (scalarAlphabet n).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet n).dim .empty (.tensor (.letter ()) (.letter ())))

/-- **Every expression of the line is represented** when the palette states and the cup are. -/
theorem lineEval_libRep (hpv : ∀ k, LibRep Lib (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep Lib (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup)
    {g : Unit} (e : LineExpr (leafLineData N pw pv cup) g) : LibRep Lib (X := .empty) (Y := e.wd) (sflat e.ev) :=
  libRep_of_heq (wd_toLeaf N pw pv cup e) (sflat_ev_heq N pw pv cup e)
    (LeafExpr.eval_libRep hpv hcup (toLeaf N pw pv cup e))

/-- An endomorphism of the unit of the scalar line is its entry times the identity. -/
theorem scalarUnit_endo (f : 𝟙_ (BalObj (scalarLetter n)) ⟶ 𝟙_ (BalObj (scalarLetter n))) :
    f = sflat f () () • 𝟙 _ := by
  apply sflat_injective
  rw [sflat_smul, sflat_id]
  have hs : ∀ a b : Index (fun _ : Unit => n) (𝟙_ (BalObj (scalarLetter n))).word, a = b := fun _ _ => rfl
  ext u v
  rw [hs v u, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rfl

/-- **The Gram hypothesis on the scalar line** (Section 43: the Gram condition is automatic for the scalar
line): the Gram of every expression is a scalar multiple of the identity of the unit. -/
theorem ordLine_gram : LineGram (BalObj.monoidalDagger (scalarLetter n)) (leafLineData N pw pv cup) :=
  fun _ _ => ⟨_, 𝟙 _, scalarUnit_endo _, Category.id_comp _,
    (BalObj.monoidalDagger (scalarLetter n)).adjoint_id _⟩

/-- **The positivity hypothesis on the scalar line** (for Theorem 43.9): an expression with zero Gram vanishes. -/
theorem ordLine_pos : LinePos (BalObj.monoidalDagger (scalarLetter n)) (leafLineData N pw pv cup) := by
  intro g e c h hg hc
  rw [hc, zero_smul] at hg
  have h1 := congrArg sflat hg
  rw [sflat_comp, sflat_adjoint, sflat_zero] at h1
  apply sflat_injective
  rw [sflat_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp h1

end LineHyp

/-! ### The projection hypothesis at an ordinary lift -/

section LineProj

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.Palette SymPlGH.Evaluation.Structural
  SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.FiniteType PlanarHom SymPlGH Word

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M) (N : ℕ) (pw : ℕ → Word Unit)
  (pv : ∀ k, Word.Mat (scalarAlphabet L.order).dim .empty (pw k))
  (cup : Word.Mat (scalarAlphabet L.order).dim .empty (.tensor (.letter ()) (.letter ())))

/-- **The projection onto a represented state of the scalar line is natural for the aggregate detector** of an
ordinary lift (Section 43). -/
theorem natural_of_libRep {Y : Word Unit} (u : 𝟙_ (BalObj (scalarLetter L.order)) ⟶ ⟨Y⟩)
    (hu : LibRep (classLibrary L) (X := .empty) (Y := Y) (sflat u)) :
    (liftAggDetector L hdiag scale frt).Natural
      ((BalObj.monoidalDagger (scalarLetter L.order)).adjoint u ≫ u) := by
  refine (liftAggDetector_natural_iff L hdiag scale frt _).mpr ?_
  rw [sflat_comp, sflat_adjoint]
  exact libRep_ketBra_pinchPasses L hdiag scale frt hu

/-- **The projection hypothesis of the ordinary table** (for Theorem 43.9): for represented palette states and a
represented cup, the projection onto every expression of the line is natural for the aggregate detector. -/
theorem ordLine_proj (hpv : ∀ k, LibRep (classLibrary L) (X := .empty) (Y := pw k) (pv k))
    (hcup : LibRep (classLibrary L) (X := .empty) (Y := .tensor (.letter ()) (.letter ())) cup) :
    LineProj (fun _ : Unit => liftAggDetector L hdiag scale frt) (leafLineData N pw pv cup) :=
  fun _ e _ => natural_of_libRep L hdiag scale frt e.ev (lineEval_libRep N pw pv cup hpv hcup e)

end LineProj

end SymPlGH.Decision.Compile.Bal.OrdPal
