module

public import SymPlGH.Problem.BasedRimCayley
public import SymPlGH.Problem.Cyclic.CyclicRowsOfTriples
public import SymPlGH.Problem.OrientedStraightGermCapRows

/-!
# Use the original measured rows in positive placed disks

The measured Cayley height is strictly increasing in
the positive round clock at its exact omitted pole. Thus the
literal straight germs and the cap centres have the same oriented
rotation when the input row is forward.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval CirclePoleChart RadialPottsAssemblyGeometry Kasteleyn
open PlaneOrientation PlanarityLRRealization
open SymPlGH.Bridge.RotationWheel SymPlGH.Source

private theorem rayLength_complex (z : ℂ) : rayLength (Complex.equivRealProdCLM z) = ‖z‖ := by
  rw [rayLength,Complex.norm_def,Complex.normSq_apply]
  simp only [Complex.equivRealProdCLM_apply,pow_two]

private def complexUnitRay (p : Plane) (unit : rayLength p = 1) : Circle :=
  ⟨Complex.equivRealProdCLM.symm p,mem_sphere_zero_iff_norm.mpr (by
    rw [← rayLength_complex,Complex.equivRealProdCLM.apply_symm_apply]
    exact unit)⟩

private theorem complexUnitRay_read (p : Plane) (unit : rayLength p = 1) :
    Complex.equivRealProdCLM (complexUnitRay p unit : ℂ) = p :=
  Complex.equivRealProdCLM.apply_symm_apply p

private theorem height_mul_circle (p q : Circle) :
    height (Complex.equivRealProdCLM (p : ℂ)) (Complex.equivRealProdCLM (p*q : Circle)) =
      height (1,0) (Complex.equivRealProdCLM (q : ℂ)) := by
  have norm : rayLength (Complex.equivRealProdCLM (p : ℂ)) = 1 := by
    rw [rayLength_complex,Circle.norm_coe]
  have unit : (p : ℂ).re^2 + (p : ℂ).im^2 = 1 := unit_sq norm
  unfold height
  have same : rotate (Complex.equivRealProdCLM (p : ℂ)) (Complex.equivRealProdCLM (p*q : Circle)) =
      rotate (1,0) (Complex.equivRealProdCLM (q : ℂ)) := by
    apply Prod.ext
    · simp only [rotate,Complex.equivRealProdCLM_apply,Circle.coe_mul,Complex.mul_re,Complex.mul_im,one_mul,zero_mul,zero_sub]
      calc
        _ = -((p : ℂ).re^2 + (p : ℂ).im^2) * (q : ℂ).im := by ring
        _ = _ := by rw [unit,neg_mul,one_mul]
    · simp only [rotate,Complex.equivRealProdCLM_apply,Circle.coe_mul,Complex.mul_re,Complex.mul_im,one_mul,zero_mul,add_zero]
      calc
        _ = ((p : ℂ).re^2 + (p : ℂ).im^2) * (q : ℂ).re := by ring
        _ = _ := by rw [unit,one_mul]
  rw [same]

/-- The positive traversal and the Cayley coordinate read the
same increasing order on an open turn, at the supplied base. -/
theorem roundTurn_cayley_height (base : Circle) :
    let pole := Complex.equivRealProdCLM (base : ℂ)
    let direction (t : I) := Complex.equivRealProdCLM ((base * Circle.exp (2*Real.pi*(t : ℝ)) : Circle) : ℂ)
    rayLength pole = 1 ∧ (∀ t, rayLength (direction t) = 1) ∧
    (∀ t, Inside t → direction t ≠ pole) ∧
    (∀ s t, Inside s → Inside t → (s < t ↔ height pole (direction s) < height pole (direction t))) := by
  dsimp only
  refine ⟨by rw [rayLength_complex,Circle.norm_coe],fun t => by rw [rayLength_complex,Circle.norm_coe],?_,?_⟩
  · intro t live same
    apply roundRimTraversal_off_base (Homeomorph.refl Plane) base live
    rw [roundRimTraversal_zero]
    exact congrArg (roundDiskChart (Homeomorph.refl Plane)) same
  · intro s t liveS liveT
    rw [height_mul_circle,height_mul_circle]
    exact (BasedRimWord.height_circleTurn_increasing.lt_iff_lt liveS liveT).symm

/-- The original omitted pole gives actual positive angular
times whose order is exactly the given measured height order. -/
theorem exists_angularTime_of_measuredRays {J : Type*} (pole : Plane) (ray : J → Plane)
    (poleUnit : rayLength pole = 1) (rayUnit : ∀ a, rayLength (ray a) = 1)
    (away : ∀ a, ray a ≠ pole) :
    ∃ (base : Circle) (time : J → I), (∀ a, Inside (time a)) ∧
      (∀ a, Complex.equivRealProdCLM.symm (ray a) = (base * Circle.exp (2*Real.pi*(time a : ℝ)) : Circle)) ∧
      ∀ a b, time a < time b ↔ height pole (ray a) < height pole (ray b) := by
  let base := complexUnitRay pole poleUnit
  let dir (a : J) := complexUnitRay (ray a) (rayUnit a)
  let H := Homeomorph.refl Plane
  have measured (a : J) : ∃ t : I, Inside t ∧ (base * Circle.exp (2*Real.pi*(t : ℝ))) = dir a := by
    have off : roundRimPoint H (dir a) ≠ roundRimPoint H base := by
      intro same
      exact away a ((complexUnitRay_read (ray a) (rayUnit a)).symm.trans
        ((congrArg (fun z : Circle => Complex.equivRealProdCLM (z : ℂ))
          (roundRimPoint_injective H same)).trans (complexUnitRay_read pole poleUnit)))
    obtain ⟨t,inside,read⟩ := exists_roundRimTraversal_inside H base (roundRimPoint_frontier H (dir a)) off
    exact ⟨t,inside,roundRimPoint_injective H read⟩
  choose time inside reads using measured
  refine ⟨base,time,inside,fun a => congrArg (fun z : Circle => (z : ℂ)) (reads a).symm,?_⟩
  have heights (a : J) : height pole (ray a) =
      height (1,0) (Complex.equivRealProdCLM (Circle.exp (2*Real.pi*(time a : ℝ)))) := by
    calc
      height pole (ray a) =
          height (Complex.equivRealProdCLM (base : ℂ)) (Complex.equivRealProdCLM (dir a : ℂ)) := by
        rw [complexUnitRay_read,complexUnitRay_read]
      _ = _ := by rw [← reads]; exact height_mul_circle _ _
  intro a b
  rw [heights,heights]
  exact (BasedRimWord.height_circleTurn_increasing.lt_iff_lt (inside a) (inside b)).symm

namespace PlaneDrawing

variable {V E V' E' : Type} {G : MultiGraph V E} {G' : MultiGraph V' E'}
variable [DecidableEq (Dart E)] {original : RotationRows G}
variable (D : MeasuredPlaneDrawing original) {D' : PlaneDrawing G'}
variable {U' : V' → Set Plane} {R' : E' → Set Plane}

/-- The exact old rays determine the printed cyclic order in any
positive target collars with a named bijection of the original ports. -/
theorem measuredCapRow_isRotated_of_namedGerms [Finite E']
    (C : ∀ v, ExactDrawingVertexDisk D' v (U' v))
    (S : ∀ e, ExactDrawingEdgeStrip (fun v => (C v).rayAligned) e (R' e))
    (v : V) (v' : V') (row : NumberedRimCapMeasure (C v').rayAligned.chart (outgoingRibbonCap S v'))
    (names : {a : Dart E' // (G'.dartPair a).1 = v'} ≃ {a : Dart E // (G.dartPair a).1 = v})
    (rays : ∀ a, StraightGerm (D'.dartPath a.val) (D'.point v') (D.ray (names a).val))
    (forward : (D.row v).Forward) (positive : planeSign (C v').coordinates = 1) :
    original.row v ~r List.ofFn (fun i => (names (row.label i)).val) := by
  let J := {a : Dart E' // (G'.dartPair a).1 = v'}
  let ray (a : J) := D.ray (names a).val
  have off (a : J) : ray a ≠ D.pole v := by
    rw [← (names a).property]
    exact D.away _
  obtain ⟨base,time,inside,measured,heightOrder⟩ := exists_angularTime_of_measuredRays (D.pole v) ray
    (D.poleCircle v) (fun a => D.unit (names a).val) off
  have strict : Function.Injective time := by
    intro a b eq
    apply names.injective
    apply D.portRay_injective v
    apply Complex.equivRealProdCLM.symm.injective
    rw [measured,measured,eq]
  let out := row.labelCentre
  have physical := (C v').cyclicHeightOrder_of_straightGermCoordinates ray rays positive base row.base time out
    inside row.labelCentre_inside strict measured (rayAligned_placedRibbonCapCentre C S v' row)
  have main (a b c : J) : CyclicHeightOrder (D.dartHeight (names a).val) (D.dartHeight (names b).val)
        (D.dartHeight (names c).val) ↔ CyclicHeightOrder (out a) (out b) (out c) := by
    change CyclicHeightOrder (height (D.pole (G.dartPair (names a).val).1) (D.ray (names a).val))
      (height (D.pole (G.dartPair (names b).val).1) (D.ray (names b).val))
      (height (D.pole (G.dartPair (names c).val).1) (D.ray (names c).val)) ↔ _
    rw [(names a).property,(names b).property,(names c).property]
    unfold CyclicHeightOrder
    have angleComparison (a b : J) : (time a : ℝ) < (time b : ℝ) ↔
        height (D.pole v) (D.ray (names a).val) < height (D.pole v) (D.ray (names b).val) := heightOrder a b
    have angles := physical a b c
    unfold CyclicHeightOrder at angles
    simpa only [angleComparison] using angles
  let oldPorts := rowPort original v
  let ports := oldPorts.trans names.symm
  let height₀ (a : J) : ℝ := (ports.symm a).val
  let height₁ (a : J) : ℝ := out a
  have portName (i : Fin (original.row v).length) : names (ports i) = oldPorts i :=
    names.apply_symm_apply _
  have printed (i j k : Fin (original.row v).length) :
      CyclicHeightOrder (D.dartHeight (names (ports i)).val) (D.dartHeight (names (ports j)).val)
        (D.dartHeight (names (ports k)).val) ↔
      CyclicHeightOrder (height₀ (ports i)) (height₀ (ports j)) (height₀ (ports k)) := by
    have exactHeight (i : Fin (original.row v).length) :
        (D.row v).sorted ((D.row v).rank i) = D.dartHeight (names (ports i)).val := by
      rw [portName]
      exact (D.row v).reads i
    rw [← exactHeight i,← exactHeight j,← exactHeight k,
      cyclicHeightOrder_rank_forward _ forward _ (D.row v).increasing]
    simp only [height₀,Equiv.symm_apply_apply]
    unfold CyclicHeightOrder CyclicPortBetween
    simp only [Nat.cast_lt]
    omega
  have same (a b c : J) : CyclicHeightOrder (height₀ a) (height₀ b) (height₀ c) ↔
      CyclicHeightOrder (height₁ a) (height₁ b) (height₁ c) := by
    obtain ⟨i,rfl⟩ := ports.surjective a
    obtain ⟨j,rfl⟩ := ports.surjective b
    obtain ⟨k,rfl⟩ := ports.surjective c
    exact (printed i j k).symm.trans (main _ _ _)
  have size : Nat.card J = (original.row v).length := by
    exact (Nat.card_congr ports.symm).trans (Nat.card_fin _)
  let left := (finCongr size).trans ports
  have leftOrder : StrictMono (height₀ ∘ left) := by
    intro i j less
    change ((ports.symm (ports ((finCongr size) i))).val : ℝ) <
      ((ports.symm (ports ((finCongr size) j))).val : ℝ)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact_mod_cast (show i.val < j.val from less)
  have rightOrder : StrictMono (height₁ ∘ row.label) := by
    intro i j less
    change (row.centre (row.label.symm (row.label i)) : ℝ) < (row.centre (row.label.symm (row.label j)) : ℝ)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact row.centres_ordered less
  let read (a : J) := (names a).val
  have printedWord : (List.ofFn left).map read = original.row v := by
    apply List.ext_getElem
    · rw [List.length_map,List.length_ofFn,size]
    · intro i l r
      simp only [List.getElem_map,List.getElem_ofFn]
      change (names (ports ((finCongr size) ⟨i,by rwa [size]⟩))).val = _
      rw [portName]
      rfl
  have order := (ofFn_isRotated_of_cyclicTriples left row.label height₀ height₁ leftOrder rightOrder same).map read
  rw [printedWord,List.map_ofFn] at order
  exact order

/-- At a forward original owner, positive radial collars and
strips retain exactly the printed rotation up to a change of cut. -/
theorem measuredCapRow_isRotated_of_forward [Finite E]
    {U : V → Set Plane} {R : E → Set Plane}
    (C : ∀ v, ExactDrawingVertexDisk D.drawing v (U v))
    (S : ∀ e, ExactDrawingEdgeStrip (fun v => (C v).rayAligned) e (R e))
    (v : V) (row : NumberedRimCapMeasure (C v).rayAligned.chart (outgoingRibbonCap S v))
    (forward : (D.row v).Forward) (positive : planeSign (C v).coordinates = 1) :
    original.row v ~r List.ofFn (fun i => (row.label i).val) := by
  refine measuredCapRow_isRotated_of_namedGerms D C S v v row (Equiv.refl _) (fun a => ?_) forward positive
  change StraightGerm (D.drawing.dartPath a.val) (D.drawing.point v) (D.ray a.val)
  exact Eq.mp (congrArg (fun u => StraightGerm (D.drawing.dartPath a.val)
    (D.drawing.point u) (D.ray a.val)) a.property) (D.germ a.val)

end PlaneDrawing
end PlanarHom.MultiGraph
