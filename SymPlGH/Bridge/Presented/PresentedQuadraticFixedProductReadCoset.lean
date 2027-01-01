module

public import SymPlGH.Bridge.Presented.PresentedQuadraticFixedProductSupportedSourcePhase
public import SymPlGH.Core.Finite.FiniteGroupCopyAffinePullback

/-!
# Exact affine support for group-valued assignments
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Bridge.FixedAffineProductPresentation

open SymPlGH.Statement SymPlGH.Core
open FiniteNetworkCyclicSmith
open scoped Classical BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]
  (C : FixedAffineProductPresentation G)
  {d : ℕ} (P : Presentation d) (basis : Fin d ≃ G)

/-- A successful printed system parametrizes the support of the
physical weight exactly once by its homogeneous displacement group.
The phase on the same words is the normalized affine pullback. -/
theorem affineRead_of_liftedSmith
    [NeZero C.commonModulus]
    (input : FixedProductQuadraticNetworkWord P)
    (width : input.2.1.1 = input.1 * C.factorCount)
    (read : List ℕ → P.K)
    (embedding : P.K →+* ℂ)
    (coset : CosetWord)
    (solved : (fixedCyclicQuadraticSupportProgram P C.commonModulus C.commonPositive).run
      (C.liftQuadraticNetwork input) = some coset)
    (live : ∀ a : Fin input.1 → G,
      let word := C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val)
      SystemSolution C.commonModulus input.2.1 word ↔ read word ≠ 0)
    (easy : GroupCopyEasyMark (fun a : Fin input.1 → G =>
      embedding (read (C.encodeLabelWord basis (List.ofFn fun i => (basis.symm (a i)).val))))) :
    ∃ phase : (cosetTypedGeneratorHom C.commonModulus coset).range → P.K,
      CosetValid C.commonModulus coset ∧ read coset.2.1 ≠ 0 ∧
      GroupCopyQuadraticPhase (cosetTypedGeneratorHom C.commonModulus coset).range
        (fun k => embedding (phase k)) ∧
      (∀ (word : List ℕ) (k : (cosetTypedGeneratorHom C.commonModulus coset).range),
        word.length = coset.1 → (∀ a ∈ word, a < C.commonModulus) →
        cosetTypedVector C.commonModulus coset.1 word =
          cosetTypedVector C.commonModulus coset.1 coset.2.1 + k.val →
        read word = read coset.2.1 * phase k) ∧
      (∑ a : Fin input.1 → G, read (C.encodeLabelWord basis (List.ofFn fun i =>
        (basis.symm (a i)).val))) = read coset.2.1 * ∑ k, phase k := by
  obtain ⟨physical_width,baseMember,displacementMember⟩ :=
    C.liftedSmith_coset_in_physicalRange P basis input width coset solved
  obtain ⟨_,valid,solution⟩ := fixedCyclicQuadraticSupportProgram_some_exact
    P C.commonModulus C.commonPositive (C.liftQuadraticNetwork input) coset solved
  let K := (cosetTypedGeneratorHom C.commonModulus coset).range
  let E := C.physicalSupportEquiv input.1 coset physical_width
  let origin := cosetTypedVector C.commonModulus coset.1 coset.2.1
  let base := E.symm ⟨origin,baseMember⟩
  let inclusion : K →+ (C.typedAssignmentCosetHom input.1 coset physical_width).range :=
    ⟨⟨fun k => ⟨k.val,displacementMember k⟩,rfl⟩,fun _ _ => rfl⟩
  let linear := E.symm.toAddMonoidHom.comp inclusion
  let labels (a : Fin input.1 → G) := fun i => basis.symm (a i)
  let encode (a : Fin input.1 → G) := C.encodeLabelWord basis (List.ofFn fun i => (labels a i).val)
  let mark (a : Fin input.1 → G) := embedding (read (encode a))
  have coordinates (a : Fin input.1 → G) :
      cosetTypedVector C.commonModulus coset.1 (encode a) = (E a).val := by
    have h := C.typedAssignmentCosetHom_eq_encodedWord basis coset physical_width (labels a)
    have roundTrip : (fun i => basis (labels a i)) = a := by
      funext i
      simp [labels]
    rw [roundTrip] at h
    exact h.symm
  have translated (k : K) : (E (base+linear k)).val = origin + k.val := by
    change (E (E.symm ⟨origin,baseMember⟩ + E.symm (inclusion k))).val = _
    rw [map_add, E.apply_symm_apply, E.apply_symm_apply]
    rfl
  have contained (a : Fin input.1 → G) :
      CosetContains C.commonModulus coset (encode a) ↔ read (encode a) ≠ 0 := by
    rw [solution, C.liftQuadraticNetwork_solution_iff input width,
      and_iff_left (C.labelWord_valid_of_typed basis (labels a))]
    exact live a
  have encodeLength (a : Fin input.1 → G) : (encode a).length = coset.1 :=
    (C.encodeLabelWord_typed_length basis (labels a)).trans physical_width.symm
  have canonical (a : Fin input.1 → G) (value : ℕ) (mem : value ∈ encode a) :
      value < C.commonModulus :=
    ((C.annihilatorSystem_solution_iff input.1 _).mpr
      (C.labelWord_valid_of_typed basis (labels a))).2.2.1 value mem
  have reachable (a : Fin input.1 → G) :
      read (encode a) ≠ 0 ↔ ∃ k : K, base + linear k = a := by
    rw [← contained, cosetContains_iff_typedAffineRange C.commonModulus coset valid
      _ (encodeLength a) (canonical a), coordinates]
    constructor
    · rintro ⟨c, hc⟩
      let t := cosetTypedGeneratorHom C.commonModulus coset c
      let k : K := ⟨t,⟨c,rfl⟩⟩
      exact ⟨k,E.injective (Subtype.ext ((translated k).trans hc.symm))⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨c,hc⟩ := k.property
      exact ⟨c,(translated k).trans (congrArg (origin + ·) hc.symm)⟩
  have encodeBase : encode base = coset.2.1 := by
    symm
    apply C.canonicalWord_eq_encodedAssignment basis.symm basis (AddEquiv.refl G)
      (fun _ => rfl) coset physical_width base coset.2.1 valid.2.1 valid.2.2.1
    have equal := translated (0 : K)
    rw [map_zero,add_zero,ZeroMemClass.coe_zero,add_zero] at equal
    exact equal.symm
  have nonzeroBase : read coset.2.1 ≠ 0 := by
    rw [← encodeBase,reachable]
    exact ⟨0,by simp⟩
  have markLive (k : K) : mark (base+linear k) ≠ 0 := by
    exact fun zero => ((reachable _).mpr ⟨k,rfl⟩)
      (embedding.injective (zero.trans (map_zero embedding).symm))
  have alternative : mark = 0 ∨ Nonempty (GroupCopyQuadraticOnCoset mark) := easy
  rcases alternative with zero | existsCert
  · exact (markLive 0 (congrFun zero (base+linear 0))).elim
  let cert := Classical.choice existsCert
  have onSupport (k : K) : base+linear k-cert.shift ∈ cert.subgroup :=
    (cert.support_iff _).mp (markLive k)
  have baseSupport : base-cert.shift ∈ cert.subgroup := by
    simpa only [map_zero,add_zero] using onSupport 0
  have linearSupport (k : K) : linear k ∈ cert.subgroup := by
    have diff := cert.subgroup.sub_mem (onSupport k) baseSupport
    convert diff using 1
    abel
  let point : cert.subgroup := ⟨base-cert.shift,baseSupport⟩
  let direction := linear.codRestrict cert.subgroup linearSupport
  let phase (k : K) := read (encode (base+linear k)) / read coset.2.1
  have normalized : (fun k => embedding (phase k)) =
      groupCopyAffineMarkPhase cert point direction := by
    funext k
    have atPoint : cert.shift + point.val = base := by
      change cert.shift + (base-cert.shift) = _
      abel
    have atShift : cert.shift + (point + direction k).val = base+linear k := by
      change cert.shift + (base-cert.shift+linear k) = _
      abel
    rw [groupCopyAffineMarkPhase, atPoint, atShift]
    exact (map_div₀ embedding _ _).trans (by change _ = embedding _ / embedding _; rw [← encodeBase])
  have rescale (k : K) :
      read (encode (base+linear k)) = read coset.2.1 * phase k := by
    dsimp only [phase]
    field_simp
  refine ⟨phase,valid,nonzeroBase,?_,?_,?_⟩
  · rw [normalized]
    exact groupCopyAffineMarkPhase_quadratic cert point direction
  · intro word k length bounded vector
    have exactWord : word = encode (base+linear k) := by
      apply canonicalWords_eq_of_typedVector_eq C.commonModulus coset.1 word _ length
        (encodeLength _) bounded (canonical _)
      rw [coordinates,translated,vector]
    rw [exactWord,rescale]
  · let eqv : K ≃ {a : Fin input.1 → G // read (encode a) ≠ 0} :=
      Equiv.ofBijective (fun k => ⟨base+linear k,(reachable _).mpr ⟨k,rfl⟩⟩) (by
        constructor
        · intro k k' equal
          have h := add_left_cancel (congrArg Subtype.val equal)
          apply Subtype.ext
          exact congrArg (fun w => w.val) (E.symm.injective h)
        · rintro ⟨a,ha⟩
          obtain ⟨k,hk⟩ := (reachable a).mp ha
          exact ⟨k,Subtype.ext hk⟩)
    change (∑ a : Fin input.1 → G, read (encode a)) = _
    rw [← Finset.sum_filter_ne_zero]
    rw [Finset.sum_subtype (p := fun a => read (encode a) ≠ 0)
      (Finset.univ.filter fun a : Fin input.1 → G => read (encode a) ≠ 0)
      (fun a => by simp) (fun a => read (encode a))]
    rw [← eqv.sum_comp _]
    change (∑ k : K, read (encode (base+linear k))) = _
    simp only [rescale,Finset.mul_sum]
    apply Finset.sum_congr
    · ext
      simp only [Finset.mem_univ]
    · intros
      rfl

end SymPlGH.Bridge.FixedAffineProductPresentation
