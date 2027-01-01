module

public import Mathlib

/-!
# Finitely many commuting idempotents

An idempotent splits the space into its range and kernel.
Every commuting idempotent restricts to both pieces, and the
restrictions determine the map. Induction on dimension proves
finiteness without choosing simultaneous eigenvectors.
-/

@[expose] public section

namespace SymPlGH

private theorem finite_restriction_properties
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S : Set (Module.End K V)} (U : Submodule K V)
    (preserves : ∀ f : S, ∀ v ∈ U, f.1 v ∈ U)
    (idempotents : ∀ f ∈ S, IsIdempotentElem f)
    (commute : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    (∀ f ∈ Set.range (fun p : S => p.1.restrict (preserves p)), IsIdempotentElem f) ∧
    (∀ f ∈ Set.range (fun p : S => p.1.restrict (preserves p)),
      ∀ g ∈ Set.range (fun p : S => p.1.restrict (preserves p)), Commute f g) := by
  constructor
  · rintro _ ⟨f, rfl⟩
    ext v : 1
    apply Subtype.ext
    exact LinearMap.congr_fun (idempotents f.1 f.2).eq v.1
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    ext v : 1
    apply Subtype.ext
    exact LinearMap.congr_fun (commute f.1 f.2 g.1 g.2).eq v.1

/-- Every pairwise commuting family of idempotent endomorphisms
of a finite-dimensional vector space is finite. -/
theorem finite_commuting_idempotents
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (S : Set (Module.End K V))
    (idempotents : ∀ f ∈ S, IsIdempotentElem f)
    (commute : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    S.Finite := by
  classical
  by_cases h : ∃ e ∈ S, e ≠ 0 ∧ e ≠ 1
  · obtain ⟨e, he, nonzero, nonone⟩ := h
    have ei (v : V) : e (e v) = e v := LinearMap.congr_fun (idempotents e he).eq v
    have commutes (p : S) (v : V) : e (p.1 v) = p.1 (e v) :=
      LinearMap.congr_fun (commute e he p.1 p.2).eq v
    let R := LinearMap.range e
    let N := LinearMap.ker e
    have rProper : R ≠ ⊤ := by
      intro h
      apply nonone
      ext v
      obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.mp h v
      exact ei u
    have nProper : N ≠ ⊤ := fun h => nonzero (LinearMap.ker_eq_top.mp h)
    have rSmall : Module.finrank K R < Module.finrank K V := Submodule.finrank_lt rProper
    have nSmall : Module.finrank K N < Module.finrank K V := Submodule.finrank_lt nProper
    have rKeep (p : S) : ∀ v ∈ R, p.1 v ∈ R := by
      intro v hv
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hv
      exact LinearMap.mem_range.mpr ⟨p.1 u, commutes p u⟩
    have nKeep (p : S) : ∀ v ∈ N, p.1 v ∈ N := by
      intro v hv
      apply LinearMap.mem_ker.mpr
      rw [commutes, LinearMap.mem_ker.mp hv, map_zero]
    let toRange (p : S) : Module.End K R := p.1.restrict (rKeep p)
    let toKernel (p : S) : Module.End K N := p.1.restrict (nKeep p)
    have rLaws := finite_restriction_properties R rKeep idempotents commute
    have nLaws := finite_restriction_properties N nKeep idempotents commute
    have rFinite : (Set.range toRange).Finite :=
      finite_commuting_idempotents (Set.range toRange) rLaws.1 rLaws.2
    have nFinite : (Set.range toKernel).Finite :=
      finite_commuting_idempotents (Set.range toKernel) nLaws.1 nLaws.2
    let compress (p : S) : Set.range toRange × Set.range toKernel :=
      (⟨toRange p, Set.mem_range_self p⟩, ⟨toKernel p, Set.mem_range_self p⟩)
    have inj : Function.Injective compress := by
      intro p q eq
      have rEq : toRange p = toRange q :=
        congrArg (fun x : Set.range toRange × Set.range toKernel => x.1.1) eq
      have nEq : toKernel p = toKernel q :=
        congrArg (fun x : Set.range toRange × Set.range toKernel => x.2.1) eq
      apply Subtype.ext
      ext v
      let vr : R := ⟨e v, LinearMap.mem_range.mpr ⟨v, rfl⟩⟩
      let vn : N := ⟨v - e v, LinearMap.mem_ker.mpr (by rw [map_sub, ei, sub_self])⟩
      have sum : vr.1 + vn.1 = v := by
        change e v + (v - e v) = v
        abel
      have left : p.1 vr.1 = q.1 vr.1 :=
        congrArg Subtype.val (LinearMap.congr_fun rEq vr)
      have right : p.1 vn.1 = q.1 vn.1 :=
        congrArg Subtype.val (LinearMap.congr_fun nEq vn)
      rw [← sum, map_add, map_add, left, right]
    let _ : Finite (Set.range toRange) := rFinite.to_subtype
    let _ : Finite (Set.range toKernel) := nFinite.to_subtype
    let _ : Finite S := Finite.of_injective compress inj
    exact Set.toFinite S
  · apply (Set.toFinite ({0,1} : Set (Module.End K V))).subset
    intro e he
    by_cases zero : e = 0
    · exact Or.inl zero
    · right
      by_contra ne
      exact h ⟨e, he, zero, ne⟩
termination_by Module.finrank K V
decreasing_by
  · exact rSmall
  · exact nSmall

open scoped Matrix

/-- Matrix coordinates of a commuting idempotent family. -/
theorem finite_commuting_matrix_idempotents
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (S : Set (Matrix I I K))
    (idempotents : ∀ f ∈ S, IsIdempotentElem f)
    (commute : ∀ f ∈ S, ∀ g ∈ S, Commute f g) :
    S.Finite := by
  let e : Matrix I I K ≃ₐ[K] Module.End K (I → K) := Matrix.toLinAlgEquiv'
  apply (finite_commuting_idempotents (e '' S) _ _).of_finite_image e.injective.injOn
  · rintro _ ⟨f, hf, rfl⟩
    change e f * e f = e f
    exact (e.map_mul f f).symm.trans (congrArg e (idempotents f hf).eq)
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    change e f * e g = e g * e f
    calc
      e f * e g = e (f * g) := (e.map_mul f g).symm
      _ = e (g * f) := congrArg e (commute f hf g hg).eq
      _ = e g * e f := e.map_mul g f

end SymPlGH
