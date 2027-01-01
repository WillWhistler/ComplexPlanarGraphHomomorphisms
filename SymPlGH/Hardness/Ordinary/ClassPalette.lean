module

public import SymPlGH.Hardness.Ordinary.GradedLibrary
public import SymPlGH.Problem.SymmetricUnaryPayment
public import SymPlGH.Problem.Source.SourceDomainFieldBatch
public import SymPlGH.Problem.Source.SourceDomainBinaryProductBatch
public import SymPlGH.Statement.PlanarCountingExactFieldExtension
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate

/-!
# Class palettes of an ordinary sheet

Section 18. A class palette of
a presentation `P` with lift `L` is a finite typed mixed language over an
exact overfield of the field of `P`, containing the physical edge of `P`
on one full colour domain, together with a costed reduction of its
evaluation to the public problem of `P` (`DomainProductQuery`). A palette
carries a physical binary when one of its labels placed on the full
domain has that table, and carries a class matrix `R` when it carries the
pullback `R(i(x), i(y))`.

Every palette extends to one whose field contains finitely many given
algebraic numbers (`exists_extendConstants`), and to one carrying any
table that is product-compatible with a carried table and vanishes where
it vanishes (`exists_appendCompatible`); in particular any nonzero
algebraic multiple of a carried table (`exists_smul`). Both extensions
keep every carried table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FiniteLanguageAliases
open PlanarHom.ProductCompatibility
open scoped Classical

variable {q : ℕ}

/-- **A class palette** of `P`: a typed mixed language over an exact
overfield, with the physical edge on a full domain, reducing to the
public problem of `P`. -/
structure ClassPalette (P : Presentation q) where
  F : ExactFieldPresentation
  lift : P.field.K →ₐ[ℚ] F.K
  lift_qbar : ∀ x, F.intoQbar (lift x) = P.field.intoQbar x
  b : ℕ
  u : ℕ
  dt : ℕ
  M : Fin b → Matrix (Fin q) (Fin q) F.K
  U : Fin u → Fin q → F.K
  dom : Fin dt → Set (Fin q)
  B : Fin b → Fin dt → Fin dt → Prop
  T : Fin u → Fin dt → Prop
  tag : Fin dt
  full : dom tag = Set.univ
  access : Nonempty (DomainProductQuery F.planarHomBasis M U (fun _ => 1) dom B T
    publicInputBits.toFinEncoding (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
    (value P))

namespace ClassPalette

variable {P : Presentation q} (Pal : ClassPalette P)

/-- The palette carries the physical table `A` (read in `Qbar`) on its
full domain. -/
def Carries (A : Matrix (Fin q) (Fin q) Qbar) : Prop :=
  ∃ l, Pal.B l Pal.tag Pal.tag ∧ ∀ x y, Pal.F.intoQbar (Pal.M l x y) = A x y

/-- One palette extends another when it carries every table the other
carries. -/
def Extends (Pal' : ClassPalette P) : Prop :=
  ∀ A, Pal.Carries A → Pal'.Carries A

/-- Every class palette extends itself. -/
theorem Extends.refl : Pal.Extends Pal := fun _ h => h

/-- Extension of class palettes is transitive. -/
theorem Extends.trans {Pal₀ Pal' Pal'' : ClassPalette P} (h : Pal₀.Extends Pal')
    (h' : Pal'.Extends Pal'') : Pal₀.Extends Pal'' := fun A hA => h' A (h A hA)

end ClassPalette

/-- **The initial palette**: the public edge on one full domain. -/
def initialPalette (P : Presentation q) : ClassPalette P where
  F := P.field
  lift := AlgHom.id ℚ P.field.K
  lift_qbar _ := rfl
  b := 1
  u := 0
  dt := 1
  M := fun _ => P.interaction.table
  U := Fin.elim0
  dom := symmetricFullDomain q
  B := SymmetricPlacement
  T := NoUnaryPlacement
  tag := 0
  full := rfl
  access := ⟨symmetricDomainProductQuery P⟩

/-- The initial palette carries the edge. -/
theorem initialPalette_carries_edge (P : Presentation q) :
    (initialPalette P).Carries (fun x y => P.field.intoQbar (P.interaction.table x y)) :=
  ⟨(0 : Fin 1), trivial, fun _ _ => rfl⟩

namespace ClassPalette

variable {P : Presentation q}

/-- **Extending the field** of a palette by finitely many algebraic
numbers keeps every carried table. -/
theorem exists_extendConstants (Pal : ClassPalette P) (S : Finset Qbar) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧
      ∀ s ∈ S, ∃ k : Pal'.F.K, Pal'.F.intoQbar k = s := by
  obtain ⟨access⟩ := Pal.access
  let E := Pal.F.extendFiniteQbarConstants S
  let embed : Pal.F.K →ₐ[ℚ] E.K := Pal.F.intoExtendedQbarField S
  have source := access.comp (domainFieldMapStructuredFiniteQuery Pal.F.planarHomBasis
    E.planarHomBasis embed Pal.M Pal.U (fun _ => 1) Pal.dom Pal.B Pal.T)
  have one : (fun _ : Fin q => embed (1 : Pal.F.K)) = fun _ => (1 : E.K) :=
    funext fun _ => map_one embed
  rw [one] at source
  refine ⟨{ F := E, lift := embed.comp Pal.lift,
             lift_qbar := fun x =>
               (Pal.F.extendFiniteQbarConstants_intoQbar S _).trans (Pal.lift_qbar x),
             b := Pal.b, u := Pal.u, dt := Pal.dt,
             M := fun l x y => embed (Pal.M l x y), U := fun l x => embed (Pal.U l x),
             dom := Pal.dom, B := Pal.B, T := Pal.T, tag := Pal.tag, full := Pal.full,
             access := ⟨source⟩ }, ?_, ?_⟩
  · rintro A ⟨l, hl, read⟩
    exact ⟨l, hl, fun x y => (Pal.F.extendFiniteQbarConstants_intoQbar S _).trans (read x y)⟩
  · intro s hs
    exact ⟨⟨s, Pal.F.constant_mem_extendedQbarField S s hs⟩, rfl⟩

/-- **Appending a product-compatible table** placed on the full domain:
a table that vanishes where a carried label vanishes and has product
maps from it. -/
theorem exists_appendCompatible (Pal : ClassPalette P) (old : Fin Pal.b)
    (placed : Pal.B old Pal.tag Pal.tag) (N : Matrix (Fin q) (Fin q) Pal.F.K)
    (hzero : ∀ i j, Pal.M old i j = 0 → N i j = 0)
    (hproducts : HasProductMaps (fun p : Fin q × Fin q => Pal.M old p.1 p.2)
      (fun p : Fin q × Fin q => N p.1 p.2)) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧
      Pal'.Carries (fun x y => Pal.F.intoQbar (N x y)) := by
  obtain ⟨access⟩ := Pal.access
  let policy (x y : Fin Pal.dt) := x = Pal.tag ∧ y = Pal.tag
  have step := domainBinaryAppendProductStructuredFiniteQuery Pal.F.planarHomBasis Pal.M Pal.U
    (fun _ => 1) Pal.dom Pal.B Pal.T policy N old
    (by rintro x y ⟨rfl, rfl⟩; exact placed) hzero hproducts
  refine ⟨{ F := Pal.F, lift := Pal.lift, lift_qbar := Pal.lift_qbar,
             b := Pal.b + 1, u := Pal.u, dt := Pal.dt,
             M := appendOne Pal.M N, U := Pal.U, dom := Pal.dom, B := appendOne Pal.B policy,
             T := Pal.T, tag := Pal.tag, full := Pal.full, access := ⟨access.comp step⟩ }, ?_, ?_⟩
  · rintro A ⟨l, hl, read⟩
    refine ⟨Fin.castAdd 1 l, ?_, fun x y => ?_⟩
    · simpa only [appendOne_old] using hl
    · simpa only [appendOne_old] using read x y
  · refine ⟨Fin.last Pal.b, ?_, fun x y => ?_⟩
    · simp only [appendOne_aux, policy, and_self]
    · simp only [appendOne_aux]

/-- A nonzero multiple of a table has product maps from it. -/
theorem hasProductMaps_smul {S K : Type} [Field K] (A : S → K) (c : K) :
    HasProductMaps A (fun i => c * A i) := by
  intro m _
  refine ⟨fun p => c ^ m * p.val, ?_⟩
  intro xs length _
  simp only [List.prod_map_mul, List.map_const', List.prod_replicate, length]

/-- **Scaling a carried table** by a nonzero algebraic number. -/
theorem exists_smul (Pal : ClassPalette P) {A : Matrix (Fin q) (Fin q) Qbar}
    (hA : Pal.Carries A) (c : Qbar) :
    ∃ Pal' : ClassPalette P, Pal.Extends Pal' ∧ Pal'.Carries (c • A) := by
  obtain ⟨Pal₁, ext₁, hc⟩ := Pal.exists_extendConstants {c}
  obtain ⟨k, hk⟩ := hc c (Finset.mem_singleton_self c)
  obtain ⟨l, hl, read⟩ := ext₁ A hA
  obtain ⟨Pal₂, ext₂, carries⟩ := Pal₁.exists_appendCompatible l hl
    (fun x y => k * Pal₁.M l x y) (fun i j h => by simp only [h, mul_zero])
    (hasProductMaps_smul (fun p : Fin q × Fin q => Pal₁.M l p.1 p.2) k)
  refine ⟨Pal₂, ext₁.trans ext₂, ?_⟩
  have e : (c • A) = fun x y => Pal₁.F.intoQbar (k * Pal₁.M l x y) := by
    ext x y
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, hk, read]
  rw [e]
  exact carries

end ClassPalette

end SymPlGH.Hardness.Ordinary
