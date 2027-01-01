module

public import SymPlGH.Paper.FormHardnessRestrictComponents

/-!
# Restriction of an insertable list to a part

The general form of pinning at one vertex (Lemma 18.6). Let
`C` be a set of colours such that no binary of an insertable list, at any
of its placements, joins a colour of `C` to a colour outside `C`; this is
the case for each part of a partition of the colours between whose parts
all the binaries vanish. Then the same list, with every tag domain cut down
to `C`, is insertable: its typed plane problem reduces to the original one.

* `restrictConnectedQuery` (in `FormHardnessRestrictConnected`): on
  connected inputs, the restricted value is a fixed linear combination of
  values of the original language on the input with fixed probes glued at
  one vertex.
* `restrictQuery`: the same on all inputs, the input split into its
  connected components.
* `PaidLabels.restrictConnected`, `PaidLabels.restrict`,
  `PaidLabels.restrictPart`: the forms for a paid typed language.
-/

@[expose] public section

noncomputable section

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Reduction.Exact SymPlGH.Structure.Rectangular

namespace SymPlGH.Paper.FormHardness

variable {bt ut dt q dimension : ℕ} {K Q W : Type} [Field K] [Algebra ℚ K]
variable {qbits : SymPlGH.BitEncoding Q} {wbits : SymPlGH.BitEncoding W} {oracle : Q → W}

/-- **Restriction to a closed set of colours.** If a typed language has a
costed finite query to an oracle, and no binary label, at any of its
placements, joins a colour of `C` to a colour outside `C`, then the same
language with every tag domain cut down to `C` has one too. -/
def restrictQuery (basis : Module.Basis (Fin dimension) ℚ K)
    (B : Fin bt → Fin dt → Fin dt → Prop) (T : Fin ut → Fin dt → Prop)
    (M : Fin bt → Matrix (Fin q) (Fin q) K) (U : Fin ut → Fin q → K) (D : Fin dt → Set (Fin q))
    (C : Set (Fin q))
    (closed : ∀ i s t, B i s t → ∀ x ∈ D s, ∀ y ∈ D t, M i x y ≠ 0 → (x ∈ C ↔ y ∈ C))
    (available : MixedCode.DomainProductQuery basis M U (fun _ => 1) D B T qbits wbits oracle) :
    MixedCode.DomainProductQuery basis M U (fun _ => 1) (fun s => D s ∩ C) B T qbits wbits oracle :=
  available.comp ((restrictConnectedQuery basis B T M U D C closed).comp
    (componentQuery basis B T M U (fun s => D s ∩ C)))

end SymPlGH.Paper.FormHardness

namespace SymPlGH.Structure.Rectangular.PaidLabels

open SymPlGH.Paper.FormHardness

variable {hostColours q dt : ℕ} {P : Presentation hostColours} {F : ExactFieldPresentation}
  {D : Fin dt → Set (Fin q)}

/-- **Pinning at one vertex, for an insertable list.** Let no binary of the
list `L`, at any of its placements, join a colour of `C` to a colour
outside `C`. Then the value of a connected typed plane graph over `L`, with
every tag domain cut down to `C`, is computed by a costed finite query of
the public problem of `P`. -/
def restrictConnected (L : PaidLabels P F D) (C : Set (Fin q))
    (closed : ∀ i s t, L.Bp i s t → ∀ x ∈ D s, ∀ y ∈ D t, L.M i x y ≠ 0 → (x ∈ C ↔ y ∈ C)) :
    StructuredFiniteQuery
      (SymPlGH.BitEncoding.restrict MixedCode.encoding.toFinEncoding (ConnectedInput L.Bp L.T))
      publicInputBits.toFinEncoding (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding
      (fun g : {g // ConnectedInput L.Bp L.T g} =>
        totalEvaluation L.M (extendedUnaries L.U (fun s => D s ∩ C)) (fun _ => 1) g.val)
      (value P) :=
  L.query.comp (restrictConnectedQuery F.planarHomBasis L.Bp L.T L.M L.U D C closed)

/-- **Restriction of an insertable list to a closed set of colours.** If no
binary of `L`, at any of its placements, joins a colour of `C` to a colour
outside `C`, the same labels with every tag domain cut down to `C` form an
insertable list. -/
def restrict (L : PaidLabels P F D) (C : Set (Fin q))
    (closed : ∀ i s t, L.Bp i s t → ∀ x ∈ D s, ∀ y ∈ D t, L.M i x y ≠ 0 → (x ∈ C ↔ y ∈ C)) :
    PaidLabels P F (fun s => D s ∩ C) :=
  ⟨L.b, L.M, L.Bp, L.u, L.U, L.T,
    restrictQuery F.planarHomBasis L.Bp L.T L.M L.U D C closed L.query⟩

variable (L : PaidLabels P F D) (C : Set (Fin q))
  (closed : ∀ i s t, L.Bp i s t → ∀ x ∈ D s, ∀ y ∈ D t, L.M i x y ≠ 0 → (x ∈ C ↔ y ∈ C))

@[simp] theorem restrict_b : (L.restrict C closed).b = L.b := rfl
@[simp] theorem restrict_M : (L.restrict C closed).M = L.M := rfl
@[simp] theorem restrict_Bp : (L.restrict C closed).Bp = L.Bp := rfl
@[simp] theorem restrict_u : (L.restrict C closed).u = L.u := rfl
@[simp] theorem restrict_U : (L.restrict C closed).U = L.U := rfl
@[simp] theorem restrict_T : (L.restrict C closed).T = L.T := rfl

/-- The restricted list keeps every label of `L` with its placements. -/
theorem holds_restrict {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt} (h : L.Holds N s t) :
    (L.restrict C closed).Holds N s t := h

/-- **Restriction to a part.** If every binary of `L` vanishes between
different parts of a partition `block` of the colours, then for every part
`β` the same labels with every tag domain cut down to `β` form an
insertable list. -/
def restrictPart {ι : Type} (block : Fin q → ι)
    (vanish : ∀ i x y, block x ≠ block y → L.M i x y = 0) (β : ι) :
    PaidLabels P F (fun s => D s ∩ {x | block x = β}) :=
  L.restrict {x | block x = β} (by
    intro i s t _ x _ y _ nonzero
    have same : block x = block y := by
      by_contra different
      exact nonzero (vanish i x y different)
    show block x = β ↔ block y = β
    rw [same])

end SymPlGH.Structure.Rectangular.PaidLabels
