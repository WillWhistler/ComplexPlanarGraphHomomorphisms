module

public import SymPlGH.Paper.NormalForm.HardnessWitness
public import SymPlGH.Paper.ProcedureForward

/-!
# Carrying a normal form through purification: the correspondences

The proof of Theorem B carries a factorisation of the block without magnitudes
back to the block, and a normal form of the block forward to its purification.
The library builds both forms; this file states what the constructions keep.

*Back to the block.* For a passing ordinary run of the structural reduction
(a purification `B` of the block `A`, a lift of `B` and a reduced ordinary
presentation `G` of the lift), the normal form `ordinaryComplexForm` of `A`
has the bit vectors, indices, Hadamard factor and phases of the presentation:
the bit vector and index of a colour are the word and core label of its chosen
copy in the lift, the Hadamard factor is the core of the presentation and the
phase of a colour is the phase of that copy. Its scalar and couplings are the
images of those of the presentation under the map `J` back from the
purification to the block, and the magnitude of a colour is the image under
`J` of the inverse of its endpoint factor in the lift
(`ordinaryComplexForm_correspondence`). Read over the algebraic numbers
(`ordinaryRunForm`) the same holds through the embedding, with the magnitudes
divided by the first one and the scalar multiplied by its square
(`ordinaryRunForm_correspondence`). Both hold for every reduced ordinary presentation of a
lift of a purification by admissible multiplicities, in particular of the block without
magnitudes (Lemma 25.6(i): `ordinaryComplexForm_correspondenceWith`,
`ordinaryRunForm_correspondenceWith`), of which the statements for runs are instances.

*Forward to the purification.* A normal form `F` of a block `A` and a
purification `B` of `A` give a normal form of `B` with the same colours, bit
vectors, indices, twin numbers and Hadamard factor, positive rational
magnitudes, and phases that differ from those of `F` by roots of unity
depending only on the magnitude of the twin; and the matrix obtained from `B`
by dividing each entry by the magnitudes of its row and its column has a
normal form with the same data in which every magnitude is one
(`NormalForm.forwardForm_correspondence`, `NormalForm.carryForward`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Structure.Grid SymPlGH.Paper.Formula
  SymPlGH.Paper.Choices
open scoped BigOperators

/-! ### Two normal forms with the same shape -/

/-- The relabelling of the colour triples along equal numbers of bits,
indices and twins. -/
def tripleCongr {b b' o o' t t' : ℕ} (hb : b' = b) (ho : o' = o) (ht : t' = t) :
    (Fin b' → Fin 2) × Fin o' × Fin t' ≃ (Fin b → Fin 2) × Fin o × Fin t :=
  (Equiv.arrowCongr (finCongr hb) (Equiv.refl _)).prodCongr ((finCongr ho).prodCongr (finCongr ht))

/-- **Two normal forms with the same shape**: the same numbers of bits,
indices and twins, every colour with the same bit vector, index and twin
number, and the same Hadamard factor. -/
def NormalForm.SameShape {K X : Type} [Field K] {A B : X → X → K} (F : NormalForm A)
    (F' : NormalForm B) : Prop :=
  ∃ (hb : F'.bits = F.bits) (ho : F'.order = F.order) (ht : F'.twins = F.twins),
    (∀ x, F.colour x = tripleCongr hb ho ht (F'.colour x)) ∧
      ∀ a b, F'.hadamard a b = F.hadamard (finCongr ho a) (finCongr ho b)

/-! ### Back to the block: the form of a passing ordinary run -/

section BackWith

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (hP : IsPurification A B)
  (pass : ProfileLaws B) (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table)
  (ord : G.IsOrdinary) (red : G.Reduced)
  (SF : ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word (ordinaryShoreRunWith hA hP pass L hq G).index
    (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ)

/-- **The normal form of a reduced ordinary presentation of a lift by admissible
multiplicities has the data of the presentation** (Lemma 25.6(i), for every admissible copy
map). The bit vector and the index of each colour are the word and
the core label of its chosen copy in the lift, its magnitude is the image
under the map back of the inverse of its endpoint factor, and its phase is the
phase of that copy; the Hadamard factor is the core of the presentation; the
scalar and the couplings are the images under the map back of the scalar and
the couplings of the presentation. -/
theorem ordinaryComplexForm_correspondenceWith :
    (∀ x, ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).1 =
          (ordinaryShoreRunWith hA hP pass L hq G).word x ∧
        ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).2.1 =
          (ordinaryShoreRunWith hA hP pass L hq G).index x ∧
        (ordinaryComplexFormWith hA hP pass L hq G ord red SF).magnitude
            ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).2.2 =
          (ordinaryShoreRunWith hA hP pass L hq G).μ x ∧
        (ordinaryComplexFormWith hA hP pass L hq G ord red SF).phase
            ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).1
            ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).2.1
            ((ordinaryComplexFormWith hA hP pass L hq G ord red SF).colour x).2.2 =
          (ordinaryShoreRunWith hA hP pass L hq G).θ x) ∧
      (∀ a b, (ordinaryComplexFormWith hA hP pass L hq G ord red SF).hadamard a b =
        (ordinaryShoreRunWith hA hP pass L hq G).G.core ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm a)
          ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm b)) ∧
      (ordinaryComplexFormWith hA hP pass L hq G ord red SF).scale =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          (ordinaryShoreRunWith hA hP pass L hq G).G.scale ∧
      ∀ j, (ordinaryComplexFormWith hA hP pass L hq G ord red SF).coupling j =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          ((ordinaryShoreRunWith hA hP pass L hq G).G.axis ((ordinaryShoreRunWith hA hP pass L hq G).eA.symm j)) :=
  ⟨fun x => ⟨SF.colour_word x, SF.colour_index x, SF.magnitude_colour x, SF.phase_colour x⟩,
    fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- The magnitude of a colour in the form of the run is the image under the
map back of the inverse of its endpoint factor in the lift. -/
theorem ordinaryShoreRun_μWith (x : Fin q) :
    (ordinaryShoreRunWith hA hP pass L hq G).μ x =
      (transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
        ((ordinaryShoreRunWith hA hP pass L hq G).w x))⁻¹ := rfl

/-- The bit vector of a colour is the word of its chosen copy, its index the
core label of that copy, and its phase the phase of that copy. -/
theorem ordinaryShoreRun_labelsWith (x : Fin q) :
    (ordinaryShoreRunWith hA hP pass L hq G).word x = (ordinaryShoreRunWith hA hP pass L hq G).wordBits
        ((ordinaryShoreRunWith hA hP pass L hq G).G.leftWord ((ordinaryShoreRunWith hA hP pass L hq G).ι x)) ∧
      (ordinaryShoreRunWith hA hP pass L hq G).index x = (ordinaryShoreRunWith hA hP pass L hq G).eC
        ((ordinaryShoreRunWith hA hP pass L hq G).G.leftCore ((ordinaryShoreRunWith hA hP pass L hq G).ι x)) ∧
      (ordinaryShoreRunWith hA hP pass L hq G).θ x =
        (ordinaryShoreRunWith hA hP pass L hq G).G.leftPhase ((ordinaryShoreRunWith hA hP pass L hq G).ι x) :=
  ⟨rfl, rfl, rfl⟩

end BackWith

section Back

variable {q : ℕ} {A : Fin q → Fin q → ℂ} (hA : ∀ x y, A x y ≠ 0) (R : OrdinaryRun A)
  (pass : ProfileLaws R.B) (hq : 0 < q) (G : GridPresentation R.lift.table) (ord : G.IsOrdinary)
  (red : G.Reduced)
  (SF : ShoreForm (ordinaryShoreRun hA R pass hq G).word (ordinaryShoreRun hA R pass hq G).index
    (ordinaryShoreRun hA R pass hq G).μ (ordinaryShoreRun hA R pass hq G).θ)

/-- **The normal form of a passing ordinary run has the data of the
presentation.** The bit vector and the index of each colour are the word and
the core label of its chosen copy in the lift, its magnitude is the image
under the map back of the inverse of its endpoint factor, and its phase is the
phase of that copy; the Hadamard factor is the core of the presentation; the
scalar and the couplings are the images under the map back of the scalar and
the couplings of the presentation. -/
theorem ordinaryComplexForm_correspondence :
    (∀ x, ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).1 =
          (ordinaryShoreRun hA R pass hq G).word x ∧
        ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).2.1 =
          (ordinaryShoreRun hA R pass hq G).index x ∧
        (ordinaryComplexForm hA R pass hq G ord red SF).magnitude
            ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).2.2 =
          (ordinaryShoreRun hA R pass hq G).μ x ∧
        (ordinaryComplexForm hA R pass hq G ord red SF).phase
            ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).1
            ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).2.1
            ((ordinaryComplexForm hA R pass hq G ord red SF).colour x).2.2 =
          (ordinaryShoreRun hA R pass hq G).θ x) ∧
      (∀ a b, (ordinaryComplexForm hA R pass hq G ord red SF).hadamard a b =
        (ordinaryShoreRun hA R pass hq G).G.core ((ordinaryShoreRun hA R pass hq G).eC.symm a)
          ((ordinaryShoreRun hA R pass hq G).eC.symm b)) ∧
      (ordinaryComplexForm hA R pass hq G ord red SF).scale =
        transport (ordinaryShoreRun hA R pass hq G).T.π (ordinaryShoreRun hA R pass hq G).T.γ
          (ordinaryShoreRun hA R pass hq G).G.scale ∧
      ∀ j, (ordinaryComplexForm hA R pass hq G ord red SF).coupling j =
        transport (ordinaryShoreRun hA R pass hq G).T.π (ordinaryShoreRun hA R pass hq G).T.γ
          ((ordinaryShoreRun hA R pass hq G).G.axis ((ordinaryShoreRun hA R pass hq G).eA.symm j)) :=
  ⟨fun x => ⟨SF.colour_word x, SF.colour_index x, SF.magnitude_colour x, SF.phase_colour x⟩,
    fun _ _ => rfl, rfl, fun _ => rfl⟩

/-- The magnitude of a colour in the form of the run is the image under the
map back of the inverse of its endpoint factor in the lift. -/
theorem ordinaryShoreRun_μ (x : Fin q) :
    (ordinaryShoreRun hA R pass hq G).μ x =
      (transport (ordinaryShoreRun hA R pass hq G).T.π (ordinaryShoreRun hA R pass hq G).T.γ
        ((ordinaryShoreRun hA R pass hq G).w x))⁻¹ := rfl

/-- The bit vector of a colour is the word of its chosen copy, its index the
core label of that copy, and its phase the phase of that copy. -/
theorem ordinaryShoreRun_labels (x : Fin q) :
    (ordinaryShoreRun hA R pass hq G).word x = (ordinaryShoreRun hA R pass hq G).wordBits
        ((ordinaryShoreRun hA R pass hq G).G.leftWord ((ordinaryShoreRun hA R pass hq G).ι x)) ∧
      (ordinaryShoreRun hA R pass hq G).index x = (ordinaryShoreRun hA R pass hq G).eC
        ((ordinaryShoreRun hA R pass hq G).G.leftCore ((ordinaryShoreRun hA R pass hq G).ι x)) ∧
      (ordinaryShoreRun hA R pass hq G).θ x =
        (ordinaryShoreRun hA R pass hq G).G.leftPhase ((ordinaryShoreRun hA R pass hq G).ι x) :=
  ⟨rfl, rfl, rfl⟩

end Back

section BackQbarWith

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin q → Fin q → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (L : OrdinaryCopyLift B) (hq : 0 < q) (G : GridPresentation L.table) (ord : G.IsOrdinary)
  (red : G.Reduced)

/-- **Lemma 25.6(i) for every admissible copy map and every numbering of the rows.** The
normal form over the algebraic numbers of a reduced ordinary presentation of a lift by admissible multiplicities of a
purification has the data of the presentation, read through the embedding `ι`: the colours, bit
vectors and indices of `ordinaryComplexFormWith`; the images of its phases are the
phases of the chosen copies and the image of its Hadamard factor is the core
of the presentation; the images of its couplings are the images under the map
back of the couplings of the presentation; the images of its magnitudes are
the magnitudes of the complex form divided by the first one, and the image of
its scalar is the scalar of the complex form times the square of the first
magnitude. -/
theorem ordinaryRunFormOf_correspondence
    (SF : ShoreForm (ordinaryShoreRunWith hA hP pass L hq G).word
      (ordinaryShoreRunWith hA hP pass L hq G).index
      (ordinaryShoreRunWith hA hP pass L hq G).μ (ordinaryShoreRunWith hA hP pass L hq G).θ) :
    (∀ x, ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).1 =
          (ordinaryShoreRunWith hA hP pass L hq G).word x ∧
        ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).2.1 =
          (ordinaryShoreRunWith hA hP pass L hq G).index x ∧
        ι ((ordinaryRunFormOf hA hP pass L hq G ord red SF).phase
            ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).1
            ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).2.1
            ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).2.2) =
          (ordinaryShoreRunWith hA hP pass L hq G).θ x ∧
        ι ((ordinaryRunFormOf hA hP pass L hq G ord red SF).magnitude
            ((ordinaryRunFormOf hA hP pass L hq G ord red SF).colour x).2.2) =
          (ordinaryShoreRunWith hA hP pass L hq G).μ x /
            SF.magnitude
              (ordinaryComplexFormWith hA hP pass L hq G ord red SF).firstTwin) ∧
      (∀ a b, ι ((ordinaryRunFormOf hA hP pass L hq G ord red SF).hadamard a b) =
        (ordinaryShoreRunWith hA hP pass L hq G).G.core ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm a)
          ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm b)) ∧
      ι (ordinaryRunFormOf hA hP pass L hq G ord red SF).scale =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          (ordinaryShoreRunWith hA hP pass L hq G).G.scale *
          SF.magnitude
            (ordinaryComplexFormWith hA hP pass L hq G ord red SF).firstTwin ^ 2 ∧
      ∀ j, ι ((ordinaryRunFormOf hA hP pass L hq G ord red SF).coupling j) =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          ((ordinaryShoreRunWith hA hP pass L hq G).G.axis ((ordinaryShoreRunWith hA hP pass L hq G).eA.symm j)) := by
  have hroots := exists_preimage_of_isOfFinOrder ι
  obtain ⟨hcol, hcore, hscale, hcoup⟩ := ordinaryComplexForm_correspondenceWith hA hP pass L hq G ord red
    SF
  refine ⟨fun x => ?_, fun a b => ?_, ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hcol x
    refine ⟨h1, h2, ?_, ?_⟩
    · exact (NormalForm.map_pull_phase _ hroots ι.injective _ _ _).trans h4
    · refine ((ordinaryComplexFormWith hA hP pass L hq G ord red
        SF).map_pullMagnitude hroots _).trans ?_
      rw [← h3]
      rfl
  · exact (NormalForm.map_pull_hadamard _ hroots ι.injective a b).trans (hcore a b)
  · refine ((ordinaryComplexFormWith hA hP pass L hq G ord red
      SF).map_pullScale hroots).trans ?_
    rw [hscale]
    rfl
  · exact ((ordinaryComplexFormWith hA hP pass L hq G ord red
      SF).map_pullCoupling hroots j).trans (hcoup j)


/-- **Lemma 25.6(i) for every admissible copy map.** The normal form over the algebraic
numbers of a reduced ordinary presentation of a lift by admissible multiplicities of a
purification has the data of the presentation, read through the embedding `ι`: the colours, bit
vectors and indices of `ordinaryComplexFormWith`; the images of its phases are the
phases of the chosen copies and the image of its Hadamard factor is the core
of the presentation; the images of its couplings are the images under the map
back of the couplings of the presentation; the images of its magnitudes are
the magnitudes of the complex form divided by the first one, and the image of
its scalar is the scalar of the complex form times the square of the first
magnitude. -/
theorem ordinaryRunForm_correspondenceWith :
    (∀ x, ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).1 =
          (ordinaryShoreRunWith hA hP pass L hq G).word x ∧
        ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).2.1 =
          (ordinaryShoreRunWith hA hP pass L hq G).index x ∧
        ι ((ordinaryRunFormWith hA hP pass L hq G ord red).phase
            ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).1
            ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).2.1
            ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).2.2) =
          (ordinaryShoreRunWith hA hP pass L hq G).θ x ∧
        ι ((ordinaryRunFormWith hA hP pass L hq G ord red).magnitude
            ((ordinaryRunFormWith hA hP pass L hq G ord red).colour x).2.2) =
          (ordinaryShoreRunWith hA hP pass L hq G).μ x /
            (ordinaryShoreWith hA hP pass L hq G).magnitude
              (ordinaryComplexFormWith hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)).firstTwin) ∧
      (∀ a b, ι ((ordinaryRunFormWith hA hP pass L hq G ord red).hadamard a b) =
        (ordinaryShoreRunWith hA hP pass L hq G).G.core ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm a)
          ((ordinaryShoreRunWith hA hP pass L hq G).eC.symm b)) ∧
      ι (ordinaryRunFormWith hA hP pass L hq G ord red).scale =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          (ordinaryShoreRunWith hA hP pass L hq G).G.scale *
          (ordinaryShoreWith hA hP pass L hq G).magnitude
            (ordinaryComplexFormWith hA hP pass L hq G ord red (ordinaryShoreWith hA hP pass L hq G)).firstTwin ^ 2 ∧
      ∀ j, ι ((ordinaryRunFormWith hA hP pass L hq G ord red).coupling j) =
        transport (ordinaryShoreRunWith hA hP pass L hq G).T.π (ordinaryShoreRunWith hA hP pass L hq G).T.γ
          ((ordinaryShoreRunWith hA hP pass L hq G).G.axis ((ordinaryShoreRunWith hA hP pass L hq G).eA.symm j)) :=
  ordinaryRunFormOf_correspondence hA hP pass L hq G ord red _

/-- **Lemma 25.6(i) with the magnitudes of `B`.** With a row `x₀` of least level first, the
image of the magnitude of each colour of the normal form is the image under the map back of the
magnitude `ρ(x)` of `B`. -/
theorem ordinaryRunFormAt_magnitude (x₀ : Fin q) (hmin : rowLevel B x₀ = Magnitudes.minRowLevel B)
    (x : Fin q) :
    ι ((ordinaryRunFormAt hA hP pass L hq G ord red x₀).magnitude
        ((ordinaryRunFormAt hA hP pass L hq G ord red x₀).colour x).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ
        ((Magnitudes.magnitude B x : ℝ) : ℂ) := by
  have hroots := exists_preimage_of_isOfFinOrder ι
  refine ((ordinaryComplexFormWith hA hP pass L hq G ord red
    (ordinaryShoreAt hA hP pass L hq G x₀)).map_pullMagnitude hroots _).trans
    (Eq.trans ?_ ((ordinaryShoreRunWith hA hP pass L hq G).μ_div_μ_min
      (ordinaryShoreRunWith_norm hA hP pass L hq G) x₀ hmin x))
  exact congrArg₂ (· / ·) ((ordinaryShoreAt hA hP pass L hq G x₀).magnitude_colour x)
    ((ordinaryShoreRunWith hA hP pass L hq G).shoreFormAt_magnitude x₀)

end BackQbarWith

section BackQbar

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  (R : OrdinaryRun fun x y => ι (A x y)) (pass : ProfileLaws R.B) (hq : 0 < q)
  (G : GridPresentation R.lift.table) (ord : G.IsOrdinary) (red : G.Reduced)

/-- **The normal form of a passing run over the algebraic numbers has the
data of the presentation**, read through the embedding `ι`: the colours, bit
vectors and indices of `ordinaryComplexForm`; the images of its phases are the
phases of the chosen copies and the image of its Hadamard factor is the core
of the presentation; the images of its couplings are the images under the map
back of the couplings of the presentation; the images of its magnitudes are
the magnitudes of the complex form divided by the first one, and the image of
its scalar is the scalar of the complex form times the square of the first
magnitude. -/
theorem ordinaryRunForm_correspondence :
    (∀ x, ((ordinaryRunForm hA R pass hq G ord red).colour x).1 =
          (ordinaryShoreRun hA R pass hq G).word x ∧
        ((ordinaryRunForm hA R pass hq G ord red).colour x).2.1 =
          (ordinaryShoreRun hA R pass hq G).index x ∧
        ι ((ordinaryRunForm hA R pass hq G ord red).phase
            ((ordinaryRunForm hA R pass hq G ord red).colour x).1
            ((ordinaryRunForm hA R pass hq G ord red).colour x).2.1
            ((ordinaryRunForm hA R pass hq G ord red).colour x).2.2) =
          (ordinaryShoreRun hA R pass hq G).θ x ∧
        ι ((ordinaryRunForm hA R pass hq G ord red).magnitude
            ((ordinaryRunForm hA R pass hq G ord red).colour x).2.2) =
          (ordinaryShoreRun hA R pass hq G).μ x /
            (ordinaryShore hA R pass hq G).magnitude
              (ordinaryComplexForm hA R pass hq G ord red (ordinaryShore hA R pass hq G)).firstTwin) ∧
      (∀ a b, ι ((ordinaryRunForm hA R pass hq G ord red).hadamard a b) =
        (ordinaryShoreRun hA R pass hq G).G.core ((ordinaryShoreRun hA R pass hq G).eC.symm a)
          ((ordinaryShoreRun hA R pass hq G).eC.symm b)) ∧
      ι (ordinaryRunForm hA R pass hq G ord red).scale =
        transport (ordinaryShoreRun hA R pass hq G).T.π (ordinaryShoreRun hA R pass hq G).T.γ
          (ordinaryShoreRun hA R pass hq G).G.scale *
          (ordinaryShore hA R pass hq G).magnitude
            (ordinaryComplexForm hA R pass hq G ord red (ordinaryShore hA R pass hq G)).firstTwin ^ 2 ∧
      ∀ j, ι ((ordinaryRunForm hA R pass hq G ord red).coupling j) =
        transport (ordinaryShoreRun hA R pass hq G).T.π (ordinaryShoreRun hA R pass hq G).T.γ
          ((ordinaryShoreRun hA R pass hq G).G.axis ((ordinaryShoreRun hA R pass hq G).eA.symm j)) :=
  ordinaryRunForm_correspondenceWith hA R.purification pass R.lift.toCopyLift hq G ord red

end BackQbar

section WithoutMagnitudesQbar

open SymPlGH.Paper.Magnitudes

variable {q : ℕ} {A : Fin q → Fin q → Qbar} {ι : Qbar →+* ℂ} (hA : ∀ x y, ι (A x y) ≠ 0)
  {B : Fin q → Fin q → ℂ} (hP : IsPurification (fun x y => ι (A x y)) B) (pass : ProfileLaws B)
  (hq : 0 < q) (ν : ℝ → ℕ) (adm : Admissible B ν)
  (G : GridPresentation (symmetricWithoutMagnitudes B ν)) (ord : G.IsOrdinary) (red : G.Reduced)

/-- **Lemma 25.6(i), the magnitudes and the scalar.** For admissible multiplicities `n_ρ` and a
reduced ordinary presentation of the block without magnitudes `symmetricWithoutMagnitudes B n`,
the normal form `ordinaryRunFormWithoutMagnitudes` of `A` has as magnitudes the images under
the map back of the magnitudes `ρ(x)` of `B`, and as scalar the image of the scalar of the
presentation. Its colours, bit vectors, indices, phases, Hadamard factor and couplings are
those of the presentation (`ordinaryRunFormOf_correspondence`). -/
theorem ordinaryRunFormWithoutMagnitudes_correspondence :
    (∀ x, ι ((ordinaryRunFormWithoutMagnitudes hA hP pass hq ν adm G ord red).magnitude
        ((ordinaryRunFormWithoutMagnitudes hA hP pass hq ν adm G ord red).colour x).2.2) =
      transport (hP.backTransport hA).π (hP.backTransport hA).γ ((magnitude B x : ℝ) : ℂ)) ∧
      ι (ordinaryRunFormWithoutMagnitudes hA hP pass hq ν adm G ord red).scale =
        transport (hP.backTransport hA).π (hP.backTransport hA).γ G.scale := by
  refine ⟨fun x => ordinaryRunFormAt_magnitude hA hP pass _ hq _ _ _ (minRow B hq)
    (rowLevel_minRow hq) x, ?_⟩
  have hroots := exists_preimage_of_isOfFinOrder ι
  set L := OrdinaryCopyLift.withoutMagnitudes hq hP.1 ν adm
  set G' := presentationOfEq (OrdinaryCopyLift.withoutMagnitudes_table hq hP.1 ν adm).symm G
  set S := ordinaryShoreRunWith hA hP pass L hq G'
  set x₀ := minRow B hq
  set Fc := ordinaryComplexFormWith hA hP pass L hq G' (presentationOfEq_isOrdinary _ ord)
    (presentationOfEq_reduced _ red) (ordinaryShoreAt hA hP pass L hq G' x₀)
  change ι (Fc.pull hroots ι.injective).scale = transport S.T.π S.T.γ G.scale
  have e1 : ι (Fc.pull hroots ι.injective).scale = Fc.scale * Fc.magnitude Fc.firstTwin ^ 2 :=
    Fc.map_pullScale hroots
  have e2 : Fc.magnitude Fc.firstTwin = S.μ x₀ := S.shoreFormAt_magnitude x₀
  have e3 : Fc.scale = transport S.T.π S.T.γ S.G.scale := rfl
  have ht0 : L.t x₀ = 1 := by
    change (magnitude B x₀)⁻¹ = 1
    rw [magnitude_minRow hq hq hP.1, inv_one]
  have hw0 : S.w x₀ = (((L.t (refColour hq))⁻¹ : ℝ) : ℂ) := by
    change ((L.t x₀ / L.t (refColour hq) : ℝ) : ℂ) = _
    rw [ht0, one_div]
  have hG' : G'.scale = G.scale := presentationOfEq_scale _ _
  have hsc : S.G.scale = S.w x₀ ^ 2 * G.scale := by
    change ((((L.t (refColour hq) * L.t (refColour hq) : ℝ) : ℂ))⁻¹) * G'.scale = _
    rw [hw0, hG']
    push_cast
    ring
  have hP0 := S.w_purified x₀
  have hS := S.isPurified_scale' (S.w'_purified (fun _ => rfl))
  have hne0 : S.w x₀ ^ 2 ≠ 0 := pow_ne_zero 2 (S.w_ne_zero x₀)
  have hg : IsPurified S.T.π G.scale := by
    have h := isPurified_div S.T.π hS (isPurified_pow S.T.π hP0 2)
    rwa [hsc, mul_div_cancel_left₀ _ hne0] at h
  have hne := transport_ne_zero (γ := S.T.γ) S.T.injective S.T.positive hP0
  rw [e1, e2, e3, hsc, transport_mul S.T.injective S.T.positive (isPurified_pow S.T.π hP0 2) hg,
    transport_pow S.T.injective S.T.positive hP0]
  simp only [ShoreRun.μ]
  field_simp

end WithoutMagnitudesQbar

/-! ### Forward to the purification -/

namespace NormalForm

open SymPlGH.Paper.Procedure

variable {q : ℕ} {A B : Fin q → Fin q → ℂ} (F : NormalForm A) (hA : ∀ x y, A x y ≠ 0)
  (hP : IsPurification A B)

/-- **The form carried forward to the purification, field by field.** It has
the colours (hence the bit vectors, indices and twin numbers) and the
Hadamard factor of `F`; its magnitudes are positive rationals, two of them
equal exactly when the corresponding magnitudes of `F` are; its phases are
those of `F` times roots of unity that depend only on the magnitude of the
twin. The block without magnitudes of the purification has a normal form with
the same colours and Hadamard factor in which every magnitude is one. -/
theorem forwardForm_correspondence :
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).colour = F.colour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).hadamard = F.hadamard ∧
      (∀ k, ∃ c : ℚ, 0 < c ∧ (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k = c) ∧
      (∀ k l, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude k =
          (F.forwardForm hA hP.1 hP.2.1 hP.2.2).magnitude l ↔ F.magnitude k = F.magnitude l) ∧
      (∃ τ : Fin F.twins → ℂ, (∀ k, IsOfFinOrder (τ k)) ∧
        (∀ k l, F.magnitude k = F.magnitude l → τ k = τ l) ∧
        ∀ s a k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).phase s a k = τ k * F.phase s a k) ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.colour = F.colour ∧
      (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.hadamard = F.hadamard ∧
      ∀ k, (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm.magnitude k = 1 := by
  refine ⟨rfl, rfl, fun k => ⟨_, F.fwdMag_pos hA hP.1 hP.2.1 hP.2.2 k, rfl⟩, fun k l => ?_,
    ⟨F.fwdRoot hA hP.1 hP.2.1 hP.2.2, F.fwdRoot_torsion hA hP.1 hP.2.1 hP.2.2,
      fun k l e => ?_, fun _ _ _ => rfl⟩, rfl, rfl, fun _ => rfl⟩
  · exact (F.fwd_pattern hA hP.1 hP.2.1 hP.2.2 k l).trans (F.purTransfer_pattern hA hP.1 hP.2.2 k l)
  · have e1 : F.fwdTm (B := B) k = F.fwdTm (B := B) l := (F.purTransfer_pattern hA hP.1 hP.2.2 k l).2 e
    have e2 := (F.fwd_pattern hA hP.1 hP.2.1 hP.2.2 k l).2 e1
    have e3 := (F.fwd_eq hA hP.1 hP.2.1 hP.2.2 k).symm.trans (e1.trans (F.fwd_eq hA hP.1 hP.2.1 hP.2.2 l))
    rw [e2] at e3
    exact mul_right_cancel₀ (by exact_mod_cast (F.fwdMag_pos hA hP.1 hP.2.1 hP.2.2 l).ne') e3

include hA hP in
/-- **Carrying a normal form forward to the purification.** If a block `A`
has a normal form `F` and `B` is a purification of `A`, then `B` has a normal
form with positive rational magnitudes and the same colours, bit vectors,
indices, twin numbers and Hadamard factor as `F`; and the matrix obtained from
`B` by dividing each entry by the magnitudes of its row and its column has a
normal form of the same shape in which every magnitude is one. -/
theorem carryForward :
    ∃ F' : NormalForm B, F.SameShape F' ∧ (∀ k, ∃ c : ℚ, 0 < c ∧ F'.magnitude k = c) ∧
      ∃ F'' : NormalForm F'.unitTable, F.SameShape F'' ∧ ∀ k, F''.magnitude k = 1 :=
  ⟨F.forwardForm hA hP.1 hP.2.1 hP.2.2, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun k => ⟨_, F.fwdMag_pos hA hP.1 hP.2.1 hP.2.2 k, rfl⟩,
    (F.forwardForm hA hP.1 hP.2.1 hP.2.2).unitForm, ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩,
    fun _ => rfl⟩

end NormalForm

end SymPlGH.Paper
