module

public import SymPlGH.Paper.GadgetsClosingMatrices
public import SymPlGH.Paper.Section13StepsFamilyTree
public import SymPlGH.Paper.Section13AdjoiningNumbering
public import SymPlGH.Paper.Section13NumberingRangePasses
public import SymPlGH.Paper.Section13NumberedWires
public import SymPlGH.Paper.Section17ClassTensors
public import SymPlGH.Evaluation.Ordinary.ClassWeights
public import SymPlGH.Paper.Section17FourCycleEntries
public import SymPlGH.Evaluation.Ordinary.ClassCodeAtoms
public import SymPlGH.Paper.OddMomentPassages
public import SymPlGH.Structure.Rectangular.PaidLabels
public import SymPlGH.Paper.InsertableTypedUnaries
public import SymPlGH.Hardness.Sorted.CyclesAugMain
public import SymPlGH.Paper.SignGaugeChoice
public import SymPlGH.Hardness.Ordinary.Chart.SignGauge
public import SymPlGH.Paper.Section45OddMomentTest
public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Assembly.OuterJoin
public import SymPlGH.Decision.Branch.PrimFullComplete
public import SymPlGH.Decision.Branch.PrimCands
public import SymPlGH.Decision.Branch.PrimMatchProg
public import SymPlGH.Paper.Section45SecondListCode
public import SymPlGH.Paper.Section45SecondListProg
public import SymPlGH.Paper.Section45SecondList

/-!
# Ten printed statements, each as one theorem

Each theorem below states one numbered statement of the paper in full, clause by clause, as a
conjunction, and proves it from the theorems that state its clauses.

* `lemma_7_9_printed`: Lemma 7.9 (the two matrices of a closing).
* `lemma_13_19_printed`: Lemma 13.19 (adjoining a numbering).
* `lemma_13_28_printed`: Lemma 13.28 (one restriction).
* `lemma_17_2_printed`: Lemma 17.2 (class tensors).
* `lemma_17_3_printed`: Lemma 17.3 (the four-cycle is a passage).
* `theorem_17_5_printed`: Theorem 17.5 (grades).
* `lemma_17_6_printed`: Lemma 17.6 (the grades pass every wire).
* `lemma_18_1_printed`: Lemma 18.1 (insertable lists).
* `lemma_27_8_printed`: Lemma 27.8 (the augmented network).
* `lemma_35_2_printed`: Lemma 35.2 (signs and renumberings).
* `lemma_45_1_printed`: Lemma 45.1 (the cases).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PartsPrinted

/-! ### Lemma 7.9 -/

section Closing

open PlanarCounting.Statement SymPlGH.FiniteType SymPlGH.Paper SymPlGH.Paper.TwinnedHadamard
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

open scoped Classical in
/-- **Lemma 7.9 (the two matrices of a closing)**, as printed. For a tensor `h(a, b, c)` (a disk
whose last slots are the pair to be closed): (i) the entries of the norm matrix `N(h)` are
nonnegative and their sum is `‖h‖²`; (ii) the Gram matrix `G(h)` of the closing is positive
semidefinite, has the diagonal of `N(h)`, has the entry sum `‖cl h‖²`, and is zero if its diagonal
is zero; (iii) if `h = f_j` for the values `f`, `g` on twin classes of two plane gadgets with
`w = m + 1 + j` legs, then `t ^ (2 (w - 1)) N(h)` and `t ^ (2 (w - 1)) G(h)` are the values on twin
classes of plane gadgets with two terminals, of degrees `ℓ` and `ℓ (ℓ - 1)`, neutral for the
period `ℓ`. -/
theorem lemma_7_9_printed_core :
    -- (i) and (ii)
    (∀ {C : Type} [Fintype C] {m : ℕ} (X : Disk C (m + 1)),
      ((∀ x y, ∃ r : ℝ, 0 ≤ r ∧ readB X x y = r) ∧ ∑ x, ∑ y, readB X x y = (diskNorm X : ℂ)) ∧
      ((readD X).PosSemidef ∧ (∀ x, readD X x x = readB X x x) ∧
        ∑ x, ∑ x', readD X x x' = (diskNorm (capLast X) : ℂ) ∧
        ((∀ x, readD X x x = 0) → readD X = 0))) ∧
    -- (iii)
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {m j : ℕ} {V₁ V₂ E₁ E₂ : Type}
      [Fintype V₁] [Fintype V₂] [Fintype E₁] [Fintype E₂]
      (G₁ : MultiGraph (Fin (m + 1 + j) ⊕ V₁) E₁) (G₂ : MultiGraph (Fin (m + 1 + j) ⊕ V₂) E₂)
      {ℓ : ℕ} (_hℓ : T.IsPeriod ℓ) (ι : Qbar →+* ℂ)
      (_hG₁ : Nonempty (TerminalDrawing G₁)) (_hG₂ : Nonempty (TerminalDrawing G₂))
      (_legs₁ : ∀ i, vertexDegree G₁ (.inl i) = 1) (_legs₂ : ∀ i, vertexDegree G₂ (.inl i) = 1),
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x y : Fin T.order, ι (T.classValue G ![x, y]) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
          readB (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
            (m + 1) j rfl) x y) ∧
      (∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (TerminalDrawing G) ∧ vertexDegree G (.inl 0) = ℓ ∧
        vertexDegree G (.inl 1) = ℓ * (ℓ - 1) ∧
        ∀ x x' : Fin T.order, ι (T.classValue G ![x, x']) = (T.twinSize : ℂ) ^ (2 * (m + j)) *
          readD (seamDisk (fun α => ι (T.classValue G₁ α)) (fun α => ι (T.classValue G₂ α))
            (m + 1) j rfl) x x')) :=
  ⟨fun X => ⟨normMatrix_entries X, gramMatrix_closing X⟩,
    fun G₁ G₂ _ hℓ ι hG₁ hG₂ legs₁ legs₂ =>
      ⟨IsPeriod.normMatrix_realised G₁ G₂ hℓ ι hG₁ hG₂ legs₁ legs₂,
        IsPeriod.gramMatrix_realised G₁ G₂ hℓ ι hG₁ hG₂ legs₁ legs₂⟩⟩

end Closing

/-! ### Lemma 13.19 -/

section Numbering

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.AdjoiningNumbering SymPlGH.Paper.NumberingRange SymPlGH.Paper.NumberedWires
open scoped Matrix Kronecker

/-- **Lemma 13.19 (adjoining a numbering)**, as printed, for the label wire of a code `s` of a
family with as many numbers as labels (`n + 2`, at least two), and every wire `Y` that the codes
pass (unitary passages satisfying the Yang–Baxter relation with those among the label wires).
(a) The passage of several factors of the label wire through `Y`, one after the other, commutes
with every map in the range of `Φ`; in particular the passage of the list wire commutes with the
projection `O` onto the numberings, its restriction to the numberings is a unitary between the two
ranges, carries the unit across and is natural for the product of the numberings. (b) The images
of `γ_i` and `γ_j` are orthogonal for `i ≠ j`, `∑_i γ_i(e_a)` is the unit for every label `a`, and
the restricted passage intertwines `γ_i` with the passage of the label wire; the images of a label
carried by the point flips are moreover central. (c) The maps `β_i(η ⊗ v) = η γ_i(v)` together form
a unitary from the numberings tensor the label wire onto `n + 2` copies of the numberings
(`β_i β_j^* = [i = j] O`, `∑_i β_i^* β_i = O ⊗ 1`), commuting with the left action; and
`β_{ij} (1 ⊗ P) = β_{ji}` for two label wires side by side. (d) A map of wires that commutes with
the passages of the label wire commutes, tensored with the identity, with both actions of the
numberings. -/
theorem lemma_13_19_printed {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ)
    (n : ℕ) (full : Fintype.card (F.X s) = n + 2) :
    -- (a)
    ((∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) {j k : ℕ}
        {M : Matrix (Fin k → F.X s) (Fin j → F.X s) ℂ}, PhiRange (F.selfPorts s) j k M →
          MatrixPassNatural (orderedCablePassage (P.pass s) j) (orderedCablePassage (P.pass s) k) M) ∧
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
        orderedCablePassage (P.pass s) (n + 2) * (F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ)) =
          ((1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjection s n) * orderedCablePassage (P.pass s) (n + 2) ∧
        (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))ᴴ *
            projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)) =
          F.regularProjection s n ⊗ₖ (1 : Matrix Y Y ℂ) ∧
        projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)) *
            (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))ᴴ =
          (1 : Matrix Y Y ℂ) ⊗ₖ F.regularProjection s n ∧
        MatrixPassNatural unitCarrierPassage
          (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
          (physicalRegularProductUnit (n := n) (F.selfPorts s) (F.selfPorts_square s)
            (F.selfPorts_braid s) (F.selfPorts_adjoint s) (F.selfPorts_fix s) (F.selfPorts_natural s)) ∧
        MatrixPassNatural
          (successiveCablePassage
            (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
            (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2))))
          (projectedMatrixPassage (F.regularProjection s n) (orderedCablePassage (P.pass s) (n + 2)))
          (F.regularMul s n)) ∧
    -- (b)
    ((∀ p : F.X s,
        (∀ i j k, i ≠ j → ∑ a, ∑ b, F.regularMul s n k (a, b) * (F.regularSlots s n full p).γ i a p *
          (F.regularSlots s n full p).γ j b p = 0) ∧
        ∀ k, ∑ i, (F.regularSlots s n full p).γ i k p = F.regularUnit s n k) ∧
      (∀ (p : F.X s) {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y),
        (F.regularSlots s n full p).Passes (orderedCablePassage (P.pass s) (n + 2)) (P.pass s)) ∧
      ∀ p : F.X s, F.PointFlips s p → (F.regularSlots s n full p).Central) ∧
    -- (c)
    ((∀ i j, numberedBeta F s n i * (numberedBeta F s n j)ᴴ =
        if i = j then F.regularProjection s n else 0) ∧
      ∑ i, (numberedBeta F s n i)ᴴ * numberedBeta F s n i =
        F.regularProjection s n ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ) ∧
      (∀ i (w : (Fin (n + 2) → F.X s) → ℂ),
        numberedBeta F s n i * (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) =
          leftMulM (F.regularMul s n) w * numberedBeta F s n i) ∧
      ∀ i j, numberedBeta₂ F s n i j *
          ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ F.cross s s) =
        numberedBeta₂ F s n j i) ∧
    -- (d)
    (∀ {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (P : F.Carrier Y)
      (Q : F.Carrier Y') (f : Matrix Y' Y ℂ),
      Q.pass s * ((1 : Matrix (F.X s) (F.X s) ℂ) ⊗ₖ f) =
          (f ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)) * P.pass s →
      ∀ w : (Fin (n + 2) → F.X s) → ℂ,
        ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) *
            (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix Y Y ℂ)) =
          (leftMulM (F.regularMul s n) w ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
            ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) ∧
        ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f) *
            rightActM (F.regularMul s n)
              (projectedMatrixPassage (F.regularProjection s n)
                (orderedCablePassage (P.pass s) (n + 2)))ᴴ w =
          rightActM (F.regularMul s n)
              (projectedMatrixPassage (F.regularProjection s n)
                (orderedCablePassage (Q.pass s) (n + 2)))ᴴ w *
            ((1 : Matrix (Fin (n + 2) → F.X s) (Fin (n + 2) → F.X s) ℂ) ⊗ₖ f)) :=
  ⟨⟨fun P _ _ _ hM => P.phiRange_passNatural s hM, fun P => numbering_passage F s n P⟩,
    ⟨fun p => ⟨(F.regularSlots s n full p).orth, (F.regularSlots s n full p).sum⟩,
      fun p _ _ _ P => F.opening_slotPassage s n full p P,
      fun _ flips => F.regularSlots_central s n full flips⟩,
    ⟨numberedBeta_mul_adjoint F s n full, sum_numberedBeta_adjoint_mul F s n full,
      numberedBeta_leftAction F s n, numberedBeta₂_exchange F s n full⟩,
    fun P Q f natural w => numbering_carrierMap F s n P Q f natural w⟩

end Numbering

/-! ### Lemma 13.28 -/

section OneRestriction

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
open SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsFamilyTree
open scoped Matrix Kronecker

/-- **Lemma 13.28 (one restriction)**, as printed, for the label wires of a family (one label
wire is the family with one member). With the lists of the slots `sort` (the algebra of lists
`frameRegAlg`, the passages `frameRefPass` of the list wire) and the projection
`p = ι ιᴴ` of the lists onto the numberings: `p` commutes with the product of the list wire on
either factor, and it is carried unchanged across every wire that the label wire passes; hence
`f̂^list (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂^list = f̂^list (1 ⊗ p ⊗ 1)`, and the restriction of
`(p ⊗ 1) f̂^list` to `N ⊗ N ⊗ Y` is `f̂`, the completion over the numberings. -/
theorem lemma_13_28_printed {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
    {sort : Fin (n + 2) → σ} {k : ℕ} (R : F.SlotResolution sort k) {Y V : Type} [Fintype Y]
    [DecidableEq Y] [Fintype V] [DecidableEq V] (P : F.Carrier Y) (Q : F.Carrier V)
    (f : Matrix V Y ℂ) :
    let p := R.ι * R.ιᴴ
    let fl := completion (frameRegAlg (F := F) (sort := sort)) (frameRefPass P) (frameRefPass Q) f
    F.frameMul sort * (p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) = p * F.frameMul sort ∧
    F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) = p * F.frameMul sort ∧
    (∀ {Z : Type} [Fintype Z] [DecidableEq Z] (PZ : F.Carrier Z),
      F.framePassage PZ sort * (p ⊗ₖ (1 : Matrix Z Z ℂ)) =
        ((1 : Matrix Z Z ℂ) ⊗ₖ p) * F.framePassage PZ sort) ∧
    fl * ((p ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (p ⊗ₖ (1 : Matrix V V ℂ)) * fl ∧
    (p ⊗ₖ (1 : Matrix V V ℂ)) * fl =
      fl * (((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y ℂ)) ∧
    (R.ιᴴ ⊗ₖ (1 : Matrix V V ℂ)) * ((p ⊗ₖ (1 : Matrix V V ℂ)) * fl) *
        ((R.ι ⊗ₖ R.ι) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      completion (famRegAlg R) (famRefPass R P) (famRefPass R Q) f :=
  fam_restriction R P Q f

end OneRestriction

/-! ### Lemma 17.2 -/

section ClassTensors

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Lemma 17.2 (class tensors)**, as printed, for an ordinary sheet with unit diagonal and scale
one. The class tensors (the class library) are closed under gluing, rotation, reflection and
complex conjugation; at finite type, for each number of legs they lie on finitely many lines; the
value on twin classes of a gadget all of whose terminals are neutral is a class tensor; and so are,
for every `j`, the diagonal matrix of the moments `W_a(2j)`, and for odd `r, r'` below the period
the function `g_{r,r'}(a, a') = conj h(a, a') W_a(r) Σ_{a''} h(a', a'') conj W_{a''}(r')`. -/
theorem lemma_17_2_printed_core (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (scale : L.scale = 1) :
    -- gluing
    (∀ {a b c : ℕ} {f : (Fin (a + b) → Fin L.order) → ℂ} {g : (Fin (c + b) → Fin L.order) → ℂ},
      f ∈ (classLibrary L).values (a + b) → g ∈ (classLibrary L).values (c + b) →
        boundarySeamContraction f g ∈ (classLibrary L).values (a + c)) ∧
    -- rotation
    (∀ {a b : ℕ} {f : (Fin (a + b) → Fin L.order) → ℂ}, f ∈ (classLibrary L).values (a + b) →
      (fun p : Fin (b + a) → Fin L.order => f (p ∘ finAddFlip)) ∈ (classLibrary L).values (b + a)) ∧
    -- reflection
    (∀ {a : ℕ} {f : (Fin a → Fin L.order) → ℂ}, f ∈ (classLibrary L).values a →
      (fun p => f (p ∘ Fin.rev)) ∈ (classLibrary L).values a) ∧
    -- complex conjugation
    (∀ {m : ℕ} {f : (Fin m → Fin L.order) → ℂ}, f ∈ (classLibrary L).values m →
      (fun y => star (f y)) ∈ (classLibrary L).values m) ∧
    -- finitely many lines at each number of legs
    (OrdinaryFRT M → ∀ m, (projectiveRay ℂ '' (classLibrary L).values m).Finite) ∧
    -- the value on twin classes of a gadget with neutral terminals
    (∀ {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}, ClassNet ι L w d g →
      (∀ i : Fin w.length, L.period ∣ d (w.get i)) →
        (fun y => g (namesOf L w y)) ∈ (classLibrary L).values w.length) ∧
    -- the diagonal matrices of the even moments
    (∀ j : ℕ, (fun y : Fin 2 → Fin L.order => if y 1 = y 0 then liftMoment L (y 0) (2 * j) else 0) ∈
      (classLibrary L).values 2) ∧
    -- the functions `g_{r,r'}`
    (∀ {r r' : ℕ}, Odd r → Odd r' → r < L.period → r' < L.period →
      (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r *
        ∑ a'', L.core (y 1) a'' * star (liftMoment L a'' r')) ∈ (classLibrary L).values 2) :=
  ⟨fun hf hg => (classLibrary L).joinSeam hf hg, fun hf => (classLibrary L).rotateBlocks hf,
    fun hf => (classLibrary L).reflect hf, fun hf => classLibrary_star L scale hf,
    fun frt m => pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
      ((ordinaryFRT_map_iff M ι).mpr frt) m,
    fun h hper => ClassNet.mem_classLibrary L h hper,
    fun j => evenWeight_mem' L hdiag (even_two_mul j),
    fun hr hr' hrh hrh' => Section17.classTensor_g L hdiag hr hr' hrh hrh'⟩

end ClassTensors

/-! ### Lemma 17.3 -/

section FourCycle

open SymPlGH.CopyPartition SymPlGH.Paper.OddMoment Matrix
open scoped Matrix

/-- **Lemma 17.3 (the four-cycle is a passage)**, as printed, for every symmetric Hadamard matrix
`H` of order `m` (neither the unit diagonal nor finite type is assumed). The four-cycle `P` of `H`
is unitary; it is unchanged when its two inputs are exchanged together with its two outputs; it is
a passage of the colour wire through the colour wire in each of its two variables (the copying
tensor passes it and the all-ones vector is carried across, in the first and in the second
variable, and so for its inverse), with the entries `P_{a'a} = (1/m) v_{a'a} v_{a'a}^*` in both
variables; and reversing a wire conjugates it. -/
theorem lemma_17_3_printed {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard)
    (hsym : ∀ i j, H i j = H j i) :
    -- unitary
    ((fourCycleOf H)ᴴ * fourCycleOf H = 1 ∧ fourCycleOf H * (fourCycleOf H)ᴴ = 1) ∧
    -- the exchange
    (∀ d u a c, fourCycleOf H (d, u) (a, c) = fourCycleOf H (u, d) (c, a)) ∧
    -- a passage in the first variable
    ((∀ z a b x₀ z₀, ∑ m, fourCycleOf H (z, a) (x₀, m) * fourCycleOf H (m, b) (x₀, z₀) =
        if a = b then fourCycleOf H (z, a) (x₀, z₀) else 0) ∧
      (∀ z x' z₀, ∑ x, fourCycleOf H (z, x') (x, z₀) = if z = z₀ then 1 else 0) ∧
      (∀ e' a b, ∑ d, fourCycleOf H (d, e') (a, b) = if e' = a then 1 else 0)) ∧
    -- a passage in the second variable
    ((∀ y₁ y₂ e' e x, ∑ q, fourCycleOf H (y₁, q) (e, x) * fourCycleOf H (y₂, e') (q, x) =
        if y₁ = y₂ then fourCycleOf H (y₁, e') (e, x) else 0) ∧
      (∀ y e' e, ∑ y', fourCycleOf H (y, e') (e, y') = if e' = e then 1 else 0) ∧
      (∀ d a b, ∑ e', fourCycleOf H (d, e') (a, b) = if d = b then 1 else 0)) ∧
    -- the entries, in both variables
    (∀ a' a, passageBlock (fourCycleOf H) a' a = fourCycleEntry H a' a) ∧
    (∀ a' a y' y, fourCycleOf H (a', y') (y, a) = fourCycleEntry H a' a y' y) ∧
    -- reversing a wire
    (∀ a₁ a₂ a₃ a₄, star (fourCycleOf H (a₃, a₄) (a₁, a₂)) = fourCycleOf H (a₃, a₁) (a₄, a₂)) := by
  have hu := fourCycleOf_unitary hH hsym
  refine ⟨⟨hu, mul_eq_one_comm.mp hu⟩, fourCycleOf_swap H hsym,
    ⟨fourCycleOf_copy_left hH hsym, fourCycleOf_unit_left hH hsym, fourCycleOf_sum_out hH hsym⟩,
    ⟨fourCycleOf_copy_right hH hsym, fourCycleOf_unit_right hH hsym, fourCycleOf_sum_out₂ hH hsym⟩,
    fourCycleOf_block_left hsym, fourCycleOf_entry_right hsym, fourCycleOf_star_reverse H⟩

end FourCycle

/-! ### Theorem 17.5 -/

section Grades

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Ordinary Matrix
open scoped BigOperators Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Theorem 17.5 (grades)**, as printed, for an ordinary sheet of finite type. There are
orthogonal projections `P_γ` on the colour wire (the atoms of the code of the class library),
indexed by a finite set with an element `0` (the vacuum), such that: (a) the `P_γ` have one rank,
their sum is the identity, and `P_0 1 = 1`; (b) their span is closed under transposition, and it
is the commutant of the range of a realisable expectation `E` (a member of the anchored
expectation family of the class tensors) with `E E' = E = E' E` for every realisable expectation
`E'`; (c) the orthogonal projection of the matrices onto the span is realisable; (d)
`P_γ(a, a) = 1/|Γ|` for all `γ` and `a`, and `P_0 ∘ P_γ = P_γ/|Γ|`. -/
theorem theorem_17_5_printed (L : OrdinaryLift fun x y => ι (M x y)) (frt : OrdinaryFRT M) :
    ∃ S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ),
      -- (a)
      ((∀ a, (codeAtomsOf S).P a * (codeAtomsOf S).P a = (codeAtomsOf S).P a ∧
          ((codeAtomsOf S).P a)ᴴ = (codeAtomsOf S).P a) ∧
        (∀ a b, a ≠ b → (codeAtomsOf S).P a * (codeAtomsOf S).P b = 0) ∧
        (∀ a, ((codeAtomsOf S).P a).trace = (codeAtomsOf S).d) ∧
        ∑ a, (codeAtomsOf S).P a = 1 ∧
        (codeAtomsOf S).P (codeAtomsOf S).vac *ᵥ (fun _ => 1) = fun _ => 1) ∧
      -- (b)
      ((∀ X ∈ (codeAtomsOf S).code, Xᵀ ∈ (codeAtomsOf S).code) ∧
        S.expectation ∈ PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ) ∧
        (∀ F ∈ PlacedAnchoredChannel.expectationFamily (classLibrary L) (RingHom.id ℂ),
          S.expectation * F = S.expectation ∧ F * S.expectation = S.expectation) ∧
        (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ, X ∈ (codeAtomsOf S).code ↔
          ∀ Y : Matrix (Fin L.order) (Fin L.order) ℂ,
            S.expectation *ᵥ ChannelProjection.entries Y = ChannelProjection.entries Y →
              Commute Y X)) ∧
      -- (c)
      (S.split.commutantChannel.IsHermitian ∧ IsIdempotentElem S.split.commutantChannel ∧
        (∀ X : Matrix (Fin L.order) (Fin L.order) ℂ, X ∈ (codeAtomsOf S).code ↔
          S.split.commutantChannel *ᵥ ChannelProjection.entries X = ChannelProjection.entries X) ∧
        (classLibrary L).PairPlacement (RingHom.id ℂ) S.split.commutantChannel) ∧
      -- (d)
      ((∀ a x, (codeAtomsOf S).P a x x = 1 / (codeAtomsOf S).s) ∧
        ∀ b, (codeAtomsOf S).P (codeAtomsOf S).vac ⊙ (codeAtomsOf S).P b =
          (1 / (codeAtomsOf S).s : ℂ) • (codeAtomsOf S).P b) := by
  obtain ⟨S⟩ := exists_classCodeModel L frt
  set C := codeAtomsOf S with hC
  have flat : C.FlatInput := classFlatInput L frt S
  -- the atoms commute with every matrix fixed by the expectation
  have atomComm : ∀ (a : C.A) (Y : Matrix (Fin L.order) (Fin L.order) ℂ),
      S.expectation *ᵥ ChannelProjection.entries Y = ChannelProjection.entries Y →
        Commute Y (C.P a) := fun a Y hY => S.split.codeAtom_commutes_of_expectationFixed Y hY a
  have commIff : ∀ X : Matrix (Fin L.order) (Fin L.order) ℂ, X ∈ C.code ↔
      ∀ Y : Matrix (Fin L.order) (Fin L.order) ℂ,
        S.expectation *ᵥ ChannelProjection.entries Y = ChannelProjection.entries Y →
          Commute Y X := by
    intro X
    constructor
    · intro hX Y hY
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact atomComm a Y hY
      | zero => exact Commute.zero_right Y
      | add x y _ _ hx hy => exact hx.add_right hy
      | smul r x _ hx => exact hx.smul_right r
    · intro h
      exact mem_code_of_fixed S (S.split.commutantChannel_fixes_of_commutes X h)
  have fixIff : ∀ X : Matrix (Fin L.order) (Fin L.order) ℂ, X ∈ C.code ↔
      S.split.commutantChannel *ᵥ ChannelProjection.entries X = ChannelProjection.entries X := by
    intro X
    constructor
    · intro hX
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact S.split.commutantChannel_fixes_of_commutes _ (atomComm a)
      | zero =>
        have e : ChannelProjection.entries (0 : Matrix (Fin L.order) (Fin L.order) ℂ) = 0 := rfl
        rw [e, Matrix.mulVec_zero]
      | add x y _ _ hx hy =>
        have e : ChannelProjection.entries (x + y) =
            ChannelProjection.entries x + ChannelProjection.entries y := rfl
        rw [e, Matrix.mulVec_add, hx, hy]
      | smul r x _ hx =>
        have e : ChannelProjection.entries (r • x) = r • ChannelProjection.entries x := rfl
        rw [e, Matrix.mulVec_smul, hx]
    · exact mem_code_of_fixed S
  refine ⟨S, ⟨fun a => ⟨C.idem a, C.herm a⟩, fun a b h => C.orth h, C.rank, C.total, C.unit⟩,
    ⟨fun X hX => ?_, S.member, S.common, commIff⟩,
    ⟨S.split.commutantChannel_hermitian, S.split.commutantChannel_idempotent, fixIff,
      S.codePlacement⟩,
    ⟨fun a x => C.diag_eq flat a x, fun b => C.vacuum_schur flat b⟩⟩
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact transpose_mem_code S a
  | zero => rw [Matrix.transpose_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.transpose_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [Matrix.transpose_smul]; exact Submodule.smul_mem _ r hx

end Grades

/-! ### Lemma 17.6 -/

section GradesPass

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames Matrix
open SymPlGH.Assembly SymPlGH.FiniteType CategoryTheory MonoidalCategory
open scoped Matrix Kronecker

section Vacuum

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The passage of two colour wires through one carries the all-ones vector of the two across. -/
theorem pairCross_ones (y : Fin n → ℂ) :
    pairCross D PK *ᵥ tensorVec (fun _ => (1 : ℂ)) y = tensorVec y (fun _ => (1 : ℂ)) := by
  funext ⟨z, a₁, a₂⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, pairCross_apply, tensorVec, one_mul,
    mul_one, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [fourCycle_unit_left D]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  simp_rw [fourCycle_unit_left D]
  simp

/-- The passage of two colour wires through one carries every vector of the code that is the
image of a vector under the code projection, when the code passes it. -/
theorem pairCross_codeVec
    (nat : pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ PK) * pairCross D PK) (y : Fin n → ℂ) :
    pairCross D PK *ᵥ tensorVec (PK *ᵥ fun _ => (1 : ℂ)) y =
      tensorVec y (PK *ᵥ fun _ => (1 : ℂ)) := by
  have e1 : tensorVec (PK *ᵥ fun _ => (1 : ℂ)) y =
      (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ tensorVec (fun _ => (1 : ℂ)) y := by
    rw [kronecker_mulVec_tensorVec, one_mulVec]
  have e2 : tensorVec y (PK *ᵥ fun _ => (1 : ℂ)) =
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ PK) *ᵥ tensorVec y (fun _ => (1 : ℂ)) := by
    rw [kronecker_mulVec_tensorVec, one_mulVec]
  rw [e1, mulVec_mulVec, nat, ← mulVec_mulVec, pairCross_ones, ← e2]

variable (C : CodeAtoms (Fin n))

/-- The code projection of the all-ones vector of two colour wires is a multiple of the vacuum
vector `k₀`. -/
theorem codePK_ones :
    codePK C *ᵥ (fun _ => (1 : ℂ)) =
      ((Fintype.card (Fin n) : ℂ) / (Real.sqrt C.d : ℂ)) • vacVec C := by
  have hstar : (codeIso C)ᴴ *ᵥ (fun _ => (1 : ℂ)) =
      ((Fintype.card (Fin n) : ℂ) / (Real.sqrt C.d : ℂ)) • Pi.single C.vac 1 := by
    funext a
    have hr : star (Real.sqrt C.d : ℂ) = (Real.sqrt C.d : ℂ) := Complex.conj_ofReal _
    have e : ∀ p : Fin n × Fin n, star (codeIso C p a) = star (C.P a p.1 p.2) / (Real.sqrt C.d : ℂ) := by
      intro p
      simp only [codeIso, star_div₀, hr]
    have hs : ∑ x, ∑ y, star (C.P a x y) = star (∑ x, ∑ y, C.P a x y) := by simp [star_sum]
    simp only [mulVec, dotProduct, conjTranspose_apply, mul_one, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_congr rfl fun p _ => e p, ← Finset.sum_div, Fintype.sum_prod_type, hs,
      atom_sum_entries]
    split_ifs with ha
    · simp
    · simp
  rw [codePK, ← mulVec_mulVec, hstar, mulVec_smul, codeIso_single]

end Vacuum

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Lemma 17.6 (the grades pass every wire)**, as printed, for an ordinary sheet with unit
diagonal, scale one and finite type. Let `c` be the passage of two colour wires through a colour
wire (`pairCross`), `c'` the passage of a colour wire through two (`strandCross`), and `P_K` the
projection onto the label wire `K` of the grades. Then `c` restricts to a passage of `K` through
the colour wire, a unitary; `c'` restricts, and the restriction is its inverse; the vector `k₀`
of the zero grade passes unchanged; the passage of `K` through itself (the restriction of the
passage `T` of two colour wires through two) is an involution, fixes the copying tensor of `K`
and respects its product; these passages satisfy the Yang–Baxter relation with one another (`T`
is a braiding of the wires generated with `P_K`); and, more generally, a colour wire and the wire
`vec(D')` of two colour wires, `D'` the commutant of the grades, pass each other by maps that are
inverse to each other. -/
theorem lemma_17_6_printed (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    (scale : L.scale = 1) (frt : OrdinaryFRT M) :
    let D := triangleDataOfLift L hdiag
    let C := codeAtomsOf (liftCodeModel L frt)
    let T := atomPassage D C (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
      (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt))
    let I := liftCodeOpeningInput L hdiag scale frt
    -- the passage of two colour wires through one restricts to a passage of `K`
    (pairCross D (codePK C) * (codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
        ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) * pairCross D (codePK C) ∧
      (pairCross D (codePK C))ᴴ * pairCross D (codePK C) = 1 ∧
      pairCross D (codePK C) * (pairCross D (codePK C))ᴴ = 1) ∧
    -- the passage of a colour wire through two restricts to its inverse
    ((codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) * strandCross D (codePK C) =
        strandCross D (codePK C) * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) ∧
      (pairCross D (codePK C) * strandCross D (codePK C)) *
          ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) =
        (1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C ∧
      (strandCross D (codePK C) * pairCross D (codePK C)) *
          (codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
        codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) ∧
    -- the vector of the zero grade passes unchanged
    (∀ y : Fin L.order → ℂ, pairCross D (codePK C) *ᵥ tensorVec (vacVec C) y = tensorVec y (vacVec C)) ∧
    -- the self-passage of `K`: an involution fixing the copying tensor, respecting the product
    (I.code = codePK C ∧ T.c pair pair * T.c pair pair * (I.code ⊗ₖ I.code) = I.code ⊗ₖ I.code ∧
      T.c pair pair * I.mulᴴ = I.mulᴴ ∧ I.mul * T.c pair pair * (I.code ⊗ₖ I.code) = I.mul) ∧
    -- the Yang–Baxter relation
    (letI : BraidedCategory (Obj (codeAlphabet D (codePK C))) := Obj.braidedOfPassage T
      ∀ X Y Z : Obj (codeAlphabet D (codePK C)),
        (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
          Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
        X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
          (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom) ∧
    -- a colour wire and the wire `vec(D')` pass each other by mutually inverse maps
    (∀ {X : Matrix (Fin L.order) (Fin L.order) ℂ}, X ∈ probeComm (liftAtoms L frt) →
      ∀ y : Fin L.order → ℂ,
        pairCross D (codePK C) *ᵥ (strandCross D (codePK C) *ᵥ tensorVec y (OddMoment.vecOf X)) =
          tensorVec y (OddMoment.vecOf X) ∧
        strandCross D (codePK C) *ᵥ (pairCross D (codePK C) *ᵥ tensorVec (OddMoment.vecOf X) y) =
          tensorVec (OddMoment.vecOf X) y) := by
  dsimp only
  set C := codeAtomsOf (liftCodeModel L frt) with hC
  set D := triangleDataOfLift L hdiag with hD
  have := atoms_neZero C
  have rays := codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt)
  have coef := endRailCoefficients_of_lift L hdiag scale frt (liftCodeModel L frt)
  have transpose := transpose_mem_code (liftCodeModel L frt)
  have nat : pairCross D (codePK C) * (codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) =
      ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) * pairCross D (codePK C) :=
    (naturalLeft_iff (codeAlphabet D (codePK C)) (codeCross D (codePK C)) (X := pair) (X' := pair)
      (codePK C) (.letter ())).mp
      (code_naturalLeft D (codePK C) (codePK_proj C) (codePK_cup C) rays.left)
  have iso : (pairCross D (codePK C))ᴴ * pairCross D (codePK C) = 1 :=
    crossing_isometry (codeAlphabet D (codePK C)) (codeCross D (codePK C))
      (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ') pair strand
  have coiso : pairCross D (codePK C) * (pairCross D (codePK C))ᴴ = 1 :=
    (mul_eq_one_comm_of_equiv (Equiv.prodComm _ _)).mp iso
  have strandNat := atom_strand_natural D C (lift_four_passageNatural L hdiag frt)
    (lift_four_naturalLeft L hdiag frt) rays
  have transparent := atom_transparent D C (lift_four_passageNatural L hdiag frt)
    (lift_four_naturalLeft L hdiag frt) rays coef transpose
  refine ⟨⟨nat, iso, coiso⟩, ⟨strandNat, transparent, ?_⟩, fun y => ?_, ⟨rfl,
    (liftCodeOpeningInput L hdiag scale frt).self_involutive,
    (liftCodeOpeningInput L hdiag scale frt).self_comul,
    (liftCodeOpeningInput L hdiag scale frt).self_mul⟩,
    fun X Y Z => by
      let _ : BraidedCategory (Obj (codeAlphabet D (codePK C))) := Obj.braidedOfPassage
        (atomPassage D C (lift_four_passageNatural L hdiag frt) (lift_four_naturalLeft L hdiag frt)
          (codeTransportRays_of_lift L hdiag scale frt (liftCodeModel L frt)))
      exact BraidedCategory.yang_baxter X Y Z,
    fun hX y => OddMoment.colourWire_commutantWire_passages_inverse L hdiag scale frt hX y⟩
  · -- `c' c = 1` on `K ⊗ V`, from `c c' = 1` on `V ⊗ K` and the unitarity of `c`
    set c := pairCross D (codePK C)
    set c' := strandCross D (codePK C)
    have hc' : c' * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) =
        cᴴ * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) := by
      calc c' * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C)
          = (cᴴ * c) * (c' * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C)) := by
            rw [iso, Matrix.one_mul]
        _ = cᴴ * ((c * c') * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [transparent]
    calc (c' * c) * (codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ))
        = (c' * ((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C)) * c := by
          rw [Matrix.mul_assoc, nat, ← Matrix.mul_assoc]
      _ = cᴴ * (((1 : Matrix (Fin L.order) (Fin L.order) ℂ) ⊗ₖ codePK C) * c) := by
          rw [hc', Matrix.mul_assoc]
      _ = (cᴴ * c) * (codePK C ⊗ₖ (1 : Matrix (Fin L.order) (Fin L.order) ℂ)) := by
          rw [← nat, Matrix.mul_assoc]
      _ = _ := by rw [iso, Matrix.one_mul]
  · -- the vacuum vector is a multiple of the code projection of the all-ones vector
    have hn : ((Fintype.card (Fin L.order) : ℂ) / (Real.sqrt C.d : ℂ)) ≠ 0 := by
      have h1 : (Fintype.card (Fin L.order) : ℂ) ≠ 0 := by
        rw [Fintype.card_fin]; exact_mod_cast L.order_pos.ne'
      exact div_ne_zero h1 (sqrt_d_ne_zero C)
    have hv : vacVec C = ((Fintype.card (Fin L.order) : ℂ) / (Real.sqrt C.d : ℂ))⁻¹ •
        (codePK C *ᵥ fun _ => (1 : ℂ)) := by
      rw [codePK_ones, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have hl : tensorVec (vacVec C) y = ((Fintype.card (Fin L.order) : ℂ) / (Real.sqrt C.d : ℂ))⁻¹ •
        tensorVec (codePK C *ᵥ fun _ => (1 : ℂ)) y := by
      rw [hv]; funext p; simp [tensorVec, mul_assoc]
    have hr : tensorVec y (vacVec C) = ((Fintype.card (Fin L.order) : ℂ) / (Real.sqrt C.d : ℂ))⁻¹ •
        tensorVec y (codePK C *ᵥ fun _ => (1 : ℂ)) := by
      rw [hv]; funext p; simp [tensorVec]; ring
    rw [hl, hr, mulVec_smul, pairCross_codeVec D (codePK C) nat y]

end GradesPass

/-! ### Lemma 18.1 -/

section Insertable

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools SymPlGH.Structure.Rectangular
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases PlanarHom.TypedGadgetAppend
open PlanarHom.ProductCompatibility PlanarHom.TypedBipartiteContext SymPlGH.Paper.TypedUnaries
open scoped BigOperators Classical Matrix

/-- **Lemma 18.1 (insertable lists)**, as printed, for an insertable list `L` (a list of binaries
and unaries placed on prescribed domains of colours, with a reduction of the values of its graphs
to the problem; the domains are the colours of `PlGH(M)`, or the two sides of the bipartite
problem). The list stays insertable (it extends to an insertable list holding the new member)
when one adds to it: the value of a gadget with two terminals over it, whose vertices may carry
unaries of the list; the value of a gadget with one terminal over it, likewise; the product of two
of its binaries in series (the matrix product, the middle colour summed over its domain); their
product in parallel (the entrywise product); the transpose of a binary; and a binary with one end
summed. -/
theorem lemma_18_1_printed {hostColours q dt : ℕ} {P : Presentation hostColours}
    {F : ExactFieldPresentation} {D : Fin dt → Set (Fin q)} (L : PaidLabels P F D) :
    -- the value of a gadget with two terminals over the list
    (∀ {p e : ℕ} (G : TwoTerminal (Fin p) (Fin e)) (label : Fin e → Fin L.b)
      (privateTag : Fin p → Fin dt) (occ : List ((Bool ⊕ Fin p) × Fin L.u)),
      TwoTerminal.PlanarEdgeGadget G → ∀ (A : Fin dt → Fin dt → Prop) (_fallback : Fin dt),
      (∀ x y, A x y → ∀ i, L.Bp (label i) (TwoTerminal.extend x y privateTag (G.src i))
        (TwoTerminal.extend x y privateTag (G.dst i))) →
      (∀ x y, A x y → ∀ o ∈ occ, L.T o.2 (TwoTerminal.extend x y privateTag o.1)) →
      ∀ N : Matrix (Fin q) (Fin q) F.K,
      (∀ x y, A x y → ∀ i ∈ D x, ∀ j ∈ D y,
        typedGadgetValue G label privateTag occ L.M L.U D i j = N i j) →
      ∃ L' : PaidLabels P F D, L.Extends L' ∧ ∀ x y, A x y → L'.Holds N x y) ∧
    -- the value of a gadget with one terminal over the list
    (∀ {p e : ℕ} (G : PlanarHom.MultiGraph (Unit ⊕ Fin p) (Fin e)) (label : Fin e → Fin L.b)
      (privateTag : Fin p → Fin dt) (occ : List ((Unit ⊕ Fin p) × Fin L.u)), G.Planar →
      ∀ (tag : Fin dt) [Nonempty (D tag)],
      (∀ k, L.Bp (label k) (Sum.elim (fun _ => tag) privateTag (G.src k))
        (Sum.elim (fun _ => tag) privateTag (G.dst k))) →
      (∀ o ∈ occ, L.T o.2 (Sum.elim (fun _ => tag) privateTag o.1)) →
      ∃ L' : PaidLabels P F D, L.Extends L' ∧
        L'.HoldsU (rootedDomainUnaryU G label privateTag occ L.M L.U D) tag) ∧
    -- the product of two binaries in series
    (∀ {N₁ N₂ : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}, L.Holds N₁ s t → L.Holds N₂ t s →
      ∃ L' : PaidLabels P F D, L.Extends L' ∧
        L'.Holds (fun i j => ∑ z, indicator (D t) z * (N₁ i z * N₂ z j)) s s) ∧
    -- the product of two binaries in parallel
    (∀ {N₁ N₂ : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}, L.Holds N₁ s t → L.Holds N₂ s t →
      ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.Holds (fun x y => N₁ x y * N₂ x y) s t) ∧
    -- the transpose of a binary
    (∀ {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}, L.Holds N s t →
      ∃ L' : PaidLabels P F D, L.Extends L' ∧ L'.Holds Nᵀ t s) ∧
    -- a binary with one end summed
    (∀ {N : Matrix (Fin q) (Fin q) F.K} {s t : Fin dt}, L.Holds N s t → ∀ [Nonempty (D s)],
      ∃ L' : PaidLabels P F D, L.Extends L' ∧
        L'.Holds (fun x _ => ∑ y, indicator (D t) y * N x y) s s ∧
        L'.HoldsU (fun x => ∑ y, indicator (D t) y * N x y) s) := by
  refine ⟨fun G label privateTag occ hG A fallback hedges hunaries N hN => ?_,
    fun G label privateTag occ hG tag _ edges unaries => ?_,
    fun h₁ h₂ => L.exists_path h₁ h₂, fun h₁ h₂ => L.exists_mul h₁ h₂,
    fun h => L.exists_transpose h, fun h _ => L.exists_cap h⟩
  · have query := typedAppendWithUnaries F.planarHomBasis G label privateTag occ hG L.M L.U D L.Bp
      L.T A fallback hedges hunaries N hN L.query
    exact ⟨L.append N A query, L.extends_append _ _ _, fun x y h => L.holds_append _ _ _ h⟩
  · have query := rootedAppendWithUnaries F.planarHomBasis G label privateTag occ hG L.M L.U D
      L.Bp L.T tag edges unaries L.query
    let L' : PaidLabels P F D := ⟨L.b + 1, _, _, L.u + 1, _, _, query⟩
    refine ⟨L', fun j => ⟨Fin.castAdd 1 j, appendOne_old _ _ _, fun s' t' h => ?_⟩,
      ⟨Fin.last L.u, appendOne_aux _ _, ?_⟩⟩
    · change appendOne L.Bp _ (Fin.castAdd 1 j) s' t'
      rw [appendOne_old]; exact h
    · change appendOne L.T (· = tag) (Fin.last L.u) tag
      rw [appendOne_aux]

end Insertable

/-! ### Lemma 27.8 -/

section Augmented

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes SymPlGH.Core MvPolynomial SymPlGH.Hardness.Sorted
open SymPlGH.Hardness.Sorted.Cycles
open scoped Classical

/-- **Lemma 27.8 (the augmented network)**, as printed. Let `N` be a plane network whose
constraints are in general position (in a plane class with cut binaries, normalized), and `N'` its
augmented network (`Aug.aug N P`). (i) The polynomial of `N` is obtained from that of `N'` by
substituting `z_{εg}` for the indeterminates of one half of each edge, `1` for those of the other
half and `0` for those of the spokes. (ii) A pendant edge of `N'` has the label zero in every
labelling of nonzero weight, so its indeterminates do not occur in the polynomial of `N'`.
(iii) No prime factor of the polynomial of `N'` involves indeterminates of two groups. -/
theorem lemma_27_8_printed_core {e : ℕ} {G : Type} [Fintype G] {Lk Cn V : Type} [Fintype Lk] [Fintype Cn]
    [Fintype V] [DecidableEq Lk] (N : Net Lk Cn V) (P : PlaneNet N) {group : Fin e → G}
    {K : PlaneClass group} (hcut : CutBinaries K) (he : 0 < e)
    (A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ)
    (hQ : ∀ c, ∃ Q ∈ K.mem (N.ar c), A c = fun α => walshL (List.ofFn α) Q)
    (hA : ∀ c, NormalFn group (N.ar c) (A c)) :
    -- (i)
    N.Z group A = aeval (Aug.sub (G := G)) ((Aug.aug N P).Z group A) ∧
    -- (ii)
    ((∀ η, (Aug.aug N P).wt A η ≠ 0 → ∀ ℓ, Aug.Exc N P ℓ → η ℓ = cube0) ∧
      ∀ ℓ, Aug.Exc N P ℓ → ∀ g : G, degreeOf (ℓ, g) ((Aug.aug N P).Z group A) = 0) ∧
    -- (iii)
    NoMixedPrime ((Aug.aug N P).Z group A) := by
  have forced := Aug.forced_exc N P hcut A hQ hA
  exact ⟨Aug.Z_eq_aeval N P A, ⟨forced, fun ℓ hℓ g =>
      Net.degreeOf_Z_eq_zero_of_forced (Aug.aug N P) A (fun η hη => forced η hη ℓ hℓ) g⟩,
    Aug.noMixedPrime_aug N P hcut he A hQ hA⟩

end Augmented

/-! ### Lemma 35.2 -/

section Signs

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Chart SymPlGH.TwoSorted PlanarHom
open SymPlGH.Paper.SignGauge
open scoped BigOperators ComplexConjugate Matrix

/-- **Lemma 35.2 (signs and renumberings)**, as printed, for a choice `L` with unit diagonal
(its period is even) and a vector of signs `γ` on the indices. (a) The matrix `H^γ` with the
phases `γ_{a_x} θ_x` is a choice with unit diagonal and the same even period; its moments are
`γ_a^d W_a(d)`; the even gadget values on indices, the insertable matrices, the limits of even
gadget values, the annihilator of every partition and the diamond of every matrix are the same for
the two choices, and so are the extremal pumps and their grids. (b) If `H^γ` has the hidden form
`Ω_{gg'}(X, X') U_g(k, g') U_{g'}(k', g)` (a hidden law, with the signs `γ` as its gauge), and `γ'`
is a sign function of the pairs `(g, X)`, then the same holds, with the same matrices `U_g`, for
the signs `γ γ'` and the matrices `γ'(g, X) γ'(g', X') Ω_{gg'}(X, X')`; the new matrices have
entries of absolute value one, orthogonal rows and the transpose relation, and the factor form of
the middle blocks is kept. (c) A renumbering of the indices that preserves the classes of a
matrix which is constant on them does not change that matrix. -/
theorem lemma_35_2_printed_core {q : ℕ} {P : Presentation q} (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) {γ : Fin L.order → ℂ} (hγ : IsSignVector γ)
    (hH : L.core.IsHadamard) :
    -- (a)
    ((∀ a b, (signGaugeLift L γ hγ).core a b = γ a * γ b * L.core a b) ∧
      (∀ x, (signGaugeLift L γ hγ).rowPhase x = γ (L.rowClass x) * L.rowPhase x) ∧
      (signGaugeLift L γ hγ).rowClass = L.rowClass ∧
      (∀ a, (signGaugeLift L γ hγ).core a a = 1) ∧
      ((∀ x, (signGaugeLift L γ hγ).rowPhase x ^ L.period = 1) ∧
        ∀ a b : Fin L.order, (signGaugeLift L γ hγ).core a b ^ L.period = 1) ∧
      Even L.period ∧
      (∀ (d : ℕ) (a : Fin L.order), Hardness.Ordinary.classMoment (signGaugeLift L γ hγ) d a =
        γ a ^ d * Hardness.Ordinary.classMoment L d a) ∧
      (∀ {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : PlanarHom.MultiGraph (Fin n ⊕ V) E),
        (∀ i, Even (G.degree (.inl i))) → ∀ a : Fin n → Fin L.order,
          ordinaryClassValue P.field.complexEmbedding (M := edge P) (signGaugeLift L γ hγ) G a =
            ordinaryClassValue P.field.complexEmbedding (M := edge P) L G a) ∧
      (∀ k l, Lib P (signGaugeLift L γ hγ) k l = Lib P L k l) ∧
      (∀ R : Matrix (Fin L.order) (Fin L.order) Qbar,
        ClassAdjoinable (signGaugeLift L γ hγ) R ↔ ClassAdjoinable L R) ∧
      (∀ M : Matrix (Fin L.order) (Fin L.order) ℝ,
        RealAdjoinable (signGaugeLift L γ hγ) M ↔ RealAdjoinable L M) ∧
      (∀ n, ApproxEven P (signGaugeLift L γ hγ) n = ApproxEven P L n) ∧
      (∀ (hH' : (signGaugeLift L γ hγ).core.IsHadamard) (X : Setoid (Fin L.order)),
        hadamardColumnDual (signGaugeLift L γ hγ).core hH' X = hadamardColumnDual L.core hH X) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ,
        realDiam (signGaugeLift L γ hγ).core X = realDiam L.core X) ∧
      (∀ S : Matrix (Fin L.order) (Fin L.order) ℝ,
        realOppositeDiamond (signGaugeLift L γ hγ).core S = realOppositeDiamond L.core S) ∧
      (∀ X : Matrix (Fin L.order) (Fin L.order) ℝ,
        IsExtremalPump P (signGaugeLift L γ hγ) X ↔ IsExtremalPump P L X) ∧
      (∀ (hH' : (signGaugeLift L γ hγ).core.IsHadamard) (N : Matrix (Fin L.order) (Fin L.order) ℝ),
        Nonempty (SelectedSaturation (signGaugeLift L γ hγ).core hH' N) ↔
          Nonempty (SelectedSaturation L.core hH N))) ∧
    -- (b)
    (∀ {X : Matrix (Fin L.order) (Fin L.order) ℝ} (H : HiddenLaw P L X)
      (σ : Fin H.h → Fin H.s × Cube H.e → ℂ) (hσ : ∀ i Z, σ i Z = 1 ∨ σ i Z = -1),
      (H.signGauge σ hσ).U = H.U ∧
      (∀ u, (H.signGauge σ hσ).gauge u =
        H.gauge u * σ (H.label u).1 ((H.label u).2.1, (H.label u).2.2.1)) ∧
      (∀ i j Z Z', (H.signGauge σ hσ).C i j Z Z' = σ i Z * σ j Z' * H.C i j Z Z') ∧
      (∀ u v, (H.signGauge σ hσ).gauge u * (H.signGauge σ hσ).gauge v * L.core u v =
        (H.signGauge σ hσ).C (H.label u).1 (H.label v).1 ((H.label u).2.1, (H.label u).2.2.1)
            ((H.label v).2.1, (H.label v).2.2.1) *
          H.U (H.label u).1 (H.label u).2.2.2 (H.label v).1 *
            H.U (H.label v).1 (H.label v).2.2.2 (H.label u).1) ∧
      (∀ i j Z Z', star ((H.signGauge σ hσ).C i j Z Z') * (H.signGauge σ hσ).C i j Z Z' = 1) ∧
      (∀ i j, (H.signGauge σ hσ).C i j * ((H.signGauge σ hσ).C i j)ᴴ =
        ((H.s * 2 ^ H.e : ℕ) : ℂ) • 1) ∧
      (∀ i j, (H.signGauge σ hσ).C j i = ((H.signGauge σ hσ).C i j)ᵀ) ∧
      (OffDiagonalFactor H → OffDiagonalFactor (H.signGauge σ hσ))) ∧
    -- (c)
    (∀ {C R : Type} (S : Setoid C) (X : Matrix C C R),
      (∀ a a' b b', S.r a a' → S.r b b' → X a b = X a' b') → ∀ (τ : C ≃ C),
        (∀ a, S.r (τ a) a) → X.submatrix τ τ = X) :=
  ⟨⟨signGauge_core_apply L hγ, signGauge_rowPhase L hγ, signGauge_rowClass L hγ,
      signGauge_core_diag L hγ hdiag, signGauge_period_self L hγ, even_period L,
      classMoment_signGauge L hγ, fun G heven a => ordinaryClassValue_signGauge_even L hγ G heven a,
      lib_signGauge L hγ, classAdjoinable_signGauge_iff L hγ, realAdjoinable_signGauge_iff L hγ,
      approxEven_signGauge L hγ, fun hH' X => hadamardColumnDual_signGauge hγ L.core hH hH' X,
      fun X => realDiam_signGauge hγ L.core X, fun S => realOppositeDiamond_signGauge hγ L.core S,
      isExtremalPump_signGauge_iff L hγ, fun hH' N => selectedSaturation_signGauge_iff L hγ hH hH' N⟩,
    fun H σ hσ => ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl, (H.signGauge σ hσ).hidden,
      (H.signGauge σ hσ).C_unimodular, (H.signGauge σ hσ).C_hadamard,
      (H.signGauge σ hσ).C_transpose, fun hF => HiddenLaw.OffDiagonalFactor.signGauge hF σ hσ⟩,
    fun S X hconst τ hτ => submatrix_eq_of_classes S X hconst τ hτ⟩

end Signs

/-! ### Lemma 45.1 -/

section Cases

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Assembly SymPlGH.Assembly.OuterJoin SymPlGH.GHStatement PlanarCounting.Statement
open SymPlGH.Paper.SecondListCode SymPlGH.Paper.SecondList SymPlGH.Evaluation.Parity
open SymPlGH.Hardness.Ordinary

/-- **Lemma 45.1 (the cases)**, as printed, for twinned Hadamard matrices given by a code.
(a) The case is computed from the code (`branchOf`, computable; at an ordinary code its value is
the order one, or the vanishing of the odd moments, of the sheet, and at a sorted code the
vanishing of the odd moments on both sides), and all moments at odd degrees of a twin class with
`t` colours vanish iff those at the odd degrees below `2t` do. (b) In the cases (3) and (4) a
finite list of candidates is computed (`primCands`), with a computable check of exact arithmetic
(`primaryCertFull`), such that a candidate that passes the check is candidate data for the matrix,
and some candidate passes if the matrix has finite type. (c) In the case (2) a finite list of codes
of bipartite blocks is computed (`secondCodeList`, at the degree `b` of the field, with
`n'_tor = secondOrd`), with a computable check (`secondCheck`), such that a member that passes the
check gives a twinned Hadamard matrix of the bipartite kind whose finite type implies that of the
matrix, and at finite type some member passes the check and has finite type; the members are the
matrices `B(x, α) = θ_x² R(a_x, α)` for the Hadamard matrices `R` of `n'_tor`th roots of unity of
the list `secondList`, which has at most `n'_tor ^ (m²)` members. -/
theorem lemma_45_1_printed_core :
    -- (a)
    (Computable branchOf ∧
      (∀ {q : ℕ} {P : Presentation q} {c : SheetCode} (_hd : Denotes c (.ordinary P))
        (sheet : (EdgeProblem.ordinary P).IsSheet),
        (branchOf c = .orderOne ↔ (Evaluation.Parity.sheetLift P sheet).order = 1) ∧
        (branchOf c = .ordinaryEven ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
          Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet)) ∧
        (branchOf c = .ordinaryOdd ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
          ¬ Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet))) ∧
      (∀ {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SheetCode}
        (_hd : Denotes c (.sorted F B)) (Lf : PeriodicLift fun x y => F.complexEmbedding (B x y)),
        (branchOf c = .orderOne ↔ Lf.order = 1) ∧
        (branchOf c = .sortedEven ↔ 2 ≤ Lf.order ∧
          OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose) ∧
        (branchOf c = .sortedOdd ↔ 2 ≤ Lf.order ∧
          ¬ (OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose))) ∧
      (∀ {ι : Type} [Fintype ι] (z : ι → ℂ), (∀ n, Odd n → ∑ i, z i ^ n = 0) ↔
        ∀ n, Odd n → n < 2 * Fintype.card ι → ∑ i, z i ^ n = 0)) ∧
    -- (b)
    (Computable primCands ∧ Computable (fun p : SheetCode × PrimCert => primaryCertFull p.1 p.2) ∧
      PrimarySoundC primaryCertFull ∧ PrimaryCompleteB primaryCertFull primCands) ∧
    -- (c)
    ((Computable fun p : SheetCode × ℕ => secondCodeList p.1 p.2) ∧
      (Computable fun p : (SheetCode × ℕ) × List (List ℕ) => secondCheck p.1.1 p.1.2 p.2) ∧
      (∀ (m n : ℕ) [NeZero m] [NeZero n], (secondList m n).card ≤ n ^ (m ^ 2)) ∧
      ∀ {q : ℕ} {P : Presentation q} {c : SheetCode} (_hd : Denotes c (.ordinary P)) (L : OrdLift P)
        (_hdiag : ∀ a, L.core a a = 1) (_h2 : 2 ≤ secondClasses c),
        ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
          (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧
          (OddMomentsVanish L' → ∀ k ∈ secondCodeList c P.field.dimension,
            secondCheck c P.field.dimension k = true →
            Nonempty (PeriodicLift (memberB L' (Matrix.of fun a α =>
              Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
            ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
              (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
                  kAt k a α) x α) →
              (EdgeProblem.sorted F B).FRT → (EdgeProblem.ordinary P).FRT) ∧
          ((EdgeProblem.ordinary P).FRT → ∃ k ∈ secondCodeList c P.field.dimension,
            secondCheck c P.field.dimension k = true ∧
            ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
              (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
                  kAt k a α) x α) ∧
              (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT)) :=
  ⟨⟨branchOf_computable, fun hd sheet => branchOf_ordinary hd sheet,
      fun hd Lf => branchOf_sorted hd Lf, fun z => oddMoments_vanish_iff_below z⟩,
    ⟨primCands_computable, primaryCertFull_computable, primaryCertFull_soundC,
      primaryCertFull_completeB⟩,
    ⟨secondCodeList_computable, secondCheck_computable, fun m n _ _ => card_secondList_le m n,
      fun hd L hdiag h2 => secondCode_lemma45_1c hd L hdiag h2⟩⟩

end Cases

/-- `fourCycleOf_sum_out₂`, in plain letters: the inverse of the four-cycle carries the all-ones
vector across, second output. -/
theorem fourCycleOf_sum_out2 {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHadamard)
    (hsym : ∀ i j, H i j = H j i) (d a b : Fin n) :
    ∑ e', SymPlGH.Paper.OddMoment.fourCycleOf H (d, e') (a, b) = if d = b then 1 else 0 :=
  SymPlGH.Paper.OddMoment.fourCycleOf_sum_out₂ hH hsym d a b

end SymPlGH.Paper.PartsPrinted
