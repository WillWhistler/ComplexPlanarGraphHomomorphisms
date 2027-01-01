module

public import SymPlGH.Paper.IndexInsertable
public import SymPlGH.Hardness.Ordinary.ClassNonnegative

/-!
# The class palette of an insertable list (Sections 18 and 31)

An insertable list of binaries on the colours, with the edge of the host in front, is a class
palette with one full domain and no unaries: a plane graph with the full-domain tag at every
vertex has the value of the same graph without the tags, and erasing the tags is computed in
polynomial time (`domainProductQuery_of_insertable`, `insertablePalette`). The palette carries
the edge of the host and every member of the list.

For insertable matrices on indices (`IndexListInsertable`) this gives:

* `levelAccess_of_indexListInsertable`: the list, with `H`, `H̄` and the identity, is carried by one
  binary palette on the indices with access to the host (the conclusion of `LevelAccess` for this
  list);
* `nonnegativeClass_of_indexListInsertable`: a real, symmetric, nonnegative member of the list
  has the structure of Liu and Meng when the problem of the host is not `#P`-hard.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.IndexInsertable

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Hardness.Ordinary SymPlGH
open SymPlGH.Paper.SeveralArguments
open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation PlanarHom.FiniteLanguageAliases
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} {P : Presentation q}

/-- The placement of the binaries of a list on one full domain: everything is allowed. -/
abbrev fullPlacement (b : ℕ) : Fin b → Fin 1 → Fin 1 → Prop := fun _ _ _ => True

/-- Erasing the full-domain tags of a typed input. -/
def eraseFullDomains (b : ℕ)
    (input : {g : MixedCode // EncodedGraph (fullPlacement b) NoUnaryPlacement g}) :
    {g : MixedCode // AllPlane b g} :=
  ⟨eraseDomains input.val, ⟨eraseDomains_valid _ input.property.planarValid.1,
    by simpa only [eraseDomains_underlying] using input.property.planarValid.2⟩⟩

/-- Erasing the full-domain tags is computed in polynomial time. -/
def eraseFullDomainsProgram (b : ℕ) :
    Program {g : MixedCode // EncodedGraph (fullPlacement b) NoUnaryPlacement g}
      {g : MixedCode // AllPlane b g}
      (MixedCode.encoding.restrict (EncodedGraph (fullPlacement b) NoUnaryPlacement)).toFinEncoding
      (MixedCode.encoding.restrict (AllPlane b)).toFinEncoding := by
  have h : FP (MixedCode.encoding.restrict (EncodedGraph (fullPlacement b) NoUnaryPlacement))
      MixedCode.encoding
      (fun input : {g : MixedCode // EncodedGraph (fullPlacement b) NoUnaryPlacement g} =>
        eraseDomains input.val) :=
    FP.transportInput Subtype.val (by intro _; rfl) fp_eraseDomains
  have typed : FP (MixedCode.encoding.restrict (EncodedGraph (fullPlacement b) NoUnaryPlacement))
      (MixedCode.encoding.restrict (AllPlane b)) (eraseFullDomains b) :=
    h.transportOutput (by intro _; rfl)
  exact typed.toLocalProgram _ (by intro _; rfl)

theorem extendedUnaries_fullDomain_one {K : Type} [CommSemiring K] (tag : Fin (0 + 1))
    (x : Fin q) : extendedUnaries (Fin.elim0 : Fin 0 → Fin q → K) (symmetricFullDomain q) tag x = 1 := by
  have atZero : tag = Fin.natAdd 0 (0 : Fin 1) := by
    apply Fin.ext
    have := tag.isLt
    omega
  rw [atZero]
  exact extendedUnaries_full _ _ _ rfl x

set_option backward.isDefEq.respectTransparency false in
/-- Erasing the full-domain tags keeps the value. -/
theorem eraseFullDomains_value {b : ℕ} {K : Type} [Field K] (M : Fin b → Matrix (Fin q) (Fin q) K)
    (input : {g : MixedCode // EncodedGraph (fullPlacement b) NoUnaryPlacement g}) :
    totalEvaluation M (Fin.elim0 : Fin 0 → Fin q → K) (fun _ => 1) (eraseFullDomains b input).val =
      totalEvaluation M (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → K) (symmetricFullDomain q))
        (fun _ => 1) input.val := by
  rw [totalEvaluation_valid _ _ _ _ (eraseFullDomains b input).property.1,
    totalEvaluation_valid _ _ _ _ input.property.planarValid.1]
  unfold MixedCode.evaluate
  apply Finset.sum_congr rfl
  intro assignment _
  have unit (m : ℕ × ℕ) : unaryValue input.val.vertices 1
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → K) (symmetricFullDomain q)) assignment m = 1 := by
    simp only [unaryValue, extendedUnaries_fullDomain_one, dite_eq_ite, ite_self]
  have unitProd : ((input.val.unaries).map (unaryValue input.val.vertices 1
      (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → K) (symmetricFullDomain q)) assignment)).prod =
        1 := by
    rw [funext unit]
    simp
  simp [eraseFullDomains, eraseDomains, unitProd]

/-- **The domain query of an insertable list**: the list with one full domain and no unaries. -/
theorem domainProductQuery_of_insertable {b : ℕ} (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (access : BinaryPaletteAccessOn (AllPlane b) P F M) :
    Nonempty (DomainProductQuery F.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → F.K) (fun _ => 1)
      (symmetricFullDomain q) (fullPlacement b) NoUnaryPlacement publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  obtain ⟨query⟩ := access
  let paid := query.precomposeInput (eraseFullDomainsProgram b)
  have read := funext (eraseFullDomains_value M)
  refine ⟨?_⟩
  change StructuredFiniteQuery _ _ _ _
    (fun input : {g : MixedCode // EncodedGraph (fullPlacement b) NoUnaryPlacement g} =>
      totalEvaluation M (extendedUnaries (Fin.elim0 : Fin 0 → Fin q → F.K) (symmetricFullDomain q))
        (fun _ => 1) input.val) (value P)
  rw [← read]
  exact paid

/-- **The class palette of an insertable list**: the edge of `P` and the list, on one full
domain. -/
def insertablePalette (F : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] F.K)
    (hlift : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z) {k : ℕ}
    (Ms : Fin k → Matrix (Fin q) (Fin q) F.K) (access : ColourListInsertable P F lift Ms) :
    ClassPalette P where
  F := F
  lift := lift
  lift_qbar z := SymPlGH.Bridge.qbarComplexEmbedding.injective (hlift z)
  b := k + 1
  u := 0
  dt := 1
  M := Fin.cons (fun x y => lift (P.interaction.table x y)) Ms
  U := Fin.elim0
  dom := symmetricFullDomain q
  B := fullPlacement (k + 1)
  T := NoUnaryPlacement
  tag := 0
  full := rfl
  access := domainProductQuery_of_insertable F _ access

/-- The class palette of an insertable list carries the edge. -/
theorem insertablePalette_carries_edge (F : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] F.K)
    (hlift : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z) {k : ℕ}
    (Ms : Fin k → Matrix (Fin q) (Fin q) F.K) (access : ColourListInsertable P F lift Ms) :
    (insertablePalette F lift hlift Ms access).Carries (edgeQbar P) :=
  ⟨(0 : Fin (k + 1)), trivial, fun _ _ => SymPlGH.Bridge.qbarComplexEmbedding.injective (hlift _)⟩

/-- The class palette of an insertable list carries every member of the list. -/
theorem insertablePalette_carries (F : ExactFieldPresentation) (lift : P.field.K →ₐ[ℚ] F.K)
    (hlift : ∀ z, F.complexEmbedding (lift z) = P.field.complexEmbedding z) {k : ℕ}
    (Ms : Fin k → Matrix (Fin q) (Fin q) F.K) (access : ColourListInsertable P F lift Ms)
    (i : Fin k) : (insertablePalette F lift hlift Ms access).Carries (fun x y => F.intoQbar (Ms i x y)) :=
  ⟨i.succ, trivial, fun _ _ => rfl⟩

/-- **A member of an insertable list on indices is read by a carried class matrix.** -/
theorem exists_carried_of_indexListInsertable (L : OrdLift P) {k : ℕ}
    {Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ} (h : IndexListInsertable L Xs) :
    ∃ Pal : ClassPalette P, Pal.Carries (edgeQbar P) ∧
      ∀ i, ∃ R : Matrix (Fin L.order) (Fin L.order) Qbar, Pal.Carries (classPullback L R) ∧
        ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R a b) = Xs i a b := by
  obtain ⟨F, lift, Ms, hlift, read, access⟩ := h
  refine ⟨insertablePalette F lift hlift Ms access,
    insertablePalette_carries_edge F lift hlift Ms access, fun i => ?_⟩
  let rep := classRep P L
  refine ⟨fun a b => F.intoQbar (Ms i (rep a) (rep b)), ?_, fun a b => ?_⟩
  · have e : (fun x y => F.intoQbar (Ms i x y)) =
        classPullback L (fun a b => F.intoQbar (Ms i (rep a) (rep b))) := by
      funext x y
      simp only [classPullback]
      congr 1
      apply F.complexEmbedding.injective
      rw [read, read, classRep_spec, classRep_spec]
    rw [← e]
    exact insertablePalette_carries F lift hlift Ms access i
  · change F.complexEmbedding (Ms i (rep a) (rep b)) = _
    rw [read, classRep_spec, classRep_spec]

/-- **Access of an insertable list on indices**: the list (real), with `H` (charge one), `H̄`
(charge minus one) and the identity (charge zero), is carried by one binary palette on the indices
with access to the problem of `P`. -/
theorem levelAccess_of_indexListInsertable (L : OrdLift P) {n : ℕ}
    (Ts : Fin n → Matrix (Fin L.order) (Fin L.order) ℝ)
    (h : IndexListInsertable L (fun i a b => (Ts i a b : ℂ))) :
    ∃ (F : ExactFieldPresentation) (b : ℕ) (M : Fin b → Matrix (Fin L.order) (Fin L.order) F.K)
      (charge : Fin b → ℤ) (one hp hm : Fin b) (lab : Fin n → Fin b),
      BinaryPaletteAccessU P F M charge ∧
      (∀ x y, M one x y = if x = y then 1 else 0) ∧ charge one = 0 ∧
      (∀ x y, F.complexEmbedding (M hp x y) = L.core x y) ∧ charge hp = 1 ∧
      (∀ x y, F.complexEmbedding (M hm x y) = (starRingEnd ℂ) (L.core x y)) ∧ charge hm = -1 ∧
      (∀ i x y, F.complexEmbedding (M (lab i) x y) = (Ts i x y : ℂ)) ∧ ∀ i, charge (lab i) = 0 := by
  obtain ⟨Pal, hedge, carried⟩ := exists_carried_of_indexListInsertable L h
  exact levelAccess_insertable L Pal hedge n Ts fun i => carried i

/-- **The planar nonnegative theorem for insertable matrices on indices**: a member of an
insertable list that is real, symmetric and nonnegative has the structure of Liu and Meng, when the
problem of `P` is not `#P`-hard. -/
theorem nonnegativeClass_of_indexListInsertable (L : OrdLift P) (nh : ¬ IsTuringHard P) {k : ℕ}
    {Xs : Fin k → Matrix (Fin L.order) (Fin L.order) ℂ} (h : IndexListInsertable L Xs) (i : Fin k)
    (X : Matrix (Fin L.order) (Fin L.order) ℝ) (hX : ∀ a b, Xs i a b = (X a b : ℂ))
    (hsym : ∀ a b, X a b = X b a) (hnn : ∀ a b, 0 ≤ X a b) :
    PlanarHom.Structures.NonnegativeClass X := by
  obtain ⟨Pal, -, carried⟩ := exists_carried_of_indexListInsertable L h
  obtain ⟨R, carries, readR⟩ := carried i
  have hRsym (a b : Fin L.order) : R a b = R b a := by
    apply SymPlGH.Bridge.qbarComplexEmbedding.injective
    rw [readR, readR, hX, hX, hsym]
  obtain ⟨Q, readQ, nhQ⟩ := Pal.exists_notHard_classPresentation carries hRsym nh
  have readC (a b : Fin L.order) :
      Q.field.complexEmbedding (Q.interaction.table a b) = (X a b : ℂ) := by
    change SymPlGH.Bridge.qbarComplexEmbedding (Q.field.intoQbar _) = _
    rw [readQ, readR, hX]
  have classifies := realNonnegative_publicClass_of_notHard Q
    (fun a b => ⟨X a b, readC a b⟩)
    (fun a b => by rw [readC, Complex.ofReal_re]; exact hnn a b) nhQ
  simp only [readC, Complex.ofReal_re] at classifies
  exact classifies

end SymPlGH.Paper.IndexInsertable
