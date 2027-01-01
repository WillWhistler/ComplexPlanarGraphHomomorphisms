module

public import SymPlGH.Evaluation.Odd.Record.TypeLift
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyReorder
public import SymPlGH.Evaluation.Odd.Record.TwistedRecord
public import SymPlGH.Even.Direct.Even.EvenRouteForced

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twist of the typed datum

Lemma 13.19, read in the labelled frame of Section 14: on the
even record datum of the typed names (`typedDatum`) the letter `(x, λ)` passes the frame by the untyped carrier of
`x` relabelled by `λ`, so its passage is the untyped passage conjugated by the copy reorder `A_λ` of the regular range.
Read in the record field through the section of the complex embedding, the copy reorders are the twist of the datum.

* `embMat`, `embMat_mul`, `embMat_kronecker`, `embMat_adj`: matrices over the record field read in `ℂ`.
* `compPass_reindex`, `typedNameCarriers_pass`, `typedDatum_letterCarrier_pass`: the carrier of a typed letter of
  the typed datum is the global carrier of its name at its lift.
* `typedDatum_complexPassage`, `embMat_routeLifted_passage`: the passage of the lifted letter `a` at the lift `l` is
  the compressed passage of the global carrier of its name at `l`.
* `typedTwist`, `typedTwist_laws`, `typedTwist_twistsLetters`: the copy reorders read in the record field satisfy the
  twist laws (a unitary representation by automorphisms of the compressed frame algebra moving the slot action), and
  they twist the typed letters, when the section of the complex embedding is a section on their entries (which are
  algebraic, `copyReorderComp_algebraic`).
* `typedDatum_readerCount`: a typed letter has as many readers as the points of the physical code of its name.
* `copyReorderComp_compSlotImage`, `copyReorderComp_slotIdem`, `copyReorderComp_actionReader`,
  `copyReorderComp_typedReader`, `typedDatum_complexReader`, `embMat_routeLifted_reader`,
  `typedTwist_twistsReaders`: the copy reorders move the slot images, the coordinate idempotents of the slots and the
  opened readers of the actions from a copy to the moved copy; a typed name is read at the lift `μ` by the copy of
  global sort `μ⁻¹ v`, so the readers of the lifted letters at two lifts are conjugate by the copy reorder of the
  quotient of the lifts.
* `typedDatum_routeLiftRecord_sum`: the twisted record identity of the route on the typed datum.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Opened SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Kronecker

/-! ## Matrices over the record field read in `ℂ` -/

section Embed

variable {L : ExactFieldPresentation}

/-- A matrix over the record field read in `ℂ` by the complex embedding. -/
def embMat {m n : Type} (M : Matrix m n L.K) : Matrix m n ℂ := M.map L.complexEmbedding

/-- The complex image of matrices is injective. -/
theorem embMat_injective {m n : Type} {M M' : Matrix m n L.K} (h : embMat M = embMat M') : M = M' := by
  ext i j
  exact L.complexEmbedding.injective (congrFun (congrFun h i) j)

/-- The complex image is multiplicative. -/
theorem embMat_mul {m n o : Type} [Fintype n] (M : Matrix m n L.K) (M' : Matrix n o L.K) :
    embMat (M * M') = embMat M * embMat M' :=
  Matrix.map_mul

/-- The complex image commutes with Kronecker products. -/
theorem embMat_kronecker {m n m' n' : Type} (M : Matrix m n L.K) (M' : Matrix m' n' L.K) :
    embMat (M ⊗ₖ M') = embMat M ⊗ₖ embMat M' := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [embMat, kroneckerMap_apply]

/-- The complex image of the identity is the identity. -/
theorem embMat_one {m : Type} [DecidableEq m] : embMat (1 : Matrix m m L.K) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The complex image of the record adjoint is the conjugate transpose. -/
theorem embMat_adj (R : RecordDatum L) (laws : R.Laws) {m n : Type} (M : Matrix m n L.K) :
    embMat (R.adj M) = (embMat M)ᴴ := by
  ext i j
  simp [embMat, RecordDatum.adj, laws.conj_embedding, Matrix.conjTranspose_apply]

/-- A complex matrix lifted by a section of the complex embedding on its entries reads back in `ℂ`. -/
theorem embMat_map {m n : Type} {f : ℂ → L.K} (M : Matrix m n ℂ)
    (hM : ∀ i j, L.complexEmbedding (f (M i j)) = M i j) : embMat (M.map f) = M := by
  ext i j
  exact hM i j

end Embed

/-! ## The carriers of the typed datum -/

section Carriers

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **Renumbering the carrier renumbers the compressed passage.** -/
theorem compPass_reindex {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (P : F.Carrier Y) (P' : F.Carrier Y') (e : Y' ≃ Y)
    (hP : ∀ s (y : Y') (p q : F.X s) (y' : Y'), P.pass s (e y, p) (q, e y') = P'.pass s (y, p) (q, y'))
    {N : ℕ} (sort : Fin N → σ) {k : ℕ} (ι : Matrix (F.Tup sort) (Fin k) ℂ) (y : Y') (v u : Fin k) (y' : Y') :
    F.compPass P sort ι (e y, v) (u, e y') = F.compPass P' sort ι (y, v) (u, y') := by
  have hb : ∀ s (p q : F.X s),
      passageBlock (P.pass s) p q = (passageBlock (P'.pass s) p q).submatrix e.symm e.symm := by
    intro s p q
    ext y₀ z₀
    simp only [passageBlock, submatrix_apply]
    have h := hP s (e.symm y₀) p q (e.symm z₀)
    simp only [Equiv.apply_symm_apply] at h
    exact h
  have hf : ∀ (y y' : Y') (a c : F.Tup sort),
      F.framePassage P sort (e y, a) (c, e y') = F.framePassage P' sort (y, a) (c, y') := by
    intro y y' a c
    change cableBlocks (fun i => P.pass (sort i)) a c (e y) (e y') = cableBlocks (fun i => P'.pass (sort i)) a c y y'
    unfold cableBlocks
    simp only [hb]
    rw [prod_ofFn_submatrix_equiv e.symm (fun i => passageBlock (P'.pass (sort i)) (a i) (c i))]
    simp
  have hfp : F.framePassage P sort = (F.framePassage P' sort).submatrix
      (Equiv.prodCongr e.symm (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) e.symm) := by
    ext ⟨y₀, a⟩ ⟨c, z₀⟩
    have h := hf (e.symm y₀) (e.symm z₀) a c
    simp only [Equiv.apply_symm_apply] at h
    simpa using h
  have h1 : ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) = ((1 : Matrix Y' Y' ℂ) ⊗ₖ ιᴴ).submatrix
      (Equiv.prodCongr e.symm (Equiv.refl _)) (Equiv.prodCongr e.symm (Equiv.refl _)) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [kroneckerMap_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  have h2 : (ι ⊗ₖ (1 : Matrix Y Y ℂ)) = (ι ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix
      (Equiv.prodCongr (Equiv.refl _) e.symm) (Equiv.prodCongr (Equiv.refl _) e.symm) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [kroneckerMap_apply, Matrix.one_apply, e.symm.injective.eq_iff]
  have hc : F.compPass P sort ι = (F.compPass P' sort ι).submatrix
      (Equiv.prodCongr e.symm (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) e.symm) := by
    rw [CodeFamily.compPass, CodeFamily.compPass, h1, hfp, h2, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
  rw [hc]
  simp

end Carriers

section TypedCarriers

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R)
  (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))

/-- The carrier of a typed name at its value. -/
theorem typedCarrier_pass_aux (v : ℕ) (hv : (Nat.unpair v).1 ∈ names) {n : ℕ} {l : Equiv.Perm R}
    (h : v = typedName R n l) (hn : n ∈ names) (o : Bool) (c : LocalCode R)
    (e : Fin (dimOf n) ≃ Fin (typedDimOf dimOf v)) (he : ∀ y, (e y : ℕ) = y) (y : Fin (dimOf n))
    (p q : (localFamily (R := R) F₀).X c) (y' : Fin (dimOf n)) :
    (((N (Nat.unpair v).1 hv).typed (typedLift R (Nat.unpair v).2)).carrier o).pass c (e y, p) (q, e y') =
      (((N n hn).typed l).carrier o).pass c (y, p) (q, y') := by
  subst h
  have key : ∀ (m' : ℕ) (hm : m' ∈ names) (μ : Equiv.Perm R) (e' : Fin (dimOf n) ≃ Fin (dimOf m')),
      (∀ y, (e' y : ℕ) = y) → m' = n → μ = l →
        (((N m' hm).typed μ).carrier o).pass c (e' y, p) (q, e' y') =
          (((N n hn).typed l).carrier o).pass c (y, p) (q, y') := by
    rintro m' hm μ e' he' rfl rfl
    have : e' = Equiv.refl _ := Equiv.ext fun y => Fin.ext (he' y)
    subst this
    rfl
  exact key _ hv _ e he (typedName_name R n l) (typedName_lift R n l)

/-- **The carrier of a typed name** (Section 14): at a typed name `(n, l)` the carriers of the typed
names are those of the name `n` typed at `l`. -/
theorem typedNameCarriers_pass (i : Fin (typedNames R names).length) {n : ℕ} {l : Equiv.Perm R}
    (hi : (typedNames R names)[i] = typedName R n l) (hn : n ∈ names) (o : Bool) (c : LocalCode R)
    (e : Fin (dimOf n) ≃ Fin (typedDimOf dimOf (typedNames R names)[i])) (he : ∀ y, (e y : ℕ) = y)
    (y : Fin (dimOf n)) (p q : (localFamily (R := R) F₀).X c) (y' : Fin (dimOf n)) :
    ((typedNameCarriers σ' s₀ N i).carrier o).pass c (e y, p) (q, e y') =
      (((N n hn).typed l).carrier o).pass c (y, p) (q, y') :=
  typedCarrier_pass_aux σ' s₀ N _ _ hi hn o c e he y p q y'

/-- The typed codes read the physical code of the untyped one. -/
theorem forget_typed_sort {n : ℕ} {σ'' : Equiv.Perm R} : ∀ {s₀' : LocalCode R} (Nn : LabelledName F₀ n σ'' s₀')
    (μ : Equiv.Perm R) (o : Bool), LocalCode.forget ((Nn.typed μ).sort o) = LocalCode.forget s₀'
  | .inl _, _, _, _ => rfl
  | .inr _, _, _, _ => rfl

/-- The opened reader of a typed name at its value: at the typed name `(n, l)` the readers of the typed names are
those of the name `n` typed at `l`. -/
theorem typedReader_aux (v : ℕ) (hv : (Nat.unpair v).1 ∈ names) {n : ℕ} {l : Equiv.Perm R}
    (h : v = typedName R n l) (hn : n ∈ names) (o o' : Bool) (ho : o' = o) {m : ℕ}
    (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
    (e' : Fin (dimOf n) ≃ Fin (typedDimOf dimOf v)) (he : ∀ y, (e' y : ℕ) = y)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort
      (((N (Nat.unpair v).1 hv).typed (typedLift R (Nat.unpair v).2)).sort o')))
    (i' : Fin ((localFamily (R := R) F₀).slotCount sort (((N n hn).typed l).sort o))) (hi : (i : ℕ) = i') :
    (SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
        (SymPlGH.Even.Record.slotIdem Rs (((N (Nat.unpair v).1 hv).typed (typedLift R (Nat.unpair v).2)).sort o') i)
        (((N (Nat.unpair v).1 hv).typed (typedLift R (Nat.unpair v).2)).reader o').proj).submatrix
        (Prod.map id e') (Prod.map id e') =
      SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
        (SymPlGH.Even.Record.slotIdem Rs (((N n hn).typed l).sort o) i') (((N n hn).typed l).reader o).proj := by
  subst h
  have key : ∀ (m' : ℕ) (hm : m' ∈ names) (μ : Equiv.Perm R) (o'' : Bool) (e'' : Fin (dimOf n) ≃ Fin (dimOf m'))
      (i'' : Fin ((localFamily (R := R) F₀).slotCount sort (((N m' hm).typed μ).sort o''))),
      (∀ y, (e'' y : ℕ) = y) → m' = n → μ = l → o'' = o → (i'' : ℕ) = i' →
        (SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs (((N m' hm).typed μ).sort o'') i'')
          (((N m' hm).typed μ).reader o'').proj).submatrix (Prod.map id e'') (Prod.map id e'') =
        SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs (((N n hn).typed l).sort o) i') (((N n hn).typed l).reader o).proj := by
    rintro m' hm μ o'' e'' i'' he'' rfl rfl rfl hi''
    have h1 : e'' = Equiv.refl _ := Equiv.ext fun y => Fin.ext (he'' y)
    subst h1
    have h2 : i'' = i' := Fin.ext hi''
    subst h2
    rfl
  exact key _ hv _ o' e' i he (typedName_name R n l) (typedName_lift R n l) ho hi

end TypedCarriers

/-! ## The copy reorders move the readers -/

section CopyReaders

variable {R : Type} [Fintype R] [DecidableEq R] (F₀ : CodeFamily EntranceCode) {n : ℕ}
  (sort : Fin (n + 2) → LocalCode R)
  (hcount : ∀ (u : Equiv.Perm R) (c : LocalCode R), slotCount sort (LocalCode.relabel u c) = slotCount sort c)
  {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)

/-- **The copy reorders move the compressed slot images** (Lemma 13.19 and Section 14): the image of a point at a slot
goes to the image of the relabelled point at the moved slot. -/
theorem copyReorderComp_compSlotImage (u : Equiv.Perm R) (c : (localFamily (R := R) F₀).Pt) (j : Fin (n + 2)) :
    copyReorderComp F₀ sort hcount Rs u * (localFamily (R := R) F₀).compSlotImage sort Rs c j =
      (localFamily (R := R) F₀).compSlotImage sort Rs (relabelPt F₀ u c) (copySlotPerm sort hcount u j) := by
  unfold CodeFamily.compSlotImage
  rw [← Matrix.mul_assoc, ← ι_adj_copyReorder F₀ sort hcount Rs u, Matrix.mul_assoc]
  exact congrArg (Rs.ιᴴ * ·) (copyReorder_slotImageOn F₀ sort hcount u j c)

/-- The copy permutation moves the slot of number `i` of the code `s` to the slot of number `i` of `u s`. -/
theorem copySlotPerm_slotAt (u : Equiv.Perm R) (s : LocalCode R)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort s)) :
    copySlotPerm sort hcount u ((localFamily (R := R) F₀).slotAt sort s i) =
      (localFamily (R := R) F₀).slotAt sort (LocalCode.relabel u s) (finCongr (hcount u s).symm i) := by
  unfold copySlotPerm CodeFamily.slotAt
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- **The copy reorders move the coordinate idempotents of the slots** (Section 14): the idempotent of the point
`x` at the slot `i` of `s` goes to that of the relabelled point at the slot `i` of `u s`. -/
theorem copyReorderComp_slotIdem (u : Equiv.Perm R) (s : LocalCode R)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort s)) (x : (localFamily (R := R) F₀).X s) :
    copyReorderComp F₀ sort hcount Rs u *ᵥ SymPlGH.Even.Record.slotIdem Rs s i x =
      SymPlGH.Even.Record.slotIdem Rs (LocalCode.relabel u s) (finCongr (hcount u s).symm i)
        (relabelPointEquiv F₀ u s x) := by
  funext r
  have h := congrFun (congrFun (copyReorderComp_compSlotImage F₀ sort hcount Rs u ⟨s, x⟩
    ((localFamily (R := R) F₀).slotAt sort s i)) r) ()
  rw [copySlotPerm_slotAt F₀ sort hcount u s i] at h
  exact h

/-- **The copy reorders are automorphisms of the compressed frame product**, entrywise. -/
theorem copyReorderComp_mul_hom (u : Equiv.Perm R) (i a b : Fin k) :
    ∑ t, copyReorderComp F₀ sort hcount Rs u i t * (localFamily (R := R) F₀).compMulOf sort Rs.ι t (a, b) =
      ∑ s, ∑ s', (localFamily (R := R) F₀).compMulOf sort Rs.ι i (s, s') *
        copyReorderComp F₀ sort hcount Rs u s a * copyReorderComp F₀ sort hcount Rs u s' b := by
  have h := congrFun (congrFun (copyReorderComp_compMul F₀ sort hcount Rs u) i) (a, b)
  rw [CodeFamily.compMul_eq_compMulOf] at h
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, mul_assoc] using h

/-- **The copy reorders move the opened readers** (Lemma 13.19 and Section 14): the reader of an action at the slot `i`
of `s` goes to the reader of the same action at the slot `i` of `u s`. -/
theorem copyReorderComp_actionReader (u : Equiv.Perm R) (s : LocalCode R)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort s)) {Y : Type} [Fintype Y] [DecidableEq Y]
    (ρ : (localFamily (R := R) F₀).X s → Matrix Y Y ℂ) :
    (copyReorderComp F₀ sort hcount Rs u ⊗ₖ (1 : Matrix Y Y ℂ)) *
        SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs s i) ρ =
      SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (fun x => SymPlGH.Even.Record.slotIdem Rs (LocalCode.relabel u s) (finCongr (hcount u s).symm i)
            (relabelPointEquiv F₀ u s x)) ρ *
        (copyReorderComp F₀ sort hcount Rs u ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  refine SymPlGH.Even.Record.actionReader_transport _ _ _ _ ρ fun x => ?_
  rw [SymPlGH.Even.Record.hom_rightMulM _ _ (copyReorderComp_mul_hom F₀ sort hcount Rs u),
    copyReorderComp_slotIdem F₀ sort hcount Rs u s i x]

/-- Readers of an action at equal codes, equal slot numbers and equal projections are equal. -/
theorem actionReader_congr_sort {Y : Type} [Fintype Y] [DecidableEq Y] :
    ∀ (s s' : LocalCode R) (_ : s = s') (j : Fin ((localFamily (R := R) F₀).slotCount sort s))
      (j' : Fin ((localFamily (R := R) F₀).slotCount sort s')) (_ : (j : ℕ) = j')
      (ρ : (localFamily (R := R) F₀).X s → Matrix Y Y ℂ) (ρ' : (localFamily (R := R) F₀).X s' → Matrix Y Y ℂ)
      (_ : HEq ρ ρ'),
      SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs s j) ρ =
        SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs s' j') ρ' := by
  rintro s s' rfl j j' hj ρ ρ' hρ
  rw [Fin.ext hj, eq_of_heq hρ]

/-- **The copy reorders move the readers of a typed name between two lifts** (Section 14): at the lifts
`μ` and `ν` of its forward orientation a typed name is read by the copies of global sorts `μ⁻¹ v` and `ν⁻¹ v` (or by
the same pointed code) with the same projections, and the copy reorder of `ν⁻¹ μ` moves the first copy to the
second. -/
theorem copyReorderComp_typedReader {dm : ℕ} {σ'' : Equiv.Perm R} {s₀' : LocalCode R}
    (Nn : LabelledName F₀ dm σ'' s₀') (μ ν u : Equiv.Perm R) (hu : u = ν⁻¹ * μ) (o : Bool)
    (i : Fin ((localFamily (R := R) F₀).slotCount sort ((Nn.typed μ).sort o)))
    (i' : Fin ((localFamily (R := R) F₀).slotCount sort ((Nn.typed ν).sort o))) (hi : (i : ℕ) = i') :
    (copyReorderComp F₀ sort hcount Rs u ⊗ₖ (1 : Matrix (Fin dm) (Fin dm) ℂ)) *
        SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs ((Nn.typed μ).sort o) i) ((Nn.typed μ).reader o).proj =
      SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
          (SymPlGH.Even.Record.slotIdem Rs ((Nn.typed ν).sort o) i') ((Nn.typed ν).reader o).proj *
        (copyReorderComp F₀ sort hcount Rs u ⊗ₖ (1 : Matrix (Fin dm) (Fin dm) ℂ)) := by
  subst hu
  rw [copyReorderComp_actionReader F₀ sort hcount Rs]
  congr 1
  have hi' : ((finCongr (hcount (ν⁻¹ * μ) ((Nn.typed μ).sort o)).symm i : Fin _) : ℕ) = i' := by
    simpa using hi
  cases s₀' with
  | inl v =>
    have hs : LocalCode.relabel (ν⁻¹ * μ) (.inl (μ⁻¹ v)) = (.inl (ν⁻¹ v) : LocalCode R) := by
      simp [LocalCode.relabel, Equiv.Perm.mul_apply]
    cases o
    · exact actionReader_congr_sort F₀ sort Rs _ _ hs _ _ hi' _ _ HEq.rfl
    · exact actionReader_congr_sort F₀ sort Rs _ _ hs _ _ hi' _ _ HEq.rfl
  | inr b =>
    cases o
    · exact actionReader_congr_sort F₀ sort Rs _ _ rfl _ _ hi' _ _ HEq.rfl
    · exact actionReader_congr_sort F₀ sort Rs _ _ rfl _ _ hi' _ _ HEq.rfl

end CopyReaders

/-! ## The typed datum -/

section TypedDatum

variable {R : Type} [Fintype R] [DecidableEq R] {F₀ : CodeFamily EntranceCode} {names : List ℕ} {dimOf : ℕ → ℕ}
  (σ' : ℕ → Equiv.Perm R) (s₀ : ℕ → LocalCode R) (N : ∀ n, n ∈ names → LabelledName F₀ (dimOf n) (σ' n) (s₀ n))
  {K' : Type} [Field K'] {e : K' →+* ℂ} (names_pos : 0 < names.length) {m : ℕ}
  (sort : Fin (m + 2) → LocalCode R) {k : ℕ} (Rs : (localFamily (R := R) F₀).SlotResolution sort k)
  (full : ∀ s, (localFamily (R := R) F₀).slotCount sort s = Fintype.card ((localFamily (R := R) F₀).X s))
  (cross_algebraic : ∀ s t x y, IsAlgebraic ℚ ((localFamily (R := R) F₀).cross s t x y))
  (ι_algebraic : ∀ x i, IsAlgebraic ℚ (Rs.ι x i))
  (carrier_algebraic : ∀ n hn o s u v, IsAlgebraic ℚ (((N n hn).carrier o).pass s u v))
  (reader_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).reader.proj x u v))
  (readerDual_algebraic : ∀ n hn x u v, IsAlgebraic ℚ ((N n hn).readerDual.proj x u v))
  (coupons : ℕ) (couponWords : Fin coupons → Word × Word) (couponTable : Fin coupons → List ℕ → List ℕ → K')
  (table_algebraic : ∀ x, IsAlgebraic ℚ (e x)) (Aact : RangeActuals Rs)

/-- The name index of a typed name in the typed datum. -/
theorem typedDatum_getElem_nameIdx {n : ℕ} (hn : n ∈ names) (l : Equiv.Perm R) :
    (typedNames R names)[(typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).nameIdx
        (typedName R n l)] = typedName R n l := by
  have hmem : typedName R n l ∈ typedNames R names := typedName_mem R hn l
  have h : (typedNames R names).idxOf (typedName R n l) < (typedNames R names).length :=
    List.idxOf_lt_length_iff.mpr hmem
  simp [EvenDatumCore.nameIdx, h, List.getElem_idxOf]

/-- **The carrier of a typed letter of the typed datum** (Section 14): the letter `x` at the left lift `l`
passes the frame by the untyped carrier of `x` at the lift `l`, when the forward orientation of every name has the
permutation of its labelled name and the dual orientations have the inverse permutations. -/
theorem typedDatum_letterCarrier_pass (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) (x : Letter) (hx : x.1 ∈ names) (l : Equiv.Perm R)
    (c : LocalCode R)
    (e' : Fin (dimOf x.1) ≃ Fin ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).dim ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo
            (typedLetter s x l))))
    (he' : ∀ y, (e' y : ℕ) = y) (y : Fin (dimOf x.1)) (p q : (localFamily (R := R) F₀).X c) (y' : Fin (dimOf x.1)) :
    ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterCarrier
        ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
          readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo (typedLetter s x l))).pass c
        (e' y, p) (q, e' y') =
      (globalCarrier ((N x.1 hx).carrier x.2) l).pass c (y, p) (q, y') := by
  have hi : (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).lo (typedLetter s x l))] = typedName R x.1 (if x.2 then s x * l else l) := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, typedLetter]
    exact typedDatum_getElem_nameIdx σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact hx _
  have ho : orientOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo
        (typedLetter s x l)) = x.2 := by
    simp [EvenDatumCore.lo, typedLetter]
  have hlift : (if x.2 then σ' x.1 * (if x.2 then s x * l else l) else (if x.2 then s x * l else l)) = l := by
    obtain ⟨n, o⟩ := x
    cases o
    · rfl
    · have hm := mate (n, false)
      simp only [Bool.not_false] at hm
      simp only [ite_true]
      rw [hm, hcons, mul_inv_cancel_left]
  refine (typedNameCarriers_pass σ' s₀ N _ hi hx _ c e' he' y p q y').trans ?_
  rw [LabelledName.typed_carrier, ho, hlift]

/-- **The complex passage of a lifted letter of the typed datum** (Section 14): the passage of the untyped
letter `a` at the lift `l` is the compressed passage of the global carrier of its name at `l`. -/
theorem typedDatum_complexPassage (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)
    (l : Equiv.Perm R) (a : Fin (2 * names.length)) (y : Fin (dimOf names[nameOf a])) (v u : Fin k)
    (y' : Fin (dimOf names[nameOf a])) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.passage
        ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo l a)
        (((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).letterEquiv
            l a).symm y, v)
        (u, ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).letterEquiv
            l a).symm y') =
      (localFamily (R := R) F₀).compPass (globalCarrier ((N names[nameOf a] (List.getElem_mem _)).carrier (orientOf a)) l)
        sort Rs.ι (y, v) (u, y') := by
  rw [EvenDatumCore.complexData_passage]
  exact compPass_reindex (localFamily (R := R) F₀) _ _ _
    (fun c y p q y' => typedDatum_letterCarrier_pass σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s
      hcons mate (untypedLetter a) (List.getElem_mem _) l c _ (fun _ => rfl) y p q y') sort Rs.ι y v u y'

/-- **The passage of a lifted letter of the typed datum read in `ℂ`.** -/
theorem embMat_routeLifted_passage (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹) {L : ExactFieldPresentation} {f : ℂ → L.K} {conj : L.K →+* L.K}
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (laws : ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).Laws)
    (l : Equiv.Perm R) (a : Fin (2 * names.length)) :
    embMat (((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).passage
        laws l a).c) =
      (localFamily (R := R) F₀).compPass (globalCarrier ((N names[nameOf a] (List.getElem_mem _)).carrier (orientOf a)) l)
        sort Rs.ι := by
  ext ⟨y, v⟩ ⟨u, y'⟩
  refine (hf _ (ComplexRecordData.passage_mem _ _ _ _)).trans ?_
  exact typedDatum_complexPassage σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
    reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s hcons mate f conj l a
    y v u y'

variable {L : ExactFieldPresentation} (f : ℂ → L.K) (conj : L.K →+* L.K)

/-- **The twist of the typed datum** (Section 14): the copy reorders of the regular range read in the
record field. -/
def typedTwist (t : Equiv.Perm R) :
    Matrix ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).Reg
      ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).Reg L.K :=
  (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t).map f

/-- The complex image of the typed twist is the twist of the relabelled sorts. -/
theorem embMat_typedTwist
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) (t : Equiv.Perm R) :
    embMat (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj t) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t :=
  embMat_map _ (hfA t)

include cross_algebraic ι_algebraic in
/-- **The copy reorders of the regular range have algebraic entries** (so that a record field contains them). -/
theorem copyReorderComp_algebraic (t : Equiv.Perm R) :
    ∀ i j, IsAlgebraic ℚ (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) := by
  have hrel : ∀ v w, IsAlgebraic ℚ (cableRelabel (relabelPt F₀ t) (m + 2) v w) := fun v w =>
    SymPlGH.AlgEntries.indicator _
  have hmove := SymPlGH.AlgEntries.mul hrel ((localFamily (R := R) F₀).fρ_algebraic cross_algebraic m
    (copySlotPerm sort (slotCount_relabel_of_full sort F₀ full) t))
  have hreorder := SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul
    (SymPlGH.AlgEntries.conjTranspose ((localFamily (R := R) F₀).sectorMat_algebraic sort)) hmove)
    ((localFamily (R := R) F₀).sectorMat_algebraic sort)
  exact SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.mul (SymPlGH.AlgEntries.conjTranspose ι_algebraic) hreorder)
    ι_algebraic

/-- **The twist laws of the typed datum** (Section 14): read in the record field, the copy reorders
of the regular range are a unitary representation of the lifts by automorphisms of the compressed frame algebra (they
preserve the frame product and the frame unit) that moves the slot action by the conjugation of the slot
permutations, when the section of the complex embedding is a section on their entries. -/
theorem typedTwist_laws
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (laws : ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).Laws)
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) :
    TwistLaws ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj)
      (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
        readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj)
      (copySlotConj sort (slotCount_relabel_of_full sort F₀ full)) := by
  have hα : ∀ g', embMat (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).slotAction g') = Rs.α g' := fun g' =>
    embMat_map _ fun i j => hf _ (ComplexRecordData.slotAction_mem _ g' i j)
  have hm : embMat (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).mul) =
      (localFamily (R := R) F₀).compMul sort Rs.ι :=
    (embMat_map _ fun i p => hf _ (ComplexRecordData.mul_mem _ i p)).trans Rs.compMulOf_eq
  refine ⟨?_, fun t u => ?_, fun t => ?_, fun t g => ?_, fun t => ?_, fun t => ?_⟩
  · apply embMat_injective
    rw [embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA, embMat_one]
    exact copyReorderComp_one F₀ sort _ Rs
  · apply embMat_injective
    rw [embMat_mul]
    simp only [embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA]
    exact copyReorderComp_mul F₀ sort _ Rs t u
  · apply embMat_injective
    rw [embMat_mul, embMat_adj _ laws, embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f
      conj hfA, embMat_one]
    exact copyReorderComp_conjTranspose_mul F₀ sort _ Rs t
  · apply embMat_injective
    rw [embMat_mul, embMat_mul, hα g, hα (copySlotConj sort (slotCount_relabel_of_full sort F₀ full) t g)]
    simp only [embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA]
    exact copyReorderComp_slotAction F₀ sort _ Rs t g
  · apply embMat_injective
    rw [embMat_mul, embMat_mul, embMat_kronecker, hm]
    simp only [embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA]
    exact copyReorderComp_compMul F₀ sort _ Rs t
  · funext i
    apply L.complexEmbedding.injective
    have hu : ∀ j, L.complexEmbedding (((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
        carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
          Aact).datum f conj).unit j) = (localFamily (R := R) F₀).compUnit sort Rs.ι j :=
      fun j => hf _ (ComplexRecordData.unit_mem _ j)
    have hA' : ∀ j, L.complexEmbedding (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
        carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f
          conj t i j) = copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j :=
      fun j => hfA t i j
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hu, hA']
    exact congrFun (copyReorderComp_compUnit F₀ sort _ Rs t) i

/-- The passages of a letter at two lifts in `ℂ`: the conjugation by the copy reorder of their quotient. -/
theorem compPass_globalCarrier_quotient {Y : Type} [Fintype Y] [DecidableEq Y]
    (h : (localFamily (R := R) F₀).Carrier Y) (b d : Equiv.Perm R) :
    (localFamily (R := R) F₀).compPass (globalCarrier h d) sort Rs.ι =
      ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b)) *
        (localFamily (R := R) F₀).compPass (globalCarrier h b) sort Rs.ι *
        ((copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have e1 : ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b)) *
      ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs b)ᴴ =
      ((1 : Matrix Y Y ℂ) ⊗ₖ copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs d)ᴴ := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, copyReorderComp_conjTranspose,
      copyReorderComp_conjTranspose, ← mul_kronecker_mul, Matrix.one_mul, ← copyReorderComp_mul,
      show d⁻¹ * b * b⁻¹ = d⁻¹ by group]
  have e2 : (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs b ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b))ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs d ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [copyReorderComp_conjTranspose, ← mul_kronecker_mul, Matrix.one_mul, ← copyReorderComp_mul,
      show b * (d⁻¹ * b)⁻¹ = d by group]
  rw [compPass_globalCarrier F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs h d,
    compPass_globalCarrier F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs h b, ← e1, ← e2]
  simp only [Matrix.mul_assoc]

/-- **The typed letters of the typed datum are twisted by the copy reorders** (Section 14): the passage of a
lifted letter at the lift `d` is its passage at the lift `b` conjugated by `A_(d⁻¹ b)`. -/
theorem typedTwist_twistsLetters (s : Letter → Equiv.Perm R) (hcons : ∀ n, s (n, false) = σ' n)
    (mate : ∀ x : Letter, s (x.1, !x.2) = (s x)⁻¹)
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (laws : ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).Laws)
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) :
    TwistsLetters (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj)
      (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s) laws := by
  intro a b d
  apply embMat_injective
  rw [embMat_mul, embMat_mul, embMat_kronecker, embMat_kronecker, embMat_one, embMat_adj _ laws,
    embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA,
    embMat_routeLifted_passage σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s hcons mate hf laws,
    embMat_routeLifted_passage σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact s hcons mate hf laws]
  exact compPass_globalCarrier_quotient sort Rs full _ b d

/-- **The readers of the typed letters** (the hypothesis `hreaders` of the lifted terms): a typed letter of the typed
datum has as many readers as the points of the physical code of its name, at every lift. -/
theorem typedDatum_readerCount (s : Letter → Equiv.Perm R) (l : Equiv.Perm R)
    (a : Fin (2 * names.length)) :
    ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).datum f conj).readerCount
        ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo l a) =
      Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a]))) := by
  have hi : (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).lo (typedLetter s (untypedLetter a) l))] =
      typedName R names[nameOf a] (if orientOf a then s (untypedLetter a) * l else l) := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, typedLetter]
    exact typedDatum_getElem_nameIdx σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact
      (List.getElem_mem _) _
  set j := (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo l a with hj
  have h1 : LocalCode.forget ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterSort (nameOf j) (orientOf j)) =
      LocalCode.forget (s₀ (Nat.unpair (typedNames R names)[nameOf j]).1) :=
    forget_typed_sort (N (Nat.unpair (typedNames R names)[nameOf j]).1
      (name_mem_of_mem_typedNames R (List.getElem_mem _))) _ _
  have hsort : LocalCode.forget ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).letterSort (nameOf j) (orientOf j)) =
      LocalCode.forget (s₀ names[nameOf a]) := by
    rw [h1]
    change LocalCode.forget (s₀ (Nat.unpair (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo
      (typedLetter s (untypedLetter a) l))]).1) = _
    rw [hi, typedName_name]
  refine (full _).trans ?_
  exact congrArg (fun c => Fintype.card (F₀.X c)) hsort

/-- The coordinates of the regular summand and a one-letter word. -/
def letterCoords (k d : ℕ) : Fin k × (Fin d × Unit) ≃ Fin k × Fin d :=
  (Equiv.refl (Fin k)).prodCongr (Equiv.prodPUnit (Fin d))

include full in
/-- The readers of a typed name have as many slots as the points of the physical code of the name, at every lift. -/
theorem card_eq_slotCount_typed {n : ℕ} (hn : n ∈ names) (μ : Equiv.Perm R) (o : Bool) :
    Fintype.card (F₀.X (LocalCode.forget (s₀ n))) =
      (localFamily (R := R) F₀).slotCount sort (((N n hn).typed μ).sort o) := by
  refine ((full _).trans ?_).symm
  exact congrArg (fun c => Fintype.card (F₀.X c)) (forget_typed_sort (N n hn) μ o)

/-- **The complex reader of a lifted letter of the typed datum** (Lemma 13.19 and Section 14): the reader of the
untyped letter `a` at the lift `l` is the opened reader of its name typed at the lift of its forward orientation. -/
theorem typedDatum_complexReader (s : Letter → Equiv.Perm R) (l : Equiv.Perm R) (a : Fin (2 * names.length))
    (i : Fin (Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a])))))
    (i' : Fin ((localFamily (R := R) F₀).slotCount sort (((N names[nameOf a] (List.getElem_mem _)).typed
      (if orientOf a then s (untypedLetter a) * l else l)).sort (orientOf a)))) (hi : (i : ℕ) = i')
    (v u : Fin k) (y y' : Fin (dimOf names[nameOf a])) :
    (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.reader
        ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).lo l a)
        (finCongr (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s l a).symm i)
        (v, ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).letterEquiv
            l a).symm y)
        (u, ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).letterEquiv
            l a).symm y') =
      SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
        (SymPlGH.Even.Record.slotIdem Rs (((N names[nameOf a] (List.getElem_mem _)).typed
          (if orientOf a then s (untypedLetter a) * l else l)).sort (orientOf a)) i')
        (((N names[nameOf a] (List.getElem_mem _)).typed (if orientOf a then s (untypedLetter a) * l else l)).reader
          (orientOf a)).proj (v, y) (u, y') := by
  have hi' : (typedNames R names)[nameOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
      carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
        Aact).lo (typedLetter s (untypedLetter a) l))] =
      typedName R names[nameOf a] (if orientOf a then s (untypedLetter a) * l else l) := by
    simp only [EvenDatumCore.lo, nameOf_nameLetter, typedLetter]
    exact typedDatum_getElem_nameIdx σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact
      (List.getElem_mem _) _
  have ho : orientOf ((typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).lo
        (typedLetter s (untypedLetter a) l)) = orientOf a := by
    simp [EvenDatumCore.lo, typedLetter, untypedLetter]
  have key := typedReader_aux σ' s₀ N _ (name_mem_of_mem_typedNames R (List.getElem_mem _)) hi'
    (List.getElem_mem _) (orientOf a) _ ho sort Rs
    ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).letterEquiv
        l a).symm (fun _ => rfl)
    (finCongr (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s l a).symm i)
    i' (by simpa using hi)
  exact congrFun (congrFun key (v, y)) (u, y')

/-- **The reader of a lifted letter of the typed datum read in `ℂ`.** -/
theorem embMat_routeLifted_reader (s : Letter → Equiv.Perm R)
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (l : Equiv.Perm R) (a : Fin (2 * names.length))
    (i : Fin (Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a])))))
    (i' : Fin ((localFamily (R := R) F₀).slotCount sort (((N names[nameOf a] (List.getElem_mem _)).typed
      (if orientOf a then s (untypedLetter a) * l else l)).sort (orientOf a)))) (hi : (i : ℕ) = i') :
    embMat ((routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s).liftedReader
        (fun a => Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a]))))
        (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
          reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s) l a i) =
      (SymPlGH.Even.Record.actionReader ((localFamily (R := R) F₀).compMulOf sort Rs.ι)
        (SymPlGH.Even.Record.slotIdem Rs (((N names[nameOf a] (List.getElem_mem _)).typed
          (if orientOf a then s (untypedLetter a) * l else l)).sort (orientOf a)) i')
        (((N names[nameOf a] (List.getElem_mem _)).typed (if orientOf a then s (untypedLetter a) * l else l)).reader
          (orientOf a)).proj).submatrix (letterCoords k (dimOf names[nameOf a]))
        (letterCoords k (dimOf names[nameOf a])) := by
  ext ⟨v, y, ⟨⟩⟩ ⟨u, y', ⟨⟩⟩
  refine (hf _ (ComplexRecordData.reader_mem _ _ _ _ _)).trans ?_
  exact typedDatum_complexReader σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
    reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s l a i i' hi
    v u y y'

/-- **The readers of the typed letters of the typed datum are twisted by the copy reorders**
(Lemma 13.19 and Section 14):
the reader of a lifted letter at the lift `d` is its reader at the lift `b` conjugated by `A_(d⁻¹ b)`. -/
theorem typedTwist_twistsReaders (s : Letter → Equiv.Perm R)
    (hf : ∀ z ∈ (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact).complexData.entries,
        L.complexEmbedding (f z) = z)
    (hfA : ∀ t i j, L.complexEmbedding (f (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j)) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs t i j) :
    TwistsReaders (typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj)
      (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact) f conj s)
      (fun a => Fintype.card (F₀.X (LocalCode.forget (s₀ names[nameOf a]))))
      (typedDatum_readerCount σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
        reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s) := by
  intro a b d i
  have hu : d⁻¹ * b = (if orientOf a then s (untypedLetter a) * d else d)⁻¹ *
      (if orientOf a then s (untypedLetter a) * b else b) := by
    split_ifs <;> group
  have hkey := copyReorderComp_typedReader F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs
    (N names[nameOf a] (List.getElem_mem _)) (if orientOf a then s (untypedLetter a) * b else b)
    (if orientOf a then s (untypedLetter a) * d else d) (d⁻¹ * b) hu (orientOf a)
    (Fin.cast (card_eq_slotCount_typed σ' s₀ N sort full (List.getElem_mem _) _ (orientOf a)) i)
    (Fin.cast (card_eq_slotCount_typed σ' s₀ N sort full (List.getElem_mem _) _ (orientOf a)) i) rfl
  apply embMat_injective
  simp only [embMat_mul, embMat_kronecker, embMat_one]
  rw [embMat_typedTwist σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic reader_algebraic
      readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj hfA,
    embMat_routeLifted_reader σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s hf b a i
      (Fin.cast (card_eq_slotCount_typed σ' s₀ N sort full (List.getElem_mem _) _ (orientOf a)) i) rfl,
    embMat_routeLifted_reader σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic carrier_algebraic
      reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic Aact f conj s hf d a i
      (Fin.cast (card_eq_slotCount_typed σ' s₀ N sort full (List.getElem_mem _) _ (orientOf a)) i) rfl]
  have hone : (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b) ⊗ₖ
      (1 : Matrix (WordIdx (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic ι_algebraic
        carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable table_algebraic
          Aact) f conj s).dim [a]) (WordIdx (routeLifted (typedDatum σ' s₀ N names_pos sort Rs full cross_algebraic
            ι_algebraic carrier_algebraic reader_algebraic readerDual_algebraic coupons couponWords couponTable
              table_algebraic Aact) f conj s).dim [a]) ℂ)) =
      (copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b) ⊗ₖ
        (1 : Matrix (Fin (dimOf names[nameOf a])) (Fin (dimOf names[nameOf a])) ℂ)).submatrix
        (letterCoords k (dimOf names[nameOf a])) (letterCoords k (dimOf names[nameOf a])) := by
    ext ⟨v, y, ⟨⟩⟩ ⟨u, y', ⟨⟩⟩
    change copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b) v u *
        (1 : Matrix (Fin (dimOf names[nameOf a]) × Unit) (Fin (dimOf names[nameOf a]) × Unit) ℂ) (y, ()) (y', ()) =
      copyReorderComp F₀ sort (slotCount_relabel_of_full sort F₀ full) Rs (d⁻¹ * b) v u *
        (1 : Matrix (Fin (dimOf names[nameOf a])) (Fin (dimOf names[nameOf a])) ℂ) y y'
    congr 1
    by_cases h : y = y'
    · subst h
      rw [Matrix.one_apply_eq]
      exact (Matrix.one_apply_eq _).symm
    · rw [Matrix.one_apply_ne (fun e => h (congrArg Prod.fst e))]
      exact (Matrix.one_apply_ne h).symm
  have h1 := congrArg (fun M => M.submatrix (letterCoords k (dimOf names[nameOf a]))
    (letterCoords k (dimOf names[nameOf a]))) hkey
  simp only at h1
  rw [← Matrix.submatrix_mul_equiv _ _ _ (letterCoords k (dimOf names[nameOf a])) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (letterCoords k (dimOf names[nameOf a])) _, ← hone] at h1
  exact h1

end TypedDatum

end SymPlGH.Record.Direct
