module

public import SymPlGH.Evaluation.Ordinary.ClassEndRail
public import SymPlGH.Evaluation.Structural.CodeInput

@[expose] public section

attribute [local simp] Function.swap

/-!
# The finite-type inputs of the first opening on an ordinary sheet

Lemma 17.6 (transport of ranges: the closed compressions of
`P_K` by the strand crossings) and Lemma 13.1 (the diagonal lemma). The placed rectangles
are closed under composition, juxtaposition, the coherences and the adjoint, so every diagram whose
generators are placed is placed, or zero when a generator may be zero (`placed_read_of_gen`). Every
diagram of the code alphabet (the structural alphabet with `P_K`) is placed in the class library
when `P_K` is (`exists_placed_read_code`). The closed compression of Lemma 17.6 is `n⁻¹` times the read of an
explicit diagram (the strand closed by the COPY cup and cap around the pair crossing), so its
positive powers lie on finitely many rays (`codeTransportRays_left`); the mirror reading is the
pair-swapped compression, equal on the transpose-closed code (`codeTransportRays_right`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces Word
open OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Placement

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  {Lib : OrderedTensorLibrary (Fin n) ℂ}

local notation "PR" => PlacedRectangular Lib (RingHom.id ℂ)

/-- **Every diagram with placed generators is placed** (zero allowed when `Z` holds): if every generator reads as a
placed rectangle, or as zero when `Z` holds, then so does every diagram, since the placed rectangles are closed under
composition, juxtaposition, the coherences and the adjoint, and a zero factor makes the whole diagram zero. -/
theorem placed_read_of_gen {Z : Prop} (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    {G : Word Unit → Word Unit → Type} {rd : ∀ {X Y : Word Unit}, G X Y → Mat (fun _ : Unit => n) X Y}
    (hgen : ∀ {X Y : Word Unit} (g : G X Y), Nonempty (PR (rectOf n (rd g))) ∨ (rd g = 0 ∧ Z))
    {X Y : Word Unit} (d : Diagram G X Y) :
    Nonempty (PR (rectOf n ((Alphabet.mk (fun _ => n) G @rd).read' d))) ∨
      ((Alphabet.mk (fun _ => n) G @rd).read' d = 0 ∧ Z) := by
  induction d with
  | gen g => exact hgen g
  | id X =>
    exact Or.inl ⟨(idPlace hunit hwire hn (wlen X)).congr (rectOf_one n X).symm⟩
  | assoc X Y W =>
    exact Or.inl ⟨(castPlace hunit hwire hn (Nat.add_assoc (wlen X) (wlen Y) (wlen W))).congr
      (rectOf_ofEquiv n _ _ (flat_assoc n X Y W)).symm⟩
  | unitL X =>
    exact Or.inl ⟨(castPlace hunit hwire hn (Nat.zero_add (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitL n X)).symm⟩
  | unitR X =>
    exact Or.inl ⟨(castPlace hunit hwire hn (Nat.add_zero (wlen X))).congr
      (rectOf_ofEquiv n _ _ (flat_unitR n X)).symm⟩
  | comp g h ihg ihh =>
    rcases ihg with hg | hg
    · rcases ihh with hh | hh
      · obtain ⟨Fg⟩ := hg
        obtain ⟨Fh⟩ := hh
        exact Or.inl ⟨(Fg.series Fh).congr (rectOf_mul n _ _).symm⟩
      · refine Or.inr ⟨?_, hh.2⟩
        show _ * _ = 0
        rw [hh.1, Matrix.zero_mul]
    · refine Or.inr ⟨?_, hg.2⟩
      show _ * _ = 0
      rw [hg.1, Matrix.mul_zero]
  | tensor g h ihg ihh =>
    rcases ihg with hg | hg
    · rcases ihh with hh | hh
      · obtain ⟨Fg⟩ := hg
        obtain ⟨Fh⟩ := hh
        exact Or.inl ⟨(Fg.parallel Fh).congr (rectOf_kronecker n _ _).symm⟩
      · refine Or.inr ⟨?_, hh.2⟩
        show _ ⊗ₖ _ = 0
        rw [hh.1, Matrix.kronecker_zero]
    · refine Or.inr ⟨?_, hg.2⟩
      show _ ⊗ₖ _ = 0
      rw [hg.1, Matrix.zero_kronecker]
  | adjoint g ih =>
    rcases ih with hg | hg
    · obtain ⟨F⟩ := hg
      exact Or.inl ⟨(conjPlace hstar F).transpose.congr (rectOf_conjTranspose n _).symm⟩
    · refine Or.inr ⟨?_, hg.2⟩
      show (_)ᴴ = 0
      rw [hg.1, Matrix.conjTranspose_zero]

/-- **The generators of the code alphabet are placed** when `P_K` is. -/
theorem codeGen_placed (hn : 0 < n)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : Nonempty (PR (rectOf n (X := pair) (Y := pair) PK)))
    {X Y : Word Unit} (g : (codeAlphabet D PK).Gen X Y) :
    Nonempty (PR (rectOf n ((codeAlphabet D PK).read g))) := by
  rcases g with g | g
  · cases g with
    | copy => exact ⟨copyPlace D hcopy⟩
    | unit => exact ⟨unitStructPlace D hunit⟩
    | four => exact ⟨fourPlace D hn hfour⟩
  · cases g with
    | code => exact hPK

/-- **Every diagram of the code alphabet is placed** when `P_K` is. -/
theorem exists_placed_read_code (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : Nonempty (PR (rectOf n (X := pair) (Y := pair) PK)))
    {X Y : Word Unit} (d : Diagram (codeAlphabet D PK).Gen X Y) :
    Nonempty (PR (rectOf n ((codeAlphabet D PK).read' d))) :=
  (placed_read_of_gen (Z := False) (G := (codeAlphabet D PK).Gen) (rd := (codeAlphabet D PK).read) hn hstar
    hunit hwire (fun g => Or.inl (codeGen_placed D PK hn hunit hcopy hfour hPK g)) d).resolve_right fun h => h.2

end Placement

section Diagrams

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

local notation "V" => (Word.letter () : Word Unit)

/-- The four-cycle in the code alphabet. -/
def cFour : Diagram (codeAlphabet D PK).Gen (.tensor V V) (.tensor V V) :=
  .gen (Sum.inl StructuralGen.four)

/-- An operator on the first two of three letters. -/
def cRail12 (X : Diagram (codeAlphabet D PK).Gen (.tensor V V) (.tensor V V)) :
    Diagram (codeAlphabet D PK).Gen (.tensor V (.tensor V V)) (.tensor V (.tensor V V)) :=
  .comp (.comp (.adjoint (.assoc V V V)) (.tensor X (.id _))) (.assoc V V V)

/-- The crossing `c_(C,V)` of the pair over the strand. -/
def cPairCross : Diagram (codeAlphabet D PK).Gen (.tensor (.tensor V V) V) (.tensor V (.tensor V V)) :=
  .comp (.comp (.assoc V V V) (.tensor (.id V) (cFour D PK))) (cRail12 D PK (cFour D PK))

/-- `c_(C,V) (P_K ⊗ 1) c_(C,V)*`. -/
def cConj : Diagram (codeAlphabet D PK).Gen (.tensor V (.tensor V V)) (.tensor V (.tensor V V)) :=
  .comp (.comp (.adjoint (cPairCross D PK)) (.tensor (.gen (Sum.inr CodeGen.code)) (.id V)))
    (cPairCross D PK)

/-- The COPY cup. -/
def cCoev : Diagram (codeAlphabet D PK).Gen .empty (.tensor V V) :=
  .comp (.gen (Sum.inl StructuralGen.unit)) (.gen (Sum.inl StructuralGen.copy))

/-- The strand closed around `c_(C,V) (P_K ⊗ 1) c_(C,V)*` by the cup and the cap. -/
def cClose : Diagram (codeAlphabet D PK).Gen (.tensor V V) (.tensor V V) :=
  .comp (.comp (.comp (.comp (.comp (.comp (.adjoint (.unitL (.tensor V V)))
    (.tensor (cCoev D PK) (.id (.tensor V V)))) (.assoc V V (.tensor V V)))
    (.tensor (.id V) (cConj D PK))) (.adjoint (.assoc V V (.tensor V V))))
    (.tensor (.adjoint (cCoev D PK)) (.id (.tensor V V)))) (.unitL (.tensor V V))

/-- The reading of the rail diagram on the first two wires is `rail12` of the reading of the inner
    diagram. -/
theorem read_cRail12 (X) :
    (codeAlphabet D PK).read' (cRail12 D PK X) =
      rail12 ((codeAlphabet D PK).read' X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [cRail12, Alphabet.read', Matrix.mul_assoc]
  rw [ofEquiv_mul_apply, ofEquiv_adj, mul_ofEquiv_apply']
  simp [rail12, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The reading of the pair crossing diagram is the pair crossing. -/
theorem read_cPairCross : (codeAlphabet D PK).read' (cPairCross D PK) = pairCross D PK := by
  rw [pairCross_eq]
  simp only [cPairCross, Alphabet.read']
  rw [read_cRail12, rail23_eq, Matrix.mul_assoc]
  rfl

/-- The reading of the conjugation diagram is the pair crossing after the code projection. -/
theorem read_cConj : (codeAlphabet D PK).read' (cConj D PK) =
    pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (pairCross D PK)ᴴ := by
  simp only [cConj, Alphabet.read']
  rw [read_cPairCross, Matrix.mul_assoc]
  rfl

/-- The reading of the pair coevaluation is the indicator of `x = y`. -/
theorem read_cCoev_fin (x y : Fin n) (u : Unit) :
    (codeAlphabet D PK).read' (cCoev D PK) (x, y) u = if x = y then 1 else 0 := by
  show (copyMatrix (Fin n) * unitMatrix (n := n)) (x, y) u = _
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [copyMatrix, unitMatrix, eq_comm]
  · intro b _ hb
    simp [copyMatrix, Ne.symm hb]
  · simp

/-- The reading of the coevaluation diagram is the indicator of `x = y`. -/
theorem read_cCoev (x y : Index (codeAlphabet D PK).dim V) (u : Unit) :
    (codeAlphabet D PK).read' (cCoev D PK) (x, y) u = if x = y then 1 else 0 :=
  read_cCoev_fin D PK x y u

/-- Each entry of the reading of the closing diagram is the sum over `x` of the reading of the
    conjugation diagram at `(x, a')` and `(x, a)`. -/
theorem read_cClose_apply (a' a : Index (codeAlphabet D PK).dim (.tensor V V)) :
    (codeAlphabet D PK).read' (cClose D PK) a' a =
      ∑ x : Index (codeAlphabet D PK).dim V,
        (codeAlphabet D PK).read' (cConj D PK) (x, a') (x, a) := by
  simp only [cClose, Alphabet.read']
  rw [ofEquiv_mul_apply, kron_one_mul_apply']
  simp only [ofEquiv_adj, ofEquiv_mul_apply, one_kron_mul_apply, kron_one_mul_apply',
    Matrix.conjTranspose_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.uniqueProd_symm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [read_cCoev D PK x x]
    simp only [ite_true, star_one, one_mul]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single a.1]
      · rw [Finset.sum_eq_single a.2]
        · simp only [Fintype.sum_unique, read_cCoev D PK x x, ofEquiv_apply]
          simp
        · intro b _ hb
          simp only [Fintype.sum_unique, ofEquiv_apply]
          have : ¬ ((default : Unit), (a.1, b)) = (Equiv.uniqueProd _ Unit).symm a := by
            intro h
            apply hb
            have := congrArg (fun p => p.2.2) h
            simpa using this
          simp [this]
          intro h
          exact absurd (congrArg Prod.snd h) hb
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [Fintype.sum_unique, ofEquiv_apply]
        have : ¬ ((default : Unit), (b, c)) = (Equiv.uniqueProd _ Unit).symm a := by
          intro h
          apply hb
          have := congrArg (fun p => p.2.1) h
          simpa using this
        simp [this]
        intro h
        exact absurd (congrArg Prod.fst h) hb
      · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
      simp only [Fintype.sum_unique, read_cCoev D PK x b]
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    rw [read_cCoev D PK x b]
    simp only [Ne.symm hb, ite_false, star_zero, zero_mul]
  · simp

end Diagrams

section Rays

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
  {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- The closed compression of Lemma 17.6 is `n⁻¹` times the read of `cClose`. -/
theorem closeOuter_eq_read :
    closeOuter (pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (pairCross D PK)ᴴ) =
      (n : ℂ)⁻¹ • ((codeAlphabet D PK).read' (cClose D PK) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
  ext a' a
  show _ = (n : ℂ)⁻¹ * (codeAlphabet D PK).read' (cClose D PK) a' a
  rw [show (codeAlphabet D PK).read' (cClose D PK) a' a = _ from read_cClose_apply D PK a' a]
  simp only [closeOuter, Fintype.card_fin]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (congrFun (congrFun (read_cConj D PK) _) _).symm

/-- **Finite type of the closed compression of Lemma 17.6** in a library holding the structural
gadgets and `P_K`. -/
theorem finitePowerRays_closeOuter (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : Nonempty (PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := pair) (Y := pair) PK)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    FinitePowerRays (closeOuter (pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (pairCross D PK)ᴴ)) := by
  obtain ⟨P⟩ := exists_placed_read_code D PK hn hstar hunit hwire hcopy hfour hPK (cClose D PK)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : rectOf n ((codeAlphabet D PK).read' (cClose D PK)) =
      (n : ℂ) • (closeOuter (pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (pairCross D PK)ᴴ)).submatrix (finTwoArrowEquiv (Fin n)) (finTwoArrowEquiv (Fin n)) := by
    refine Matrix.ext fun (y : Fin 2 → Fin n) (x : Fin 2 → Fin n) => ?_
    have h := congrFun (congrFun (closeOuter_eq_read D PK) (y 0, y 1)) (x 0, x 1)
    show (codeAlphabet D PK).read' (cClose D PK) (y 0, y 1) (x 0, x 1) =
      (n : ℂ) * closeOuter (pairCross D PK * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
        (pairCross D PK)ᴴ) (y 0, y 1) (x 0, x 1)
    rw [h]
    show _ = (n : ℂ) * ((n : ℂ)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hn', one_mul]
    rfl
  exact PlacedRectangular.finite_pairPowerRays _ (unscale hn' (P.congr e)) finite

end Rays

section Mirror

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- The four-cycle is invariant under swapping both pairs. -/
theorem fourCycle_swap (d u a c : Fin n) : fourCycle D (d, u) (a, c) = fourCycle D (u, d) (c, a) := by
  simp only [fourCycle]
  rw [D.symmetric u d, D.symmetric c a]
  ring

/-- The pair swap `(w₀, w₁) ↦ (w₁, w₀)`. -/
abbrev pairSwap (n : ℕ) : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodComm (Fin n) (Fin n)

/-- **The mirror reading of the strand crossing is the pair crossing with both pairs swapped.** -/
theorem mirrorReading_strandCross :
    mirrorReading (strandCross D PK) = (pairCross D PK).submatrix
      (Equiv.prodCongr (Equiv.refl (Fin n)) (pairSwap n)) (Equiv.prodCongr (pairSwap n) (Equiv.refl (Fin n))) := by
  ext ⟨e', w'₀, w'₁⟩ ⟨⟨w₀, w₁⟩, e⟩
  simp only [mirrorReading, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  rw [strandCross_apply, pairCross_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [fourCycle_swap D e' w'₁ w₁ y, fourCycle_swap D y w'₀ w₀ e, mul_comm]

/-- Closing the outer wires commutes with conjugate reindexing. -/
theorem closeOuter_submatrix_conj (M : Matrix (Fin n × (Fin n × Fin n)) ((Fin n × Fin n) × Fin n) ℂ) :
    closeOuter (M.submatrix (Equiv.prodCongr (Equiv.refl (Fin n)) (pairSwap n))
        (Equiv.prodCongr (pairSwap n) (Equiv.refl (Fin n))) * (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (M.submatrix (Equiv.prodCongr (Equiv.refl (Fin n)) (pairSwap n))
        (Equiv.prodCongr (pairSwap n) (Equiv.refl (Fin n))))ᴴ) =
    (closeOuter (M * ((PK.submatrix (pairSwap n) (pairSwap n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *
      Mᴴ)).submatrix (pairSwap n) (pairSwap n) := by
  set f := Equiv.prodCongr (Equiv.refl (Fin n)) (pairSwap n)
  set g := Equiv.prodCongr (pairSwap n) (Equiv.refl (Fin n))
  have hX : (PK ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) =
      ((PK.submatrix (pairSwap n) (pairSwap n)) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)).submatrix g g := by
    ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [g, Matrix.kroneckerMap_apply]
  rw [hX, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext a b
  simp only [closeOuter, Matrix.submatrix_apply, f]
  rfl

/-- Finitely many power rays are invariant under reindexing. -/
theorem finitePowerRays_submatrix {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (e : ι ≃ ι) (h : FinitePowerRays M) : FinitePowerRays (M.submatrix e e) := by
  unfold FinitePowerRays at *
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
    { toFun := fun A => A.submatrix e e
      map_add' := fun A B => by rw [Matrix.submatrix_add]; rfl
      map_smul' := fun c A => by rw [Matrix.submatrix_smul]; rfl }
  have pw : ∀ j : ℕ, (M.submatrix e e) ^ (j + 1) = Φ (M ^ (j + 1)) := by
    intro j
    induction j with
    | zero => simp only [zero_add, pow_one]; rfl
    | succ j ih =>
      rw [pow_succ, ih, pow_succ M (j + 1)]
      show (M ^ (j + 1)).submatrix e e * M.submatrix e e = (M ^ (j + 1) * M).submatrix e e
      exact Matrix.submatrix_mul_equiv _ _ _ _ _
  refine (h.image (fun r => r.map Φ)).subset ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨projectiveRay ℂ (M ^ (j + 1)), ⟨j, rfl⟩, ?_⟩
  simp only [pw, projectiveRay]
  rw [Submodule.map_span, Set.image_singleton]

end Mirror

section Transport

variable {n : ℕ} {Lib : OrderedTensorLibrary (Fin n) ℂ}

/-- Reversing both cuts of a two-by-two rectangle: a reflection and a rotation of its contour. -/
def reversePlace2 {A : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ}
    (P : PlacedRectangular Lib (RingHom.id ℂ) A) :
    PlacedRectangular Lib (RingHom.id ℂ)
      (A.submatrix (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev)) where
  table := P.table.submatrix (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev)
  actual := by
    have h1 := Lib.reflect P.actual
    have h2 := Lib.rotateBlocks (a := 2) (b := 2) h1
    unfold OrderedTensorLibrary.Rectangular
    convert h2 using 1
    funext p
    simp only [ordinaryRectangularTensor, Matrix.submatrix_apply, Function.comp_def]
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  scale := P.scale
  nonzero := P.nonzero
  read := by
    ext y x
    exact congrFun (congrFun P.read _) _

variable (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- **The transport rays of Lemma 17.6** from a placement of `P_K` in a library holding the
structural gadgets with finitely many rays at four ports. -/
theorem codeTransportRays_of_placement (hn : 0 < n)
    (hstar : ∀ m f, f ∈ Lib.values m → (fun y => star (f y)) ∈ Lib.values m)
    (hunit : (fun _ : Fin 1 → Fin n => (1 : ℂ)) ∈ Lib.values 1)
    (hwire : (fun y : Fin 2 → Fin n => if y 1 = y 0 then (1 : ℂ) else 0) ∈ Lib.values 2)
    (hcopy : (fun y : Fin 3 → Fin n => if y 1 = y 0 ∧ y 2 = y 0 then (1 : ℂ) else 0) ∈
      Lib.values 3)
    (hfour : (fun y : Fin 4 → Fin n => D.H (y 2) (y 3) * D.H (y 1) (y 0) *
      star (D.H (y 2) (y 1)) * star (D.H (y 3) (y 0))) ∈ Lib.values 4)
    (hPK : PlacedRectangular Lib (RingHom.id ℂ) (rectOf n (X := pair) (Y := pair) (codePK C)))
    (finite : (projectiveRay ℂ '' Lib.values 4).Finite) :
    CodeTransportRays D C := by
  refine ⟨finitePowerRays_closeOuter D (codePK C) hn hstar hunit hwire hcopy hfour ⟨hPK⟩ finite, ?_⟩
  rw [mirrorReading_strandCross, closeOuter_submatrix_conj]
  apply finitePowerRays_submatrix
  have hsw : PlacedRectangular Lib (RingHom.id ℂ)
      (rectOf n (X := pair) (Y := pair) ((codePK C).submatrix (pairSwap n) (pairSwap n))) :=
    (reversePlace2 hPK).congr (by ext y x; rfl)
  exact finitePowerRays_closeOuter D ((codePK C).submatrix (pairSwap n) (pairSwap n)) hn hstar hunit
    hwire hcopy hfour ⟨hsw⟩ finite

end Transport

section Sheet

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The code projection of the atoms of a uniform code model is its common commutant
projection. -/
theorem codePK_codeAtomsOf {m : ℕ} [Nonempty (Fin m)]
    {Lib : OrderedTensorLibrary (Fin m) ℂ} (S : PlacedUniformCodeModel Lib (RingHom.id ℂ)) :
    codePK (codeAtomsOf S) = S.split.commutantChannel := by
  ext p q
  rw [commutantChannel_apply]
  simp only [codePK, codeIso, Matrix.mul_apply, Matrix.conjTranspose_apply, star_div₀,
    Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  have sq := sqrt_d_sq (codeAtomsOf S)
  have ne := sqrt_d_ne_zero (codeAtomsOf S)
  change _ = _ * starRingEnd ℂ _ / ((codeAtomsOf S).d : ℂ)
  rw [← sq]
  field_simp
  rfl

/-- **The transport rays of the code of an ordinary sheet.** -/
theorem codeTransportRays_of_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    CodeTransportRays (triangleDataOfLift L hdiag) (codeAtomsOf S) := by
  obtain ⟨T, actual, s, hs, read⟩ := S.codePlacement
  have hPK : PlacedRectangular (classLibrary L) (RingHom.id ℂ)
      (rectOf L.order (X := pair) (Y := pair) (codePK (codeAtomsOf S))) :=
    { table := T
      actual := actual
      scale := s
      nonzero := hs
      read := by
        rw [codePK_codeAtomsOf]
        exact read }
  exact codeTransportRays_of_placement (triangleDataOfLift L hdiag) (codeAtomsOf S) L.order_pos
    (fun _ _ hf => classLibrary_star L scale hf) (unit_mem L) (wire_mem L) (copy_mem L) (four_mem L)
    hPK (pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos ((ordinaryFRT_map_iff M ι).mpr frt) 4)

end Sheet

end SymPlGH.Evaluation.Ordinary
