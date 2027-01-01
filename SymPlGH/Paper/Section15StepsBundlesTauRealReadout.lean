module

public import SymPlGH.Paper.Section15StepsBundlesTauRealNatural
public import SymPlGH.Paper.Section15StepsBundlesTauRealHost
public import SymPlGH.Paper.Section15StepsLiftsStringRealisations

/-!
# Section 15.11, Lemma 15.56 (v): the readouts of the strings and the passages of the further lists

The readouts `J_W : H ⊗ W ⊗ M → 𝒩 ⊗ (Vᵛ V Vᵛ V)^n` of Lemma 15.46 commute with the passages of the further lists `ℛ`:
through `H ⊗ W ⊗ M` by `Φ_H`, `ρ_W^*` and `Φ_M` (`hwmPass`), through `𝒩 ⊗ (Vᵛ V Vᵛ V)^n` by `Φ` (`longStrPass`). By
induction on the string: the empty string is read out by the normalised cap, a letter by `ε (1_H ⊗ ȷ ⊗ 1_M)`, and a
longer string by `ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)` with the splitter `F_W` (`Section15StepsBundlesTauRealHost`).

* `rhoNil_transparent`, `rhoWord_cons_adjoint`: the passage of `ℛ` through the empty string and through `l W`.
* `framePassage_objLetter`: a dual letter passes `ℛ` as the letter (the blocks are self-adjoint).
* `jmath_rho_natural`, `letterReadout_rho_natural`, `letterString_rho_natural`: the readout of a letter.
* `capRow_rho_natural`: the readout of the empty string.
* `juxtMat_eq_composite`, `juxtMat_rho_natural`: the readout of a juxtaposition.
* `stringJ_rho_natural`, `placeReadout_natural`: **every readout of Lemma 15.46 commutes with the passages of `ℛ`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {X X' Y Y' V : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]
  [Fintype Y'] [DecidableEq Y']

/-- The entries of `(A ⊗ B) Z`. -/
theorem kronProd_mul_entry (A : Matrix X X' ℂ) (B : Matrix Y Y' ℂ) (Z : Matrix (X' × Y') V ℂ) (x : X) (y : Y) (v : V) :
    ((A ⊗ₖ B) * Z) (x, y) v = ∑ a, ∑ b, A x a * B y b * Z (a, b) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

/-- **The relabelling matrix of a map of coordinates**, `e_a ↦ e_{f a}` read from the left: `(relabelL f) a c = [c = f a]`. -/
def relabelL {Z : Type} [DecidableEq Z] (f : X → Z) : Matrix X Z ℂ := Matrix.of fun a c => if c = f a then 1 else 0

/-- **The relabelling matrix of a map of coordinates**, read from the right: `(relabelR g) c p = [c = g p]`. -/
def relabelR {Z W : Type} [DecidableEq Z] (g : W → Z) : Matrix Z W ℂ := Matrix.of fun c p => if c = g p then 1 else 0

/-- The entries of a matrix after a relabelling matrix. -/
theorem relabelL_mul_apply {Z : Type} [Fintype Z] [DecidableEq Z] (f : X → Z) (B : Matrix Z V ℂ) (x : X) (v : V) :
    (relabelL f * B) x v = B (f x) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · simp [relabelL]
  · intro c _ h; simp [relabelL, h]
  · simp

/-- The entries of a matrix before a relabelling matrix. -/
theorem mul_relabelR_apply {Z W : Type} [Fintype Z] [DecidableEq Z] (g : W → Z) (B : Matrix V Z ℂ) (v : V) (w : W) :
    (B * relabelR g) v w = B v (g w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g w)]
  · simp [relabelR]
  · intro c _ h; simp [relabelR, h]
  · simp

/-- The cap read on `A ⊗ (U ⊗ B)` after the inclusion `𝒩 → 𝒩 ⊗ W`: the composite with the vectors `1`. -/
theorem capDrop_eq {G A B U W : Type} [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (Z : Matrix G (A × B) ℂ) :
    vecInsR (X := G) (fun _ : U => (1 : ℂ)) * Z *
        ((1 : Matrix A A ℂ) ⊗ₖ (vecInsL (X := B) (fun _ : W => (1 : ℂ)))ᴴ) =
      Matrix.of fun z p => Z z.1 (p.1, p.2.2) := by
  ext ⟨z, u⟩ ⟨a, w, b⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, vecInsR, vecInsL, Matrix.one_apply, Matrix.kroneckerMap_apply]

/-- A matrix read through a relabelling of its columns. -/
theorem submatrix_eq_mul_relabelR {Z W : Type} [Fintype Z] [DecidableEq Z] (A : Matrix V Z ℂ) (g : W → Z) :
    A.submatrix id g = A * relabelR g := by
  ext v w
  rw [mul_relabelR_apply]
  rfl

/-- A sum over `A × (B × C)` as three sums. -/
theorem sum_triple {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (g : A × (B × C) → ℂ) :
    ∑ x, g x = ∑ a, ∑ b, ∑ c, g (a, (b, c)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- The sum collapsing the identity of `A ⊗ B` in a juxtaposition of readouts. -/
theorem juxt_sum_collapse {A B C E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [Fintype E] (J1 : A × (B × C) → ℂ) (Kb : E → ℂ) (Fm : C → E → ℂ) (x : A) (y : B) :
    ∑ a, ∑ b, J1 a * Kb b * ((1 : Matrix (A × B) (A × B) ℂ) (a.1, a.2.1) (x, y) * Fm a.2.2 b) =
      ∑ c, ∑ b, J1 (x, (y, c)) * Kb b * Fm c b := by
  rw [sum_triple]
  simp [Matrix.one_apply, Prod.ext_iff, ite_and]

/-- **The relabelling `A ⊗ (B ⊗ C) ⊗ E → (A ⊗ B) ⊗ (C ⊗ E)` as associators.** -/
theorem relabelL_regroup_eq {A B C E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] [Fintype E] [DecidableEq E] :
    relabelL (fun a : (A × (B × C)) × E => (((a.1.1, a.1.2.1), (a.1.2.2, a.2)) : (A × B) × (C × E))) =
      ((Carrier.assocMat A B C)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * Carrier.assocMat (A × B) C E := by
  ext ⟨⟨a, b, c⟩, e⟩ ⟨⟨a', b'⟩, c', e'⟩
  simp [relabelL, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Carrier.assocMat, Matrix.conjTranspose_apply, Prod.ext_iff, ite_and]
  split_ifs <;> simp_all

/-- **The relabelling `A ⊗ ((F ⊗ W) ⊗ Mm) → (A ⊗ V) ⊗ (W ⊗ Mm)`** along a map `ins : F → V`, as the relabelling of `F`
after associators. -/
theorem relabelR_split_eq {A F W Mm V : Type} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F] [Fintype W]
    [DecidableEq W] [Fintype Mm] [DecidableEq Mm] [Fintype V] [DecidableEq V] (ins : F → V) :
    relabelR (fun p : A × ((F × W) × Mm) => (((p.1, ins p.2.1.1), (p.2.1.2, p.2.2)) : (A × V) × (W × Mm))) =
      (((1 : Matrix A A ℂ) ⊗ₖ relabelR ins) ⊗ₖ (1 : Matrix (W × Mm) (W × Mm) ℂ)) *
        Carrier.assocMat A F (W × Mm) * ((1 : Matrix A A ℂ) ⊗ₖ (Carrier.assocMat F W Mm)ᴴ) := by
  ext ⟨⟨a, v⟩, w, m⟩ ⟨a', ⟨f', w'⟩, m'⟩
  simp [relabelR, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Carrier.assocMat, Matrix.conjTranspose_apply, Prod.ext_iff, ite_and]
  split_ifs <;> (try rw [Finset.sum_eq_single f']) <;> simp_all <;> intro b hb _ hfb <;> exact hb hfb.symm

end Generic

section Shores

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {n Pt : ℕ} (s : Fin (n + 2) → Bool) (t : Fin Pt → Bool) {pc : (shoreFamily M).Tup s → ℂ}

local notation "LS" => longStrPass (shoreKindCharts M) s t
local notation "Gm" => CodeFamily.Tup (shoreFamily M) s × strType q [true]
local notation "Gh" => CodeFamily.Tup (shoreFamily M) s × strType q [false]
local notation "ΦW" => fun (L : List FineLetter) => (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ

/-! ### The passages of the further lists through strings of fine classes -/

/-- **The further lists pass the empty string by the exchange**: the vector `1` of the empty string is transparent. -/
theorem rhoNil_transparent :
    Transparent (listRhoPass (shoreFamily M) t (wordCarrier M d []))ᴴ (fun _ : Unit => (1 : ℂ)) := by
  intro a b
  have e := listRhoPass_unitC (shoreFamily M) t
  change passageBlock (listRhoPass (shoreFamily M) t (CodeFamily.Carrier.unitC (shoreFamily M)))ᴴ a b *ᵥ _ = _
  rw [e]
  funext u
  by_cases h : a = b
  · subst h; simp [passageBlock, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  · simp [passageBlock, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, h, Ne.symm h]; rfl

/-- **The passage of the further lists through `l W` is the passage through `l`, then through `W`.** -/
theorem rhoWord_cons_adjoint (l : FineLetter) (L : List FineLetter) :
    (listRhoPass (shoreFamily M) t (wordCarrier M d (l :: L)))ᴴ =
      successiveCarrierPassage (listRhoPass (shoreFamily M) t (objLetterCarrier M d l))ᴴ
        (listRhoPass (shoreFamily M) t (wordCarrier M d L))ᴴ := by
  change (listRhoPass (shoreFamily M) t ((objLetterCarrier M d l).tensor (wordCarrier M d L)))ᴴ = _
  rw [listRhoPass_tensor, successiveCarrierPassage, conjTranspose_conjTranspose, conjTranspose_conjTranspose]

/-- The passages of the further lists through a string are unitary. -/
theorem rhoWord_adjoint_unitary {U : Type} [Fintype U] [DecidableEq U] (Pw : (shoreFamily M).Carrier U) :
    ((listRhoPass (shoreFamily M) t Pw)ᴴ)ᴴ * (listRhoPass (shoreFamily M) t Pw)ᴴ = 1 ∧
      (listRhoPass (shoreFamily M) t Pw)ᴴ * ((listRhoPass (shoreFamily M) t Pw)ᴴ)ᴴ = 1 := by
  obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) t Pw
  simp only [listRhoPass, conjTranspose_conjTranspose]
  exact ⟨u2, u1⟩

/-- **A dual letter passes the further lists as the letter**: the blocks of the passage of `ℛ` through a fine wire
are self-adjoint (Lemma 13.10). -/
theorem framePassage_objLetter (l : FineLetter) :
    (listRhoPass (shoreFamily M) t (objLetterCarrier M d l))ᴴ = (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ := by
  obtain ⟨b, du⟩ := l
  cases du
  · simp only [objLetterCarrier, Bool.false_eq_true, ite_false]
  · simp only [objLetterCarrier, ite_true]
    rw [← letterPassDual_listRhoPass]
    congr 1
    ext ⟨r, x⟩ ⟨x', r'⟩
    have h := congrFun (congrFun (rhoFine_block_herm M d t b x x') r) r'
    simp only [Matrix.conjTranspose_apply, passageBlock] at h
    simp only [letterPassDual, Matrix.of_apply]
    exact h

/-! ### The readout of a letter -/

/-- The second factor of `ȷ`: the unit of `𝒩` beside the vector `ȷ(e_φ)` of `V Vᵛ`. -/
theorem jmath_eq_returning_vecInsL (l : FineLetter) :
    jmath M d s pc l = returning (shoreKindCharts M) s pc [true, false] *
      (vecInsL (X := strType q [true, false]) ((shoreFamily M).frameUnit s) * jmathLeg M d l.1) := by
  unfold jmath
  congr 1
  ext ⟨z, w⟩ φ
  simp only [vecInsL, Matrix.mul_apply, Matrix.of_apply, jmathVec, jmathLeg, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

include xfer roots conj keep positive in
/-- **`ȷ` commutes with the passages of the further lists** (Lemma 15.56 (iii)), at a place: through the fine wire by
the passage of its carrier, through `𝒩 ⊗ V Vᵛ` by `Φ`. -/
theorem jmath_rho_natural (hpc : IsPlace M s pc) (l : FineLetter) :
    CommutesPass (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ (LS [true, false]) (jmath M d s pc l) := by
  have h1 : CommutesPass (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ
      ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true, false]) t) (jmathLeg M d l.1) := by
    have k := framePassage_hom_kron (jmathLeg_hom M d l.1) t
    unfold CommutesPass
    rw [listRhoPass, conjTranspose_conjTranspose]
    exact k
  have h2 := commutesPass_vecInsL (c := (shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [true, false]) t)
    (frameUnit_transparent_rho (shoreFamily M) s t)
  have h3 := returning_longListPass M s t hpc [true, false]
  rw [jmath_eq_returning_vecInsL]
  exact (h1.passComp h2).passComp h3

/-- The readout of a letter, with the regrouping as a matrix. -/
theorem letterReadout_eq_mul (l : FineLetter) :
    letterReadout M d s pc l =
      strConcatTo (shoreKindCharts M) s [false, true, false] [true] realString rfl *
        ((strConcatTo (shoreKindCharts M) s [false] [true, false] [false, true, false] rfl *
            ((1 : Matrix (Gh) (Gh) ℂ) ⊗ₖ jmath M d s pc l)) ⊗ₖ (1 : Matrix (Gm) (Gm) ℂ)) *
        Carrier.assocMat (Gh) (fineWire d l.1) (Gm) := by
  ext z ⟨h, φ, m⟩
  rw [Carrier.mul_assocMat_apply]
  rfl

include xfer roots conj keep positive in
/-- **The readout `ε (1_H ⊗ ȷ ⊗ 1_M)` of a letter commutes with the passages of the further lists**, at a place. -/
theorem letterReadout_rho_natural (hpc : IsPlace M s pc) (l : FineLetter) :
    CommutesPass
      (successiveCarrierPassage (LS [false])
        (successiveCarrierPassage (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ (LS [true])))
      (LS realString) (letterReadout M d s pc l) := by
  have a1 := commutesPass_assoc (LS [false]) (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ (LS [true])
  have j1 := (CommutesPass.passOne (cX := LS [false])).passKron
    (jmath_rho_natural M xfer roots conj keep positive d s t hpc l)
  have e1 := strConcatTo_longStrPass (shoreKindCharts M) s t [false] [true, false] [false, true, false] rfl
  have k1 := (j1.passComp e1).passKron (CommutesPass.passOne (cX := LS [true]))
  have e2 := strConcatTo_longStrPass (shoreKindCharts M) s t [false, true, false] [true] realString rfl
  rw [letterReadout_eq_mul]
  simpa only [Matrix.mul_assoc] using (a1.passComp k1).passComp e2

/-- The readout of the string `[l]` is the readout of the letter after the right unitor of the empty string. -/
theorem letterString_eq_mul (l : FineLetter) :
    letterString M d s pc l = letterReadout M d s pc l *
      ((1 : Matrix (Gh) (Gh) ℂ) ⊗ₖ (Carrier.rightUnitorMat (fineWire d l.1) ⊗ₖ (1 : Matrix (Gm) (Gm) ℂ))) := by
  unfold letterString letterReadoutAt
  rw [submatrix_eq_mul_relabelR]
  refine congrArg (letterReadout M d s pc l * ·) ?_
  ext ⟨h', φ', m'⟩ ⟨h, ⟨φ, u⟩, m⟩
  change (if (h', (φ', m')) = (h, (φ, m)) then (1 : ℂ) else 0) =
    (1 : Matrix (Gh) (Gh) ℂ) h' h * (Carrier.rightUnitorMat (fineWire d l.1) φ' (φ, u) * (1 : Matrix (Gm) (Gm) ℂ) m' m)
  simp only [Matrix.one_apply, Carrier.rightUnitorMat, Matrix.of_apply]
  split_ifs <;> simp_all

include xfer roots conj keep positive in
/-- **The readout of the string of one letter commutes with the passages of the further lists**, at a place, for
letters and dual letters. -/
theorem letterString_rho_natural (hpc : IsPlace M s pc) (l : FineLetter) :
    CommutesPass (hwmPass M d s t [l]) (LS (realPow (wordLen [l]))) (letterString M d s pc l) := by
  have hR : CommutesPass (listRhoPass (shoreFamily M) t (wordCarrier M d [l]))ᴴ
      (listRhoPass (shoreFamily M) t (fineCarrier M d l.1))ᴴ (Carrier.rightUnitorMat (fineWire d l.1)) := by
    rw [← framePassage_objLetter M d t l]
    unfold CommutesPass
    simp only [listRhoPass, conjTranspose_conjTranspose]
    exact framePassage_hom_kron (CodeFamily.Carrier.hom_rightUnitor (objLetterCarrier M d l)) t
  have k := (CommutesPass.passOne (cX := LS [false])).passKron (hR.passKron (CommutesPass.passOne (cX := LS [true])))
  rw [letterString_eq_mul]
  exact k.passComp (letterReadout_rho_natural M xfer roots conj keep positive d s t hpc l)

/-! ### The readout of the empty string -/

/-- The readout of the empty string as a composite: the empty string dropped, the cap, the inclusion `𝒩 → 𝒩 ⊗ ∅`. -/
theorem capRow_eq_mul (lam : ℂ) :
    capRow M d s pc lam = lam⁻¹ • (vecInsR (X := CodeFamily.Tup (shoreFamily M) s)
        (fun _ : strType q (realPow (wordLen ([] : List FineLetter))) => (1 : ℂ)) *
      legCap (shoreKindCharts M) s pc *
      ((1 : Matrix (Gh) (Gh) ℂ) ⊗ₖ (vecInsL (X := Gm) (fun _ : stringWire d [] => (1 : ℂ)))ᴴ)) := by
  rw [capDrop_eq]
  ext z p
  rfl

include xfer roots conj keep positive in
/-- **The readout of the empty string commutes with the passages of the further lists**, at a place. -/
theorem capRow_rho_natural (hpc : IsPlace M s pc) (lam : ℂ) :
    CommutesPass (hwmPass M d s t []) (LS (realPow (wordLen ([] : List FineLetter)))) (capRow M d s pc lam) := by
  have hu := rhoWord_adjoint_unitary M t (wordCarrier M d [])
  have hM := longStrPass_unitary (shoreKindCharts M) s t [true]
  have hs := successiveCarrierPassage_unitary (listRhoPass (shoreFamily M) t (wordCarrier M d []))ᴴ (LS [true])
    hu.1 hu.2 hM.2 hM.1
  have hv : CommutesPass (LS [true]) (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d []))ᴴ
      (LS [true])) (vecInsL (X := Gm) (fun _ : stringWire d [] => (1 : ℂ))) :=
    commutesPass_vecInsL (rhoNil_transparent M d t)
  have hdrop := hv.adjoint_of_passUnitary hM.1 hs.1
  have k := (CommutesPass.passOne (cX := LS [false])).passKron hdrop
  have kc := legCap_longStrPass M s t pc hpc
  have ki : CommutesPass (listRhoPass (shoreFamily M) s (longTailCarrier (shoreFamily M) t))
      (LS (realPow (wordLen ([] : List FineLetter))))
      (vecInsR (X := CodeFamily.Tup (shoreFamily M) s)
        (fun _ : strType q (realPow (wordLen ([] : List FineLetter))) => (1 : ℂ))) :=
    nilIns_longStrPass M s t
  have kk := ((k.passComp kc).passComp ki).passSmul lam⁻¹
  rw [capRow_eq_mul]
  simpa only [Matrix.mul_assoc] using kk

/-! ### The readout of a juxtaposition -/

variable {FP : ∀ T : List Bool, FinePasses (shoreKindCharts M) s (shoreFineWires M d) pc (padded T)}

/-- **The readout of a juxtaposition as a composite**: `ε (J₁ ⊗ J₂) γ (1 ⊗ F_W) α`, with the relabellings `γ` and `α`. -/
theorem juxtMat_eq_composite (l : FineLetter) (L₂ : List FineLetter)
    (J₁ : Matrix (CodeFamily.Tup (shoreFamily M) s × strType q (realPow (wordLen [l]))) (Gh × (stringWire d [l] × Gm)) ℂ)
    (J₂ : Matrix (CodeFamily.Tup (shoreFamily M) s × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ) :
    juxtMat M d s pc FP [l] L₂ J₁ J₂ =
      strConcatTo (shoreKindCharts M) s (realPow (wordLen [l])) (realPow (wordLen L₂))
          (realPow (wordLen ([l] ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append]) *
        (J₁ ⊗ₖ J₂) *
        relabelL (fun a : (Gh × (stringWire d [l] × Gm)) × (Gh × (stringWire d L₂ × Gm)) =>
          (((a.1.1, a.1.2.1), (a.1.2.2, a.2)) : (Gh × stringWire d [l]) × (Gm × (Gh × (stringWire d L₂ × Gm))))) *
        ((1 : Matrix (Gh × stringWire d [l]) (Gh × stringWire d [l]) ℂ) ⊗ₖ hostSplitter FP L₂) *
        relabelR (fun p : Gh × (stringWire d (l :: L₂) × Gm) =>
          (((p.1, (p.2.1.1, ())), (p.2.1.2, p.2.2)) : (Gh × stringWire d [l]) × (stringWire d L₂ × Gm))) := by
  ext z ⟨h, ⟨φ, w⟩, m⟩
  rw [mul_relabelR_apply]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [juxtMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  congr 1
  rw [kronProd_mul_entry]
  simp only [relabelL_mul_apply, mul_relabelR_apply, Matrix.kroneckerMap_apply]
  refine Eq.trans ?_ (juxt_sum_collapse (fun a => J₁ r₁ a) (fun b => J₂ r₂ b)
    (fun c b => hostSplitter FP L₂ (c, b) (w, m)) h ((φ, ()) : stringWire d [l])).symm
  refine Finset.sum_congr rfl fun m₀ _ => ?_
  exact (sum_triple (fun b => J₁ r₁ (h, (((φ, ()) : stringWire d [l]), m₀)) * J₂ r₂ b *
    hostSplitter FP L₂ (m₀, b) (w, m))).symm


include xfer roots conj keep positive in
/-- **The readout of a juxtaposition commutes with the passages of the further lists** (Lemma 15.56 (v)), at a place:
if the readouts `J_{[l]}` and `J_W` do, so does `ε (J_{[l]} ⊗ J_W)(1 ⊗ F_W)`. -/
theorem juxtMat_rho_natural (hpc : IsPlace M s pc) (l : FineLetter) (L₂ : List FineLetter)
    (J₁ : Matrix (CodeFamily.Tup (shoreFamily M) s × strType q (realPow (wordLen [l]))) (Gh × (stringWire d [l] × Gm)) ℂ)
    (J₂ : Matrix (CodeFamily.Tup (shoreFamily M) s × strType q (realPow (wordLen L₂))) (Gh × (stringWire d L₂ × Gm)) ℂ)
    (hJ₁ : CommutesPass (hwmPass M d s t [l]) (LS (realPow (wordLen [l]))) J₁)
    (hJ₂ : CommutesPass (hwmPass M d s t L₂) (LS (realPow (wordLen L₂))) J₂) :
    CommutesPass (hwmPass M d s t (l :: L₂)) (LS (realPow (wordLen ([l] ++ L₂))))
      (juxtMat M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) [l] L₂ J₁ J₂) := by
  set Φo := (listRhoPass (shoreFamily M) t (objLetterCarrier M d l))ᴴ with hΦo
  set Φ0 := (listRhoPass (shoreFamily M) t (wordCarrier M d []))ᴴ with hΦ0
  set Φ1 := (listRhoPass (shoreFamily M) t (wordCarrier M d [l]))ᴴ with hΦ1
  set Φ2 := (listRhoPass (shoreFamily M) t (wordCarrier M d L₂))ᴴ with hΦ2
  have e1 : Φ1 = successiveCarrierPassage Φo Φ0 := rhoWord_cons_adjoint M d t l []
  have e12 : (listRhoPass (shoreFamily M) t (wordCarrier M d (l :: L₂)))ᴴ = successiveCarrierPassage Φo Φ2 :=
    rhoWord_cons_adjoint M d t l L₂
  -- the relabelling `α`
  have s1 := (CommutesPass.passOne (cX := LS [false])).passKron
    ((commutesPass_assoc Φo Φ2 (LS [true])).adjoint_of_unitary assocMat_unitary.1 assocMat_unitary.2)
  have s2 := commutesPass_assoc (LS [false]) Φo (successiveCarrierPassage Φ2 (LS [true]))
  have hU : CommutesPass Φo Φ1 (relabelR (fun φ : fineWire d l.1 => ((φ, ()) : stringWire d [l]))) := by
    have eU : relabelR (fun φ : fineWire d l.1 => ((φ, ()) : stringWire d [l])) =
        vecInsR (X := fineWire d l.1) (fun _ : stringWire d [] => (1 : ℂ)) := by
      ext ⟨φ, u⟩ φ'
      cases u
      simp only [relabelR, vecInsR, Matrix.of_apply, mul_one]
      by_cases h : φ = φ'
      · subst h; simp
      · simp only [h, ite_false]
        exact ite_eq_right_iff.mpr fun e => absurd (congrArg (fun x : fineWire d l.1 × Unit => x.1) e) h
    have h0 := commutesPass_vecInsR (c := Φo) (rhoNil_transparent M d t)
    rw [e1]
    erw [eU]
    exact h0
  have s3 := ((CommutesPass.passOne (cX := LS [false])).passKron hU).passKron
    (CommutesPass.passOne (cX := successiveCarrierPassage Φ2 (LS [true])))
  -- the splitter
  have s4 := (CommutesPass.passOne (cX := successiveCarrierPassage (LS [false]) Φ1)).passKron
    (hostSplitter_rho_braid M xfer roots conj keep positive d s t hpc L₂)
  -- the relabelling `γ`
  have s5 := commutesPass_assoc (successiveCarrierPassage (LS [false]) Φ1) (LS [true])
    (successiveCarrierPassage (LS [false]) (successiveCarrierPassage Φ2 (LS [true])))
  have s6 := ((commutesPass_assoc (LS [false]) Φ1 (LS [true])).adjoint_of_unitary assocMat_unitary.1
    assocMat_unitary.2).passKron
    (CommutesPass.passOne (cX := successiveCarrierPassage (LS [false]) (successiveCarrierPassage Φ2 (LS [true]))))
  -- the two readouts and the concatenation
  have s7 := hJ₁.passKron hJ₂
  have s8 := strConcatTo_longStrPass (shoreKindCharts M) s t (realPow (wordLen [l])) (realPow (wordLen L₂))
    (realPow (wordLen ([l] ++ L₂))) (by rw [realPow_append, wordLen, wordLen, wordLen, List.length_append])
  have hR : relabelR (fun p : Gh × (stringWire d (l :: L₂) × Gm) =>
        (((p.1, (p.2.1.1, ())), (p.2.1.2, p.2.2)) : (Gh × stringWire d [l]) × (stringWire d L₂ × Gm))) =
      (((1 : Matrix (Gh) (Gh) ℂ) ⊗ₖ relabelR (fun φ : fineWire d l.1 => ((φ, ()) : stringWire d [l]))) ⊗ₖ
          (1 : Matrix (stringWire d L₂ × Gm) (stringWire d L₂ × Gm) ℂ)) *
        Carrier.assocMat (Gh) (fineWire d l.1) (stringWire d L₂ × Gm) *
        ((1 : Matrix (Gh) (Gh) ℂ) ⊗ₖ (Carrier.assocMat (fineWire d l.1) (stringWire d L₂) (Gm))ᴴ) :=
    relabelR_split_eq (A := Gh) (F := fineWire d l.1) (W := stringWire d L₂) (Mm := Gm) (V := stringWire d [l])
      (fun φ => ((φ, ()) : stringWire d [l]))
  have ra : CommutesPass (hwmPass M d s t (l :: L₂))
      (successiveCarrierPassage (successiveCarrierPassage (LS [false]) Φ1) (successiveCarrierPassage Φ2 (LS [true])))
      (relabelR (fun p : Gh × (stringWire d (l :: L₂) × Gm) =>
        (((p.1, (p.2.1.1, ())), (p.2.1.2, p.2.2)) : (Gh × stringWire d [l]) × (stringWire d L₂ × Gm)))) := by
    show CommutesPass (successiveCarrierPassage (LS [false])
      (successiveCarrierPassage (listRhoPass (shoreFamily M) t (wordCarrier M d (l :: L₂)))ᴴ (LS [true]))) _ _
    rw [e12, hR]
    have k0 := (s1.passComp s2).passComp s3
    simp only [Matrix.mul_assoc] at k0 ⊢
    exact k0
  have k := (((((ra.passComp s4).passComp s5).passComp s6).passComp s7).passComp s8)
  rw [juxtMat_eq_composite, relabelL_regroup_eq]
  simpa only [Matrix.mul_assoc] using k

include xfer roots conj keep positive in
/-- **The readouts of the strings commute with the passages of the further lists** (Lemma 15.56 (v)), at a place, for
every scale `λ`: by induction on the string. -/
theorem stringJ_rho_natural (hpc : IsPlace M s pc) (lam : ℂ) :
    ∀ L : List FineLetter, CommutesPass (hwmPass M d s t L) (LS (realPow (wordLen L)))
      (stringJ M d s pc (fun T => Corner.bothSidesFP M xfer roots conj keep positive d s hpc (padded T)) lam L)
  | [] => capRow_rho_natural M xfer roots conj keep positive d s t hpc lam
  | [l] => letterString_rho_natural M xfer roots conj keep positive d s t hpc l
  | l :: l' :: L => by
    rw [stringJ_cons_cons]
    exact juxtMat_rho_natural M xfer roots conj keep positive d s t hpc l (l' :: L) _ _
      (letterString_rho_natural M xfer roots conj keep positive d s t hpc l)
      (stringJ_rho_natural hpc lam (l' :: L))

include xfer roots conj keep positive in
/-- **Lemma 15.56 (v): the readouts of Lemma 15.46 commute with the passages of the further lists**, at a place: for
every string `W` of fine classes, `(J_W ⊗ 1)(Φ_H then ρ_W^* then Φ_M) = Φ_{(Vᵛ V Vᵛ V)^n} (1 ⊗ J_W)`. -/
theorem placeReadout_natural (hpc : IsPlace M s pc) :
    ReadoutNatural M d s t (placeReadout M d s pc (Corner.bothSidesFP M xfer roots conj keep positive d s hpc)) :=
  stringJ_rho_natural M xfer roots conj keep positive d s t hpc _

end Shores

end SymPlGH.Paper.Section15Steps
