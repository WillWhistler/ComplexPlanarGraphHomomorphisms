module

public import SymPlGH.Paper.Section15StepsBundlesCarrierRange
public import SymPlGH.Paper.Section15HostAmbient
public import SymPlGH.Paper.Section15StepsBothSidesListPass
public import SymPlGH.Paper.Section15StepsBundlesLiftTau
public import SymPlGH.Paper.Section15StepsBundlesLongCore
public import SymPlGH.Paper.Section15StepsBundlesObjectShore

/-!
# Section 15.11, group D10: the coarse label wires pass the bundle (Lemma 15.57)

With one further number `ℛ` of the kind `b` (lists `![b]`), the further list is the coarse label wire of that kind,
`F.Tup ![b] ≃ F.X b` (`oneTupEquiv`). Its passages through the strings and through the lists are those of the code:

* `framePassage_one`: the passage of the lists `![b]` through a carrier is the passage of the code `b`;
* `tupCarrier_one_pass`: the code `c` passes the lists `![b]` by the crossing of `c` with `b`;
* `cablePass_reindexCarrier`: a cable of passages through a reindexed carrier is the reindexed cable;
* `listRhoPass_one`: the further list `![b]` passes the lists `s` as the code `b` passes their tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section One

variable {F : CodeFamily Bool}

/-- The lists of one number of the kind `b` are the labels of the code `b`. -/
def oneTupEquiv (b : Bool) : F.Tup ![b] ≃ F.X b := Equiv.piUnique (fun i : Fin 1 => F.X (![b] i))

theorem oneTupEquiv_apply (b : Bool) (z : F.Tup ![b]) : oneTupEquiv (F := F) b z = z 0 := rfl

/-- **The passage of the lists `![b]` through a carrier is the passage of the code `b`.** -/
theorem framePassage_one {Y : Type} [Fintype Y] [DecidableEq Y] (P : F.Carrier Y) (b : Bool) :
    F.framePassage P ![b] =
      (P.pass b).submatrix (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) := by
  ext ⟨y, a⟩ ⟨c, y'⟩
  simp only [CodeFamily.framePassage, cablePass, cableBlocks, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.mul_one, Matrix.submatrix_apply, Prod.map_apply, id, oneTupEquiv_apply, passageBlock]
  rfl

theorem list_prod_submatrix {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] (e : Y' ≃ Y) :
    ∀ l : List (Matrix Y Y ℂ), (l.map fun A => A.submatrix e e).prod = l.prod.submatrix e e
  | [] => by simp [Matrix.submatrix_one_equiv]
  | A :: l => by
    rw [List.map_cons, List.prod_cons, List.prod_cons, list_prod_submatrix e l, Matrix.submatrix_mul_equiv]

/-- **A cable of passages through a reindexed carrier is the reindexed cable.** -/
theorem cablePass_reindexCarrier {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {k : ℕ} {C : Fin k → Type} (Q : ∀ i, Matrix (Y × C i) (C i × Y) ℂ) (e : Y' ≃ Y) :
    cablePass (fun i => (Q i).submatrix (Prod.map e id) (Prod.map id e)) =
      (cablePass Q).submatrix (Prod.map e id) (Prod.map id e) := by
  ext ⟨y, a⟩ ⟨c, y'⟩
  simp only [cablePass, cableBlocks, Matrix.submatrix_apply, Prod.map_apply, id]
  have h : (List.ofFn fun i => passageBlock ((Q i).submatrix (Prod.map e id) (Prod.map id e)) (a i) (c i)) =
      (List.ofFn fun i => passageBlock (Q i) (a i) (c i)).map fun A => A.submatrix e e := by
    rw [List.map_ofFn]
    rfl
  rw [h, list_prod_submatrix]
  rfl

/-- **The code `c` passes the lists `![b]` by its crossing with `b`.** -/
theorem tupCarrier_one_pass (b c : Bool) :
    (SymPlGH.Paper.Section15.tupCarrier F ![b]).pass c =
      (F.cross c b).submatrix (Prod.map (oneTupEquiv b) id) (Prod.map id (oneTupEquiv b)) := by
  ext ⟨z, x⟩ ⟨x', z'⟩
  simp only [SymPlGH.Paper.Section15.tupCarrier, Matrix.conjTranspose_apply, cablePass, cableBlocks,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one, Matrix.submatrix_apply,
    Prod.map_apply, id, oneTupEquiv_apply, passageBlock]
  rw [F.opposite b c, Matrix.conjTranspose_apply]
  rfl

/-- **The further list `![b]` passes the lists `s` as the code `b` passes their tuples.** -/
theorem listRhoPass_one {N : ℕ} (s : Fin N → Bool) (b : Bool) :
    listRhoPass F s (SymPlGH.Paper.Section15.tupCarrier F ![b]) =
      ((SymPlGH.Paper.Section15.tupCarrier F s).pass b).submatrix (Prod.map id (oneTupEquiv b))
        (Prod.map (oneTupEquiv b) id) := by
  have h : F.framePassage (SymPlGH.Paper.Section15.tupCarrier F ![b]) s =
      (cablePass fun i => F.cross (s i) b).submatrix (Prod.map (oneTupEquiv b) id) (Prod.map id (oneTupEquiv b)) := by
    rw [← cablePass_reindexCarrier]
    exact congrArg cablePass (funext fun i => tupCarrier_one_pass b (s i))
  rw [listRhoPass, h, Matrix.conjTranspose_submatrix]
  rfl

/-- A successive passage with the label of the passing code renamed. -/
theorem successive_reindexLabel {X Y C C' : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] (A : Matrix (X × C) (C × X) ℂ)
    (B : Matrix (Y × C) (C × Y) ℂ) (e : C' ≃ C) :
    successiveCarrierPassage (A.submatrix (Prod.map id e) (Prod.map e id))
        (B.submatrix (Prod.map id e) (Prod.map e id)) =
      (successiveCarrierPassage A B).submatrix (Prod.map id e) (Prod.map e id) := by
  ext ⟨⟨x₁, y₁⟩, u₁⟩ ⟨u₀, ⟨x₀, y₀⟩⟩
  rw [successiveCarrierPassage_apply, Matrix.submatrix_apply, Prod.map_apply, Prod.map_apply,
    successiveCarrierPassage_apply]
  exact Fintype.sum_equiv e _ _ fun h => rfl

/-- **The further list `![b]` passes `𝒩 ⊗ T`** (lists `s`, then the string) as the code `b` passes the tuples and then
the string. -/
theorem listStrPass_one {l r : ℕ} {Pr : SymPlGH.TwoSorted.Presentation l r}
    {R : SymPlGH.TwoSorted.ResiduePalette Pr} {q : ℕ} (K : KindCharts R F q) {N : ℕ} (s : Fin N → Bool) (T : List Bool)
    (b : Bool) :
    successiveCarrierPassage (listRhoPass F s (SymPlGH.Paper.Section15.tupCarrier F ![b]))
        (F.framePassage (K.strCarrier T) ![b]) =
      (((SymPlGH.Paper.Section15.tupCarrier F s).tensor (K.strCarrier T)).pass b).submatrix
        (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) := by
  rw [listRhoPass_one, framePassage_one, successive_reindexLabel]
  rfl

end One

section Beside

variable {Xo Hh Mm C C' : Type} [Fintype Xo] [DecidableEq Xo] [Fintype Hh] [DecidableEq Hh] [Fintype Mm]
  [DecidableEq Mm] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']

/-- A wire with labels `C` passes `H`, then `X ⊗ M`, in the coordinates `X ⊗ (H ⊗ M)`. -/
def beside3 (ΦH : Matrix (Hh × C) (C × Hh) ℂ) (ΦN : Matrix ((Xo × Mm) × C) (C × (Xo × Mm)) ℂ) :
    Matrix ((Xo × (Hh × Mm)) × C) (C × (Xo × (Hh × Mm))) ℂ :=
  Matrix.of fun p q => ∑ v, ΦH (p.1.2.1, v) (q.1, q.2.2.1) * ΦN ((p.1.1, p.1.2.2), p.2) (v, (q.2.1, q.2.2.2))

theorem besidePass_eq_beside3 {F : CodeFamily Bool} {P : ℕ} (t : Fin P → Bool)
    (ΦH : Matrix (Hh × F.Tup t) (F.Tup t × Hh) ℂ) (ΦN : Matrix ((Xo × Mm) × F.Tup t) (F.Tup t × (Xo × Mm)) ℂ) :
    besidePass F t ΦH ΦN = beside3 ΦH ΦN := rfl

theorem beside3_reindexLabel (ΦH : Matrix (Hh × C) (C × Hh) ℂ) (ΦN : Matrix ((Xo × Mm) × C) (C × (Xo × Mm)) ℂ)
    (e : C' ≃ C) :
    beside3 (ΦH.submatrix (Prod.map id e) (Prod.map e id)) (ΦN.submatrix (Prod.map id e) (Prod.map e id)) =
      (beside3 ΦH ΦN).submatrix (Prod.map id e) (Prod.map e id) := by
  ext p q
  simp only [beside3, Matrix.of_apply, Matrix.submatrix_apply, Prod.map_apply, id]
  exact Fintype.sum_equiv e _ _ fun h => rfl

theorem dispCompress_reindexLabel {S : Type} [Fintype S] [DecidableEq S] (A : Matrix (S × C) (C × S) ℂ)
    (B : Matrix S Xo ℂ) (e : C' ≃ C) :
    SymPlGH.Paper.StepsClassChannelAt.dispCompress (A.submatrix (Prod.map id e) (Prod.map e id)) B =
      (SymPlGH.Paper.StepsClassChannelAt.dispCompress A B).submatrix (Prod.map id e) (Prod.map e id) := by
  ext ⟨x, c⟩ ⟨c', x'⟩
  simp only [SymPlGH.Paper.StepsClassChannelAt.dispCompress, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.submatrix_apply, Prod.map_apply, id,
    Matrix.conjTranspose_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, e.apply_eq_iff_eq]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.apply_eq_iff_eq]

end Beside

section ShoreBeside

open SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Paper.StepsClassChannelAt

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (d : FineCodeData M.X S.charts.right S.charts.left) {N : ℕ} (s : Fin N → Bool)

/-- The carrier of the leg `H = 𝒩 ⊗ Vᵛ`: the coarse codes pass the tuples, then the string. -/
abbrev legHCarrier : (shoreFamily M).Carrier ((shoreFamily M).Tup s × strType q [false]) :=
  (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) s).tensor ((shoreKindCharts M).strCarrier [false])

/-- The carrier of the leg `M = 𝒩 ⊗ V`. -/
abbrev legMCarrier : (shoreFamily M).Carrier ((shoreFamily M).Tup s × strType q [true]) :=
  (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) s).tensor ((shoreKindCharts M).strCarrier [true])

theorem objRhoOf_adj {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (incl : Matrix (stringWire d L) Xo ℂ) {Pt : ℕ} (t : Fin Pt → Bool) :
    (objRhoOf M d L incl t)ᴴ = dispCompress ((shoreFamily M).framePassage (wordCarrier M d L) t) incl := by
  simp only [objRhoOf, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    listRhoPass, dispCompress, Matrix.mul_assoc]

/-- **The passage of the further list `![b]` through the space `X ⊗ (H ⊗ M)` of the lift** (`besidePass` at
one number) is the passage of the code `b` through `H`, then through the object (the passage through its string,
compressed by the inclusion), then through `M`. -/
theorem besidePass_one {L : List FineLetter} {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    (incl : Matrix (stringWire d L) Xo ℂ) (b : Bool) :
    besidePass (shoreFamily M) ![b]
        (successiveCarrierPassage (listRhoPass (shoreFamily M) s (SymPlGH.Paper.Section15.tupCarrier (shoreFamily M) ![b]))
          ((shoreFamily M).framePassage ((shoreKindCharts M).strCarrier [false]) ![b]))
        (successiveCarrierPassage (objRhoOf M d L incl ![b])ᴴ
          (longPhi (shoreFamily M) s ![b] ((shoreKindCharts M).strCarrier [true]))) =
      (beside3 ((legHCarrier M s).pass b)
        (successiveCarrierPassage (dispCompress ((wordCarrier M d L).pass b) incl) ((legMCarrier M s).pass b))).submatrix
        (Prod.map id (oneTupEquiv b)) (Prod.map (oneTupEquiv b) id) := by
  rw [besidePass_eq_beside3, listStrPass_one, longPhi, longTailCarrier, listStrPass_one, objRhoOf_adj,
    framePassage_one, dispCompress_reindexLabel, successive_reindexLabel, beside3_reindexLabel]

end ShoreBeside

section Ambient

open SymPlGH.Paper.StepsClassChannelAt

variable {Hh Sw Mm Xo L C : Type} [Fintype Hh] [DecidableEq Hh] [Fintype Sw] [DecidableEq Sw] [Fintype Mm]
  [DecidableEq Mm] [Fintype Xo] [DecidableEq Xo] [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C]

theorem dispCompress_mul {W W' W'' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype W'']
    [DecidableEq W''] (T : Matrix (W × C) (C × W) ℂ) (A : Matrix W W' ℂ) (B : Matrix W' W'' ℂ) :
    dispCompress T (A * B) = dispCompress (dispCompress T A) B := by
  simp only [dispCompress, conjTranspose_mul]
  rw [← Matrix.one_mul (1 : Matrix C C ℂ), mul_kronecker_mul, ← Matrix.one_mul (1 : Matrix C C ℂ), mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_assoc]

/-- The coordinates `H ⊗ (S ⊗ M) → S ⊗ (H ⊗ M)`, as a permutation matrix. -/
def besideSwap : Matrix (Hh × (Sw × Mm)) (Sw × (Hh × Mm)) ℂ :=
  Matrix.of fun p q => if (p.2.1, (p.1, p.2.2)) = q then 1 else 0

theorem dispCompress_besideSwap (H : Matrix (Hh × C) (C × Hh) ℂ) (X : Matrix (Sw × C) (C × Sw) ℂ)
    (Mp : Matrix (Mm × C) (C × Mm) ℂ) :
    dispCompress (successiveCarrierPassage H (successiveCarrierPassage X Mp)) (besideSwap (Hh := Hh) (Sw := Sw)
      (Mm := Mm)) = beside3 H (successiveCarrierPassage X Mp) := by
  ext ⟨⟨x, ⟨h, m⟩⟩, c⟩ ⟨c', ⟨x', ⟨h', m'⟩⟩⟩
  simp [dispCompress, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, besideSwap, beside3, successiveCarrierPassage_apply, ite_and, apply_ite (starRingEnd ℂ)]

theorem dispCompress_beside3_incl (H : Matrix (Hh × C) (C × Hh) ℂ) (X : Matrix (Sw × C) (C × Sw) ℂ)
    (Mp : Matrix (Mm × C) (C × Mm) ℂ) (incl : Matrix Sw Xo ℂ) :
    dispCompress (beside3 H (successiveCarrierPassage X Mp)) (incl ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) =
      beside3 H (successiveCarrierPassage (dispCompress X incl) Mp) := by
  ext ⟨⟨x, ⟨h, m⟩⟩, c⟩ ⟨c', ⟨x', ⟨h', m'⟩⟩⟩
  simp [dispCompress, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, beside3, successiveCarrierPassage_apply, Finset.mul_sum, Finset.sum_mul, ite_and,
    apply_ite (starRingEnd ℂ)]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem sum_rot3 {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (g : A → B → D → ℂ) :
    ∑ a, ∑ b, ∑ c, g a b c = ∑ b, ∑ c, ∑ a, g a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

theorem beside3_comm_X (H : Matrix (Hh × C) (C × Hh) ℂ) (X : Matrix (Sw × C) (C × Sw) ℂ)
    (Mp : Matrix (Mm × C) (C × Mm) ℂ) (Pw : Matrix Sw Sw ℂ)
    (hX : (Pw ⊗ₖ (1 : Matrix C C ℂ)) * X = X * ((1 : Matrix C C ℂ) ⊗ₖ Pw)) :
    ((Pw ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ)) ⊗ₖ (1 : Matrix C C ℂ)) * beside3 H (successiveCarrierPassage X Mp) =
      beside3 H (successiveCarrierPassage X Mp) * ((1 : Matrix C C ℂ) ⊗ₖ (Pw ⊗ₖ (1 : Matrix (Hh × Mm) (Hh × Mm) ℂ))) := by
  have hXe : ∀ (x : Sw) (w v : C) (x' : Sw), ∑ y, Pw x y * X (y, w) (v, x') = ∑ y, X (x, w) (v, y) * Pw y x' := by
    intro x w v x'
    have e := congrFun (congrFun hX (x, w)) (v, x')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, ite_mul, one_mul, zero_mul] at e
    simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using e
  ext ⟨⟨x, ⟨h, m⟩⟩, c⟩ ⟨c', ⟨x', ⟨h', m'⟩⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, beside3,
    successiveCarrierPassage_apply, Finset.mul_sum, Finset.sum_mul]
  calc ∑ y, ∑ v, ∑ w, Pw x y * (H (h, v) (c', h') * (X (y, w) (v, x') * Mp (m, c) (w, m')))
      = ∑ v, ∑ w, H (h, v) (c', h') * Mp (m, c) (w, m') * ∑ y, Pw x y * X (y, w) (v, x') := by
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ v, ∑ w, H (h, v) (c', h') * Mp (m, c) (w, m') * ∑ y, X (x, w) (v, y) * Pw y x' := by
        simp only [hXe]
    _ = ∑ y, ∑ v, ∑ w, H (h, v) (c', h') * (X (x, w) (v, y) * Mp (m, c) (w, m')) * Pw y x' := by
        rw [sum_rot3]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

theorem besideSwap_unitary :
    (besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm))ᴴ * besideSwap = 1 ∧
      besideSwap (Hh := Hh) (Sw := Sw) (Mm := Mm) * (besideSwap)ᴴ = 1 := by
  constructor
  · ext ⟨x, ⟨h, m⟩⟩ ⟨x', ⟨h', m'⟩⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, besideSwap, Matrix.one_apply, ite_and]
    by_cases a : x = x' <;> by_cases b : h = h' <;> by_cases c : m = m' <;> simp [a, b, c, eq_comm]
  · ext ⟨h, ⟨x, m⟩⟩ ⟨h', ⟨x', m'⟩⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, besideSwap, Matrix.one_apply, ite_and]
    by_cases a : x = x' <;> by_cases b : h = h' <;> by_cases c : m = m' <;> simp [a, b, c, eq_comm]

end Ambient

end SymPlGH.Paper.Section15Steps
