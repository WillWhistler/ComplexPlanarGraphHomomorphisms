module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LayerFibre
public import SymPlGH.Evaluation.Ordinary.Record.Strands.ConfiguredLegs
public import SymPlGH.Evaluation.Ordinary.Record.Strands.GradeGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.AtomFibres

/-!
# Entries of fibre values in a subfield

Lemma 17.26 (the record field contains the entries of the tables).

Let `K` be a subfield of `ℂ` closed under conjugation. A matrix has its entries in `K` (`EntriesIn`) when every entry
lies in `K`; such matrices are closed under sums, products, adjoints, Kronecker products, reindexing and block-diagonal
sums, and the matrices of equivalences have their entries in `K`. In a labelled super fibre, when the tensor maps of the
letters with the suffixes of a list have their entries in `K`, so does the Kronecker embedding of the total fibre of the
list (`kron_entriesIn`, `kronAt_entriesIn`); the relative tensor product of two families with entries in `K` has them
(`relKron_entriesIn`); a block on a word followed by the empty word has them when the block and the fibres of the two
unitors have (`listEndFib_entriesIn`); and the fibre value of the configured expression of a coupon has them when its
atom families have and, along the suffixes of its words, the tensor maps of a one-letter list with the rest and the
fibres of the joinings have (`fvalL_cfgExpr_entriesIn`). In a gauge given on the letters by matrices with entries in
`K`, the tensor maps and the fibres of the generated maps have their entries in `K` when they have them before the
gauge (`gauge_J_entriesIn`, `gauge_map_entriesIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record CodeLegs LabelProp
open Ribbon (cfgLegsB)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker BigOperators

section Entries

variable (K : Subfield ℂ)

/-- **A matrix with its entries in a subfield of `ℂ`.** -/
def EntriesIn {m k : Type} (A : Matrix m k ℂ) : Prop := ∀ i j, A i j ∈ K

variable {K} {m k l p : Type}

/-- The zero matrix has entries in every subfield. -/
theorem entriesIn_zero : EntriesIn K (0 : Matrix m k ℂ) := fun _ _ => zero_mem _

/-- The identity has entries in every subfield. -/
theorem entriesIn_one [DecidableEq m] : EntriesIn K (1 : Matrix m m ℂ) := fun i j => by
  rw [Matrix.one_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- Matrices with entries in `K` are closed under sums. -/
theorem EntriesIn.add {A B : Matrix m k ℂ} (hA : EntriesIn K A) (hB : EntriesIn K B) : EntriesIn K (A + B) :=
  fun i j => add_mem (hA i j) (hB i j)

/-- Matrices with entries in `K` are closed under products. -/
theorem EntriesIn.mul [Fintype k] {A : Matrix m k ℂ} {B : Matrix k l ℂ} (hA : EntriesIn K A)
    (hB : EntriesIn K B) : EntriesIn K (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_mem fun x _ => mul_mem (hA i x) (hB x j)

/-- For a conjugation-closed `K`, matrices with entries in `K` are closed under adjoints. -/
theorem EntriesIn.conjTranspose (hK : ∀ z ∈ K, star z ∈ K) {A : Matrix m k ℂ} (hA : EntriesIn K A) :
    EntriesIn K Aᴴ := fun i j => by
  rw [Matrix.conjTranspose_apply]
  exact hK _ (hA j i)

/-- Matrices with entries in `K` are closed under reindexing. -/
theorem EntriesIn.submatrix {A : Matrix m k ℂ} (hA : EntriesIn K A) (r : l → m) (c : p → k) :
    EntriesIn K (A.submatrix r c) := fun i j => hA (r i) (c j)

/-- Matrices with entries in `K` are closed under Kronecker products. -/
theorem EntriesIn.kronecker {A : Matrix m k ℂ} {B : Matrix l p ℂ} (hA : EntriesIn K A) (hB : EntriesIn K B) :
    EntriesIn K (A ⊗ₖ B) := fun i j => by
  rw [Matrix.kroneckerMap_apply]
  exact mul_mem (hA _ _) (hB _ _)

/-- Matrices with entries in `K` are closed under multiplication by elements of `K`. -/
theorem EntriesIn.smul {A : Matrix m k ℂ} (hA : EntriesIn K A) {c : ℂ} (hc : c ∈ K) : EntriesIn K (c • A) :=
  fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_mem hc (hA i j)

/-- Matrices with entries in `K` are closed under finite sums. -/
theorem entriesIn_sum {ι : Type} (s : Finset ι) (A : ι → Matrix m k ℂ) (h : ∀ i ∈ s, EntriesIn K (A i)) :
    EntriesIn K (∑ i ∈ s, A i) := fun a b => by
  rw [Matrix.sum_apply]
  exact sum_mem fun i hi => h i hi a b

/-- Block-diagonal matrices of blocks with entries in `K` have entries in `K`. -/
theorem entriesIn_blockDiagonal' {o : Type} [DecidableEq o] {mo ko : o → Type} (A : ∀ x, Matrix (mo x) (ko x) ℂ)
    (h : ∀ x, EntriesIn K (A x)) : EntriesIn K (Matrix.blockDiagonal' A) := fun ⟨x, i⟩ ⟨y, j⟩ => by
  rw [Matrix.blockDiagonal'_apply]
  split_ifs with hxy
  · exact h _ _ _
  · exact zero_mem _

/-- The matrix of an equivalence has entries in every subfield. -/
theorem entriesIn_ofEquiv [DecidableEq k] (e : m ≃ k) : EntriesIn K (ofEquiv e : Matrix k m ℂ) := fun i j => by
  simp only [ofEquiv, Matrix.of_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

end Entries

section Fibre

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {K : Subfield ℂ} {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

/-- **The relative tensor product of two families with entries in `K` has its entries in `K`.** -/
theorem relKron_entriesIn {X Y X' Y' : Word L} {A : ∀ a b, Matrix (Φ.Idx X' a b) (Φ.Idx X a b) ℂ}
    {B : ∀ a b, Matrix (Φ.Idx Y' a b) (Φ.Idx Y a b) ℂ} (hA : ∀ a b, EntriesIn K (A a b))
    (hB : ∀ a b, EntriesIn K (B a b)) (a c : J₀) : EntriesIn K (relKron Φ A B a c) :=
  entriesIn_blockDiagonal' _ fun b => (hA a b).kronecker (hB b c)

variable {n : ℕ} (σ : Fin n → L)

/-- The Kronecker letter of a fibre coordinate has its entries in `K`. -/
theorem letterCol_entriesIn (x : Fin n) (a b : J₀) : EntriesIn K (letterCol Φ σ x a b) := fun t i => by
  unfold letterCol
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- **The Kronecker embedding of the total fibre of a suffix of a list has its entries in `K`** when the tensor maps of
the letters with the suffixes of the list do. -/
theorem kron_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (w₀ : List (Fin n))
    (hJ : ∀ (x : Fin n) (w : List (Fin n)), (x :: w) <:+ w₀ → ∀ a c : J₀,
      EntriesIn K (Φ.J (.letter (σ x)) (ofList σ w) a c)) :
    ∀ w : List (Fin n), w <:+ w₀ → EntriesIn K (kron Φ σ w)
  | [], _ => fun _ _ => one_mem _
  | x :: w, hw => by
    refine EntriesIn.mul (fun ts q => ?_) (EntriesIn.conjTranspose hK
      (entriesIn_blockDiagonal' _ fun p => hJ x w hw p.1 p.2))
    rw [Matrix.of_apply]
    exact mul_mem (letterCol_entriesIn Φ σ x _ _ _ _)
      (kron_entriesIn hK w₀ hJ w ((List.suffix_cons x w).trans hw) _ _)

/-- **The Kronecker embedding of the fibre of a list at a pair of labels has its entries in `K`** when the tensor maps
of the letters with the suffixes of the list do. -/
theorem kronAt_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (w : List (Fin n))
    (hJ : ∀ (x : Fin n) (w' : List (Fin n)), (x :: w') <:+ w → ∀ a c : J₀,
      EntriesIn K (Φ.J (.letter (σ x)) (ofList σ w') a c)) (a c : J₀) :
    EntriesIn K (kronAt Φ σ w a c) :=
  fun s y => kron_entriesIn Φ σ hK w hJ w (List.suffix_refl w) s ⟨(a, c), y⟩

end Fibre

section FibreLegs

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {K : Subfield ℂ} {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)

/-- **A block on a word followed by the empty word has its entries in `K`** when the block and the fibres of the two
unitors of the word have. -/
theorem listEndFib_entriesIn {Y : Word (Option ι)} (a c : J₀) {M : Matrix (Φ.Idx Y a c) (Φ.Idx Y a c) ℂ}
    (hM : EntriesIn K M) (hU : EntriesIn K (Φ.map ⟨_, mem_unitR_symm Y⟩ a c))
    (hU' : EntriesIn K (Φ.map ⟨_, mem_unitR' Y⟩ a c)) : EntriesIn K (listEndFib Φ a c M) :=
  (hU.mul hM).mul hU'

variable {n : ℕ} (σ' : Fin n → ι) {D : ℕ} (u v : List (Fin n))
  {Ψ : ∀ a : CfgAtom n, PIdx D (kWord (ι := ι) (cfgLegsB a)) → ∀ b c : J₀,
    Matrix (Φ.Idx (ofList (someL σ') (cfgOut v a)) b c) (Φ.Idx (ofList (someL σ') (cfgInp u a)) b c) ℂ}

/-- **The fibre value of a layer of the configured expression of a coupon on a suffix of a list has its entries in
`K`** when the atom families have and, along the suffixes of the list, the tensor maps of a one-letter list with the
rest and the fibres of their joinings have. -/
theorem fvalL_cfgLayer_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (hΨ : ∀ a j b c, EntriesIn K (Ψ a j b c))
    (port : ℕ → Bool) (w₀ : List (Fin n))
    (hJ : ∀ (x : Fin n) (w : List (Fin n)), (x :: w) <:+ w₀ → ∀ b c : J₀,
      EntriesIn K (Φ.J (ofList (someL σ') [x]) (ofList (someL σ') w) b c))
    (hA : ∀ (x : Fin n) (w : List (Fin n)), (x :: w) <:+ w₀ → ∀ b c : J₀,
      EntriesIn K (Φ.map (appInv (F := F) (someL σ') [x] w) b c)) :
    ∀ (w : List (Fin n)) (m : ℕ), w <:+ w₀ → ∀ (j : PIdx D (kWord (ι := ι) (legCountP cfgLegsB
      (cfgLayer u v port w m)))) (b c : J₀), EntriesIn K (fvalL Φ Ψ (cfgLayer u v port w m) j b c)
  | [], _, _, _, _, _ => entriesIn_one
  | x :: w, m, hw, j, b, c => by
    have hx : ∀ (bb : Bool) (j' : PIdx D (kWord (ι := ι) (legCountP cfgLegsB
        (cond bb (PExpr.atom (Sum.inl (m, x)) : PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x])
          (.id [x]))))) (b c : J₀),
        EntriesIn K (fvalL Φ Ψ (cond bb (PExpr.atom (Sum.inl (m, x)) :
          PExpr (CfgAtom n) (cfgInp u) (cfgOut v) [x] [x]) (.id [x])) j' b c) := by
      intro bb
      cases bb
      · intro j' b c
        exact entriesIn_one
      · intro j' b c
        exact hΨ (Sum.inl (m, x)) j' b c
    exact ((((hA x w hw b c).mul (hJ x w hw b c)).mul (relKron_entriesIn Φ (fun a b => hx (port m) _ a b)
      (fun a b => fvalL_cfgLayer_entriesIn hK hΨ port w₀ hJ hA w (m + 1) ((List.suffix_cons x w).trans hw) _ a b)
      b c)).mul (EntriesIn.conjTranspose hK (hJ x w hw b c))).mul
      (EntriesIn.conjTranspose hK (hA x w hw b c))

/-- **The fibre value of the configured expression of a coupon has its entries in `K`** when its atom families have
and, along the suffixes of its input and output lists, the tensor maps of a one-letter list with the rest and the
fibres of their joinings have. -/
theorem fvalL_cfgExpr_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (hΨ : ∀ a j b c, EntriesIn K (Ψ a j b c))
    (port_in portOut : ℕ → Bool)
    (hJ : ∀ (x : Fin n) (w : List (Fin n)), ((x :: w) <:+ u ∨ (x :: w) <:+ v) → ∀ b c : J₀,
      EntriesIn K (Φ.J (ofList (someL σ') [x]) (ofList (someL σ') w) b c))
    (hA : ∀ (x : Fin n) (w : List (Fin n)), ((x :: w) <:+ u ∨ (x :: w) <:+ v) → ∀ b c : J₀,
      EntriesIn K (Φ.map (appInv (F := F) (someL σ') [x] w) b c))
    (j : PIdx D (kWord (ι := ι) (legCountP cfgLegsB (cfgExpr u v port_in portOut)))) (b c : J₀) :
    EntriesIn K (fvalL Φ Ψ (cfgExpr u v port_in portOut) j b c) :=
  (fvalL_cfgLayer_entriesIn Φ σ' u v hK hΨ portOut v (fun x w h => hJ x w (Or.inr h)) (fun x w h => hA x w (Or.inr h))
      v u.length (List.suffix_refl v) _ b c).mul
    ((hΨ _ _ b c).mul (fvalL_cfgLayer_entriesIn Φ σ' u v hK hΨ port_in u (fun x w h => hJ x w (Or.inl h))
      (fun x w h => hA x w (Or.inl h)) u 0 (List.suffix_refl u) _ b c))

end FibreLegs

section Gauge

variable {K : Subfield ℂ} {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (R : RegularFibre F Lab)
  (V : ∀ (x : L) (a b : Lab), Matrix (R.Idx (.letter x) a b) (R.Idx (.letter x) a b) ℂ)
  (hV : ∀ x a b, (V x a b)ᴴ * V x a b = 1 ∧ V x a b * (V x a b)ᴴ = 1)

/-- The unitaries of a gauge given on the letters by matrices with entries in `K` have their entries in `K`. -/
theorem letterU_entriesIn (hVa : ∀ x a b, EntriesIn K (V x a b)) :
    ∀ (W : Word L) (a b : Lab), EntriesIn K (letterU R V W a b)
  | .letter x, a, b => hVa x a b
  | .empty, _, _ => entriesIn_one
  | .tensor _ _, _, _ => entriesIn_one

/-- **A tensor map in a gauge given on the letters by matrices with entries in `K` has its entries in `K`** when it
has them before the gauge. -/
theorem gauge_J_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (hVa : ∀ x a b, EntriesIn K (V x a b)) (X Y : Word L)
    (a c : Lab) (hJ : EntriesIn K (R.J X Y a c)) :
    EntriesIn K ((R.gauge (FibreGauge.ofLetters R V hV)).J X Y a c) := by
  show EntriesIn K (letterU R V (.tensor X Y) a c * R.J X Y a c *
    (Matrix.blockDiagonal' fun b => letterU R V X a b ⊗ₖ letterU R V Y b c)ᴴ)
  exact ((letterU_entriesIn R V hVa _ a c).mul hJ).mul (EntriesIn.conjTranspose hK
    (entriesIn_blockDiagonal' _ fun b => (letterU_entriesIn R V hVa X a b).kronecker
      (letterU_entriesIn R V hVa Y b c)))

/-- **The fibre of a generated map in a gauge given on the letters by matrices with entries in `K` has its entries in
`K`** when it has them before the gauge. -/
theorem gauge_map_entriesIn (hK : ∀ z ∈ K, star z ∈ K) (hVa : ∀ x a b, EntriesIn K (V x a b)) {X Y : Word L}
    (f : F.homSpan X Y) (a c : Lab) (hf : EntriesIn K (R.map f a c)) :
    EntriesIn K ((R.gauge (FibreGauge.ofLetters R V hV)).map f a c) := by
  show EntriesIn K (letterU R V _ a c * R.map f a c * (letterU R V _ a c)ᴴ)
  exact ((letterU_entriesIn R V hVa _ a c).mul hf).mul (EntriesIn.conjTranspose hK (letterU_entriesIn R V hVa _ a c))

end Gauge

end SymPlGH.Evaluation.Ordinary.TypedRecord
