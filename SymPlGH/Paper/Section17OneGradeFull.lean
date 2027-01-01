module

public import SymPlGH.Paper.Section17TablesGradeWire

/-!
# Lemmas 17.10 to 17.14 at the grades of `H`, in full

Every one of the five lemmas is stated for `|Γ| = n + 2` numbers in `Section17GradeWire`; with one
grade there is nothing to adjoin, and the five lemmas hold with `𝒩 = ℂ` and `P̂_0 = 1`
(Section 17.6). The theorems `…_full` state each lemma in both cases, and Lemma 17.14 with its
closed family of complex tables, a closed family in the sense of Section 12.

* `oneIota`, `oneHatP`, `oneHatPStr`: with one grade, the numbering `ι_0 : 𝒢 → ℂ`, the projection
  at the number `0` on the colour wire, and at the `r`th wire of a string of colour wires.
* `ComplexClosedFamily`, `schemeFamilyC`: closed families of complex tables, and the one of a
  scheme of label tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17GradeWire

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.CopyCoordinates
open SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly SymPlGH.Decision.Spaces Word
open SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbering
open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure OrderedCoordinateMatrix
open scoped Matrix Kronecker ComplexOrder

/-! ### Closed families of complex tables -/

/-- **A closed family of complex tables** on the labels `Fin d` (Section 12): for every `k` a set of
tables with `k` positions, containing the table `1` and closed under products, reindexing and
summing the last position out. -/
structure ComplexClosedFamily (d : ℕ) where
  functions : (k : ℕ) → Set ((Fin k → Fin d) → ℂ)
  one : ∀ k, (fun _ => 1) ∈ functions k
  mul : ∀ {k f g}, f ∈ functions k → g ∈ functions k → (fun a => f a * g a) ∈ functions k
  reindex : ∀ {k m f}, f ∈ functions k → (index : Fin k → Fin m) →
    (fun a => f (a ∘ index)) ∈ functions m
  sumLast : ∀ {k f}, f ∈ functions (k + 1) → (fun a => ∑ c : Fin d, f (Fin.snoc a c)) ∈ functions k

/-- The tables of a scheme of label tables form a closed family of complex tables. -/
def schemeFamilyC {d : ℕ} (S : SymPlGH.Paper.LabelTables.LabelTableScheme d) : ComplexClosedFamily d where
  functions k := Set.range (S.tableC k)
  one k := by
    obtain ⟨D, hD⟩ := S.empty k
    exact ⟨D, hD⟩
  mul := by
    rintro k f g ⟨D, rfl⟩ ⟨E, rfl⟩
    obtain ⟨F, hF⟩ := S.product D E
    exact ⟨F, hF⟩
  reindex := by
    rintro k m f ⟨D, rfl⟩ index
    obtain ⟨F, hF⟩ := S.relabel D index
    exact ⟨F, hF⟩
  sumLast := by
    rintro k f ⟨D, rfl⟩
    obtain ⟨F, hF⟩ := S.close D
    exact ⟨F, hF⟩

/-- All tables on one label form a closed family. -/
def allTablesOne : ComplexClosedFamily 1 where
  functions _ := Set.univ
  one _ := Set.mem_univ _
  mul _ _ := Set.mem_univ _
  reindex _ _ := Set.mem_univ _
  sumLast _ := Set.mem_univ _

/-- The tables on one label lie on two lines at most: they are the multiples of `1`. -/
theorem allTablesOne_rays_finite (k : ℕ) :
    (SymPlGH.projectiveRay ℂ '' allTablesOne.functions k).Finite := by
  refine (SymPlGH.finite_projectiveRay_scalarLine ℂ (fun _ : Fin k → Fin 1 => (1 : ℂ))).subset ?_
  rintro _ ⟨f, -, rfl⟩
  refine ⟨f, ⟨f default, ?_⟩, rfl⟩
  funext t
  simp [Subsingleton.elim t default]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
  (frt : OrdinaryFRT M)

local notation "GF" => gradeFamily L hdiag scale frt
local notation "KC" => colourCarrier L hdiag scale frt

/-! ### One grade: `𝒩 = ℂ` -/

/-- With one grade, the numbering `ι_0 : 𝒢 → 𝒩 = ℂ`: the homomorphism `k_δ ↦ 1`. -/
def oneIota (_δ : (GF).X ()) : ℂ := 1

/-- With one grade, the projection at the number `0` on `𝒩 ⊗ C = C`:
`P̂_0 y = ∑_δ ι_0(k_δ) P_δ y`. -/
def oneHatP : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ :=
  ∑ δ, oneIota L hdiag scale frt δ • (gradeMap L hdiag scale frt).Q (GF) () δ

/-- With one grade, the projection at the number `0` at the `r`th wire of a string of `k` colour
wires: `1 ⊗ P̂_0 ⊗ 1` with `r` wires before it. -/
def oneHatPStr : (k : ℕ) → ℕ →
    Matrix (StepsNumbers.Str (ColourIdx L hdiag frt) k) (StepsNumbers.Str (ColourIdx L hdiag frt) k) ℂ
  | 0, _ => 0
  | k + 1, r => if r = k then (1 : Matrix (StepsNumbers.Str (ColourIdx L hdiag frt) k)
        (StepsNumbers.Str (ColourIdx L hdiag frt) k) ℂ) ⊗ₖ oneHatP L hdiag scale frt
      else oneHatPStr k r ⊗ₖ (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)

theorem oneHatP_eq_one : oneHatP L hdiag scale frt = 1 := by
  unfold oneHatP oneIota
  simp only [one_smul]
  exact (gradeMap L hdiag scale frt).sum

theorem oneHatPStr_eq_one : ∀ k r, r < k → oneHatPStr L hdiag scale frt k r = 1
  | 0, r, h => absurd h (Nat.not_lt_zero r)
  | k + 1, r, h => by
    unfold oneHatPStr
    split_ifs with hr
    · rw [oneHatP_eq_one, Matrix.one_kronecker_one]
    · rw [oneHatPStr_eq_one k r (by omega), Matrix.one_kronecker_one]

theorem uniq_of_one (h : Fintype.card (liftGrades L frt).A = 1) (δ : (GF).X ()) :
    δ = zeroGrade L hdiag scale frt :=
  (one_grade L hdiag scale frt h).1 δ

/-- The zero grade passes the colour wire literally. -/
theorem passageBlock_zero :
    passageBlock ((KC).pass ()) (zeroGrade L hdiag scale frt) (zeroGrade L hdiag scale frt) = 1 := by
  ext y z
  have := zeroGrade_passes_word L hdiag scale frt strand y (zeroGrade L hdiag scale frt) z
  simp only [true_and] at this
  rw [Matrix.one_apply]
  exact this

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbers in
/-- **Lemma 17.10 (the zero grade keeps its number), at the grades of `H`**, in full. With one
grade, `𝒩 = ℂ` and `z_0 = ι_0(k_0) = 1`: it is its own square, the zero grade passes every string
of colour wires unchanged, `z_0` is central, and `η ι_0(k_δ) = [δ = 0] η` for every `η` and every
grade `δ` (the zero grade being the only grade). With `|Γ| = n + 2`, as
`zero_grade_keeps_its_number_H`. -/
theorem zero_grade_keeps_its_number_H_full :
    (Fintype.card (liftGrades L frt).A = 1 →
      (∀ δ : (GF).X (), δ = zeroGrade L hdiag scale frt) ∧
      oneIota L hdiag scale frt (zeroGrade L hdiag scale frt) *
          oneIota L hdiag scale frt (zeroGrade L hdiag scale frt) =
        oneIota L hdiag scale frt (zeroGrade L hdiag scale frt) ∧
      (∀ (W : Word Unit) y' (x : (GF).X ()) y,
        ((gradeCoords L hdiag scale frt).wordCarrier W).pass () (y', x) (zeroGrade L hdiag scale frt, y) =
          if x = zeroGrade L hdiag scale frt ∧ y' = y then 1 else 0) ∧
      (∀ w : ℂ, oneIota L hdiag scale frt (zeroGrade L hdiag scale frt) * w =
        w * oneIota L hdiag scale frt (zeroGrade L hdiag scale frt)) ∧
      (∀ (η : ℂ) (δ : (GF).X ()), η * oneIota L hdiag scale frt δ =
        if δ = zeroGrade L hdiag scale frt then η else 0)) ∧
    (∀ (n : ℕ) (_ : Fintype.card (liftGrades L frt).A = n + 2) (i : Fin (n + 2)),
    (gradeFamily L hdiag scale frt).regularProjection () n *ᵥ
            iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) =
          iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) ∧
        numProd (gradeFamily L hdiag scale frt) () n (iota (gradeFamily L hdiag scale frt) () n i
            (zeroGrade L hdiag scale frt)) (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) =
          iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) ∧
        (∀ (W : Word Unit) y' k y, ∑ a, projectedMatrixPassage ((gradeFamily L hdiag scale frt).regularProjection () n)
              (orderedCablePassage (((gradeCoords L hdiag scale frt).wordCarrier W).pass ()) (n + 2)) (y', k) (a, y) *
              iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) a =
            if y' = y then iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt) k else 0) ∧
        (∀ w, numProd (gradeFamily L hdiag scale frt) () n
            (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) w =
          numProd (gradeFamily L hdiag scale frt) () n w
            (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt))) ∧
        (∀ η, numProd (gradeFamily L hdiag scale frt) () n
            (iota (gradeFamily L hdiag scale frt) () n i (zeroGrade L hdiag scale frt)) η = η →
          ∀ δ, numProd (gradeFamily L hdiag scale frt) () n η (iota (gradeFamily L hdiag scale frt) () n i δ) =
            if δ = zeroGrade L hdiag scale frt then η else 0)) := by
  refine ⟨fun h => ⟨uniq_of_one L hdiag scale frt h, by simp [oneIota],
    fun W => zeroGrade_passes_word L hdiag scale frt W, fun w => mul_comm _ _, fun η δ => ?_⟩,
    fun n full i => zero_grade_keeps_its_number_H_core L hdiag scale frt n full i⟩
  rw [ite_eq_left_iff.mpr fun hne => absurd (uniq_of_one L hdiag scale frt h δ) hne]
  simp [oneIota]

/-- **Lemma 17.10 (the zero grade keeps its number).** The printed statement: `zero_grade_keeps_its_number_H_full`. -/
alias zero_grade_keeps_its_number_H := zero_grade_keeps_its_number_H_full

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbers in
/-- **Lemma 17.11 (the projections at the numbers), at the grades of `H`**, in full. With one grade
(`𝒩 = ℂ`, the only number `0`): (i) `P̂_0` is a projection, the sum over the numbers is `1`, and it
commutes with both actions (multiplications by scalars); on a string of colour wires the `P̂^{(r)}_0`
are projections with sum `1` that commute with one another and with both actions; (ii)
`P̂_0 = 1 ⊗ P_0` and `P̂_0 (η ⊗ 1) = η ⊗ 1`; (iii) eq. (17.second-wire); (iv) eq. (17.diagonals),
with `|Γ| = 1`. With `|Γ| = n + 2`, as `projections_at_numbers_H`. -/
theorem projections_at_numbers_H_full :
    (Fintype.card (liftGrades L frt).A = 1 →
      ((oneHatP L hdiag scale frt)ᴴ = oneHatP L hdiag scale frt ∧
        oneHatP L hdiag scale frt * oneHatP L hdiag scale frt = oneHatP L hdiag scale frt ∧
        (∑ _i : Fin 1, oneHatP L hdiag scale frt) = 1 ∧
        ∀ c : ℂ, Commute (oneHatP L hdiag scale frt) (c • 1)) ∧
      (∀ k r, r < k →
        (oneHatPStr L hdiag scale frt k r)ᴴ = oneHatPStr L hdiag scale frt k r ∧
        oneHatPStr L hdiag scale frt k r * oneHatPStr L hdiag scale frt k r =
          oneHatPStr L hdiag scale frt k r ∧
        (∑ _i : Fin 1, oneHatPStr L hdiag scale frt k r) = 1 ∧
        ∀ c : ℂ, Commute (oneHatPStr L hdiag scale frt k r) (c • 1)) ∧
      (∀ k r r', r < k → r' < k →
        Commute (oneHatPStr L hdiag scale frt k r) (oneHatPStr L hdiag scale frt k r')) ∧
      (oneHatP L hdiag scale frt =
          (gradeMap L hdiag scale frt).Q (GF) () (zeroGrade L hdiag scale frt) ∧
        ∀ η : ℂ, oneHatP L hdiag scale frt *ᵥ (fun _ => η) = fun _ => η) ∧
      (∀ (η : ℂ) (y y' : ColourIdx L hdiag frt → ℂ),
        oneHatPStr L hdiag scale frt 2 1 *ᵥ (fun q => η * y q.1.2 * y' q.2) =
          ∑ δ, ∑ δ', fun q : StepsNumbers.Str (ColourIdx L hdiag frt) 2 =>
            η * oneIota L hdiag scale frt δ * (passageBlock ((KC).pass ()) δ' δ *ᵥ y) q.1.2 *
              ((gradeMap L hdiag scale frt).Q (GF) () δ' *ᵥ y') q.2) ∧
      (∀ a : ColourIdx L hdiag frt,
        oneHatP L hdiag scale frt a a = 1 / (Fintype.card (liftGrades L frt).A : ℂ)) ∧
      (∀ a : ColourIdx L hdiag frt,
        (oneHatPStr L hdiag scale frt 2 0 * oneHatPStr L hdiag scale frt 2 1) (((), a), a) (((), a), a) =
          1 / (Fintype.card (liftGrades L frt).A : ℂ) ^ 2)) ∧
    (∀ (n : ℕ) (_ : Fintype.card (liftGrades L frt).A = n + 2),
    (((∀ i, CommutesBoth (gradeFamily L hdiag scale frt) () n ((colourCarrier L hdiag scale frt).pass ())
              ((colourCarrier L hdiag scale frt).pass ()) (Theta (gradeFamily L hdiag scale frt) () n
                (gradeMap L hdiag scale frt) i)) ∧
          (∀ i, (Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i)ᴴ =
            Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i) ∧
          (∀ i j, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i *
              Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) j =
            if i = j then Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i else 0) ∧
          ∑ i, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i =
            (gradeFamily L hdiag scale frt).regularProjection () n ⊗ₖ (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)) ∧
         (∀ k r, r < k → ∀ i, CommutesBoth (gradeFamily L hdiag scale frt) () n
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
            (thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
              (fun _ => gradeMap L hdiag scale frt) k r i)) ∧
         (∀ k r, r < k →
            (∀ i, (thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i)ᴴ =
              thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i) ∧
            (∀ i i', thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                  (fun _ => gradeMap L hdiag scale frt) k r i *
                thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                  (fun _ => gradeMap L hdiag scale frt) k r i' =
              if i = i' then thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i else 0) ∧
            ∑ i, thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i =
              (gradeFamily L hdiag scale frt).regularProjection () n ⊗ₖ
                (1 : Matrix (Str (ColourIdx L hdiag frt) k) (Str (ColourIdx L hdiag frt) k) ℂ)) ∧
         (∀ k r r', r < r' → r' < k → ∀ i i',
            thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i *
              thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r' i' =
            thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r' i' *
              thetaStr (gradeFamily L hdiag scale frt) () n (fun _ => colourCarrier L hdiag scale frt)
                (fun _ => gradeMap L hdiag scale frt) k r i)) ∧
        (∀ (i₀ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
          InN (gradeFamily L hdiag scale frt) () n η →
          prod (gradeFamily L hdiag scale frt) () n
              (iota (gradeFamily L hdiag scale frt) () n i₀ (zeroGrade L hdiag scale frt)) η = η →
            (∀ v : ColourIdx L hdiag frt → ℂ, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) i₀ *ᵥ
                (fun q => η q.1 * v q.2) =
              fun q => η q.1 * ((gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) ()
                (zeroGrade L hdiag scale frt) *ᵥ v) q.2) ∧
            ∀ γ, Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ *ᵥ (fun q => η q.1) =
              if γ = i₀ then (fun q => η q.1) else (0 : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × ColourIdx L hdiag frt → ℂ)) ∧
        (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
          InN (gradeFamily L hdiag scale frt) () n η → ∀ y y' : ColourIdx L hdiag frt → ℂ,
          thetaAfter (gradeFamily L hdiag scale frt) () n (colourCarrier L hdiag scale frt) (gradeMap L hdiag scale frt)
              γ *ᵥ (fun q => η q.1.1 * y q.1.2 * y' q.2) =
            ∑ δ, ∑ δ', fun q : ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × ColourIdx L hdiag frt) × ColourIdx L hdiag frt =>
              prod (gradeFamily L hdiag scale frt) () n η (iota (gradeFamily L hdiag scale frt) () n γ δ) q.1.1 *
              (passageBlock ((colourCarrier L hdiag scale frt).pass ()) δ' δ *ᵥ y) q.1.2 *
              ((gradeMap L hdiag scale frt).Q (gradeFamily L hdiag scale frt) () δ' *ᵥ y') q.2) ∧
        (∀ (γ : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
          InN (gradeFamily L hdiag scale frt) () n η → ∀ (a : ColourIdx L hdiag frt) k,
            ∑ k', Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ (k, a) (k', a) * η k' =
              η k / ((n + 2 : ℕ) : ℂ)) ∧
        (∀ (γ γ' : Fin (n + 2)) (η : (Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) → ℂ),
          InN (gradeFamily L hdiag scale frt) () n η → ∀ (a : ColourIdx L hdiag frt) k,
            ∑ k', ((Theta (gradeFamily L hdiag scale frt) () n (gradeMap L hdiag scale frt) γ ⊗ₖ
                (1 : Matrix (ColourIdx L hdiag frt) (ColourIdx L hdiag frt) ℂ)) *
              thetaAfter (gradeFamily L hdiag scale frt) () n (colourCarrier L hdiag scale frt)
                (gradeMap L hdiag scale frt) γ') ((k, a), a) ((k', a), a) * η k' = η k / ((n + 2 : ℕ) : ℂ) ^ 2)) := by
  refine ⟨fun h => ?_, fun n full => projections_at_numbers_H_core L hdiag scale frt n full⟩
  have e1 := oneHatP_eq_one L hdiag scale frt
  have es := oneHatPStr_eq_one L hdiag scale frt
  have hz := zeroGrade L hdiag scale frt
  have u := uniq_of_one L hdiag scale frt h
  have hQ := (one_grade L hdiag scale frt h).2.1
  refine ⟨⟨by rw [e1, Matrix.conjTranspose_one], by rw [e1, Matrix.one_mul], by simp [e1],
      fun c => by rw [e1]; exact Commute.one_left _⟩,
    fun k r hr => ⟨by rw [es k r hr, Matrix.conjTranspose_one], by rw [es k r hr, Matrix.one_mul],
      by simp [es k r hr], fun c => by rw [es k r hr]; exact Commute.one_left _⟩,
    fun k r r' hr hr' => by rw [es k r hr, es k r' hr'],
    ⟨by rw [e1, hQ], fun η => by rw [e1, Matrix.one_mulVec]⟩, fun η y y' => ?_,
    fun a => by rw [e1, h, Matrix.one_apply_eq]; simp,
    fun a => by rw [es 2 0 (by omega), es 2 1 (by omega), Matrix.one_mul, h, Matrix.one_apply_eq]; simp⟩
  rw [es 2 1 (by omega), Matrix.one_mulVec]
  rw [Fintype.sum_eq_single (zeroGrade L hdiag scale frt) (fun δ hδ => absurd (u δ) hδ)]
  rw [Fintype.sum_eq_single (zeroGrade L hdiag scale frt) (fun δ hδ => absurd (u δ) hδ)]
  rw [passageBlock_zero, hQ, Matrix.one_mulVec, Matrix.one_mulVec]
  funext q
  simp [oneIota]

/-- **Lemma 17.11 (the projections at the numbers).** The printed statement: `projections_at_numbers_H_full`. -/
alias projections_at_numbers_H := projections_at_numbers_H_full

open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.Section17Steps SymPlGH.Paper.StepsNumbers in
/-- **Lemma 17.12 (closures), at the grades of `H`**, in full. With one grade (`𝒩 = ℂ`, whose only
base point is `e = 1`, with `s_e = 1`), every map `X` of a string of colour wires commutes with both
actions, its closure is its trace, a central element, and its character at the base point is the
trace; the closure is a positive functional, and it vanishes on `X^* X` only if `X = 0`. With
`|Γ| = n + 2`, as `closures_H`. -/
theorem closures_H_full :
    (Fintype.card (liftGrades L frt).A = 1 → ∀ k,
      (∀ e : ℂ, e * e = e → e ≠ 0 → e = 1) ∧
      (∀ X : Matrix (StepsNumbers.Str (ColourIdx L hdiag frt) k) (StepsNumbers.Str (ColourIdx L hdiag frt) k) ℂ,
        (∀ c : ℂ, Commute X (c • 1)) ∧ (∀ w : ℂ, X.trace * w = w * X.trace) ∧
        ∀ e : ℂ, e * e = e → e ≠ 0 → e * X.trace = X.trace • e) ∧
      (∀ T : Matrix (StepsNumbers.Str (ColourIdx L hdiag frt) k) (StepsNumbers.Str (ColourIdx L hdiag frt) k) ℂ,
        T.PosSemidef → 0 ≤ T.trace ∧
          ∀ X : Matrix (StepsNumbers.Str (ColourIdx L hdiag frt) k) (StepsNumbers.Str (ColourIdx L hdiag frt) k) ℂ,
            T = Xᴴ * X → T.trace = 0 → X = 0)) ∧
    (∀ (n : ℕ) (k : ℕ),
    (∀ X : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
            ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
          CommutesBoth (gradeFamily L hdiag scale frt) () n
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ()) X →
          IsCentral (gradeFamily L hdiag scale frt) () n
            (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) ∧
          closedValue (gradeFamily L hdiag scale frt) () n X =
            leftMulM ((gradeFamily L hdiag scale frt).regularMul () n)
              (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) *
              (gradeFamily L hdiag scale frt).regularProjection () n ∧
          ∀ e, BasePoint (gradeFamily L hdiag scale frt) () n e →
            0 < (leftMulM ((gradeFamily L hdiag scale frt).regularMul () n) e *
              (gradeFamily L hdiag scale frt).regularProjection () n).trace ∧
            ∃ ρ : ℂ, prod (gradeFamily L hdiag scale frt) () n e
                (closedValue (gradeFamily L hdiag scale frt) () n X *ᵥ
                  (gradeFamily L hdiag scale frt).regularUnit () n) = ρ • e ∧
              ρ = (X * leftAct (gradeFamily L hdiag scale frt) () n e).trace /
                (leftMulM ((gradeFamily L hdiag scale frt).regularMul () n) e *
                  (gradeFamily L hdiag scale frt).regularProjection () n).trace) ∧
        (∀ T : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
            ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
          CommutesBoth (gradeFamily L hdiag scale frt) () n
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ())
            ((strCarrier (gradeFamily L hdiag scale frt) (fun _ => colourCarrier L hdiag scale frt) k).pass ()) T →
          T.PosSemidef →
          ∀ e, BasePoint (gradeFamily L hdiag scale frt) () n e → ∀ ρ : ℂ,
            prod (gradeFamily L hdiag scale frt) () n e
              (closedValue (gradeFamily L hdiag scale frt) () n T *ᵥ (gradeFamily L hdiag scale frt).regularUnit () n) =
              ρ • e →
            0 ≤ ρ ∧ ∀ X : Matrix ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k)
                ((Fin (n + 2) → (gradeFamily L hdiag scale frt).X ()) × Str (ColourIdx L hdiag frt) k) ℂ,
              T = Xᴴ * X → ρ = 0 → X * leftAct (gradeFamily L hdiag scale frt) () n e = 0)) := by
  have base : ∀ e : ℂ, e * e = e → e ≠ 0 → e = 1 := fun e he h0 =>
    mul_left_cancel₀ h0 (by rw [he, mul_one])
  refine ⟨fun _ k => ⟨base, fun X => ⟨fun c => ?_, fun w => mul_comm _ _, fun e he h0 => ?_⟩,
    fun T hT => ⟨hT.trace_nonneg, fun X hX h0 => ?_⟩⟩, fun n k => closures_H_core L hdiag scale frt n k⟩
  · exact (Commute.one_right X).smul_right c
  · rw [base e he h0, one_mul, smul_eq_mul, mul_one]
  · rw [hX] at h0
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h0

/-- **Lemma 17.12 (closures).** The printed statement: `closures_H_full`. -/
alias closures_H := closures_H_full

/-- **Lemma 17.13 (sliding), at the grades of `H`**, in full. With one grade (`𝒩 = ℂ`), every map
`U` of `𝒩` is the multiplication by a number `ζ`, central, and its character is the same at every
base point. With `|Γ| = n + 2`, as `sliding_maps_H`. -/
theorem sliding_maps_H_full :
    (Fintype.card (liftGrades L frt).A = 1 → ∀ U : Matrix Unit Unit ℂ,
      ∃ ζ : ℂ, (∀ k k', U k k' = ζ) ∧ (∀ w : ℂ, ζ * w = w * ζ) ∧
        ∀ e e' : ℂ, e * e = e → e ≠ 0 → e' * e' = e' → e' ≠ 0 →
          ∀ r r' : ℂ, e * ζ = r * e → e' * ζ = r' * e' → r = r') ∧
    (∀ (n : ℕ) (_ : Fintype.card (liftGrades L frt).A = n + 2) {U : MapN GF () n (Wire.unit GF) (Wire.unit GF)} (_ : BuiltH L hdiag scale frt n .unit .unit U),
    ∃ ζ : (Fin (n + 2) → (GF).X ()) → ℂ, IsCentral GF () n ζ ∧
          (∀ k k' : Fin (n + 2) → (GF).X (),
            U (k, ()) (k', ()) = (leftMulM ((GF).regularMul () n) ζ * (GF).regularProjection () n) k k') ∧
          ∀ (e e' : (Fin (n + 2) → (GF).X ()) → ℂ), BasePoint GF () n e → BasePoint GF () n e' →
            leftAct GF () n e * rightAct GF () n ((KC).pass ()) e' ≠ 0 →
            ∀ r r' : ℂ, prod GF () n e ζ = r • e → prod GF () n e' ζ = r' • e' → r = r') := by
  refine ⟨fun _ U => ⟨U () (), fun _ _ => rfl, fun w => mul_comm _ _,
    fun e e' he h0 he' h0' r r' hr hr' => ?_⟩, fun n full U hU => sliding_maps_H_core L hdiag scale frt n full hU⟩
  have b : ∀ e : ℂ, e * e = e → e ≠ 0 → e = 1 := fun e he h0 =>
    mul_left_cancel₀ h0 (by rw [he, mul_one])
  rw [b e he h0, one_mul, mul_one] at hr
  rw [b e' he' h0', one_mul, mul_one] at hr'
  rw [← hr, ← hr']

/-- **Lemma 17.13 (sliding).** The printed statement: `sliding_maps_H_full`. -/
alias sliding_maps_H := sliding_maps_H_full

/-- **Lemma 17.14 (tables), at the grades of `H`**, in full. With one grade, the tables are functions
on the one-element label set, all of which form a closed family whose members lie on finitely many
lines and whose nonzero entries agree. With `|Γ| = n + 2` and a base point `e`, the tables at `e` of
the closed diagrams of structural maps and grade maps with `k` label legs belong, for all `k`, to one
closed family of complex tables on the grades whose members with `k` positions lie on finitely many
lines, for every `k`, and any two nonzero entries of a member differ by a root of unity; and, as
`tables_H`, the same holds for the tables with values in the number field of any presentation. -/
theorem tables_H_full :
    (Fintype.card (liftGrades L frt).A = 1 → ∃ F : ComplexClosedFamily 1,
      (∀ k (f : (Fin k → Fin 1) → ℂ), f ∈ F.functions k) ∧
      (∀ k, (SymPlGH.projectiveRay ℂ '' F.functions k).Finite) ∧
      (∀ (k : ℕ) (f : (Fin k → Fin 1) → ℂ), f ∈ F.functions k →
        ∀ a b, f a ≠ 0 → f b ≠ 0 → ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1)) ∧
    (∀ (n : ℕ) (full : Fintype.card (liftGrades L frt).A = n + 2) (e : (Fin (n + 2) → (GF).X ()) → ℂ)
        (he : BasePoint GF () n e),
      (∃ F : ComplexClosedFamily (n + 2),
        (∀ (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)), TablesDg L hdiag scale frt n k D →
          table () n e D ∈ F.functions k) ∧
        (∀ k, (SymPlGH.projectiveRay ℂ '' F.functions k).Finite) ∧
        (∀ (k : ℕ) (f : (Fin k → Fin (n + 2)) → ℂ), f ∈ F.functions k →
          ∀ a b, f a ≠ 0 → f b ≠ 0 → ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1)) ∧
      ∀ (P : SymPlGH.Statement.Presentation (n + 2)) (κ : P.K →+* ℂ),
        (∀ (k : ℕ) (D : MapN GF () n (Lpow GF () k) (Wire.unit GF)), TablesDg L hdiag scale frt n k D →
            ∀ f : (Fin k → Fin (n + 2)) → P.K, (∀ t, κ (f t) = table () n e D t) →
              f ∈ ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k) ∧
          (∀ k, (projectiveRay P.K '' ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k).Finite) ∧
          (∀ (k : ℕ) (f : (Fin k → Fin (n + 2)) → P.K),
            f ∈ ((tableSchemeH L hdiag scale frt n full e he).family P κ).functions k →
            ∀ a b, f a ≠ 0 → f b ≠ 0 → ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1)) := by
  refine ⟨fun _ => ⟨allTablesOne, fun _ _ => Set.mem_univ _, allTablesOne_rays_finite,
    fun k f _ a b ha _ => ⟨1, one_pos, ?_⟩⟩, fun n full e he => ⟨?_, fun P κ => tables_H_core L hdiag scale frt n full e he P κ⟩⟩
  · rw [Subsingleton.elim b a, div_self ha, one_pow]
  · obtain ⟨c1, c2, c3⟩ := tablesC_H L hdiag scale frt n full e he
    refine ⟨schemeFamilyC (tableSchemeH L hdiag scale frt n full e he), c1, c2, ?_⟩
    rintro k f ⟨⟨D, hD⟩, rfl⟩ a b ha hb
    exact c3 k D hD b a hb ha

/-- **Lemma 17.14 (tables).** The printed statement: `tables_H_full`. -/
alias tables_H := tables_H_full

end SymPlGH.Paper.Section17GradeWire
