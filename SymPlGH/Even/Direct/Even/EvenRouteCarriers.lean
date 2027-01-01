module

public import SymPlGH.Even.Direct.RailCarrier
public import SymPlGH.Even.Record.ReaderLineFacts
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Even.Direct.EntranceLetterCarrier
public import SymPlGH.Even.Direct.CupLaw

/-!
# Carriers and readers moved to the coordinates of a letter

Theorem 14.1 (the letter coordinates of the table), Lemmas 13.23, 14.24 and 14.32.

A unitary `U : Y → Y'` between two coordinate spaces of a letter (a change of letter coordinates, or a
numbering `Y ≃ Fin n`) moves a carrier of a code family on `Y` to one on `Y'`
(`CodeFamily.Carrier.conj`, passages `transportCodePassage U`, blocks `U B Uᴴ`), its readers
(`CodeFamily.Reader.conj`, projections `U ρ_x Uᴴ`) and their letter facts (`ReaderLineFacts.conj`):
conjugation by `U` is a unital `*`-homomorphism which keeps ranks. The mate carrier is moved by the
conjugate unitary `Ū` (`conj_mate_block`).

`NameCarriers F n`: the carriers of the two orientations of a name on `Fin n`, the dual orientation
carrying the genuine mates, a natural reader of one code on each orientation, the cup law of the two
readers (`CupLawRaw`, Lemma 13.23), and the orientations read as lines with their letter facts.
`NameCarriers.ofCarrier` builds it from a carrier on any coordinates, a unitary to `Fin n`, readers of
the carrier and of its mate by the same code, and their cup laws (moved by `CupLawRaw.conj`).
`Carrier.constReader`: the constant reader `[x = p] I` at a point passed literally by every code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- Conjugation by `U`, `M ↦ U M Uᴴ`. -/
def unitaryConj (U : Matrix Y' Y ℂ) (M : Matrix Y Y ℂ) : Matrix Y' Y' ℂ := U * M * Uᴴ

variable {U : Matrix Y' Y ℂ}

/-- Unitary conjugation is multiplicative. -/
theorem unitaryConj_mul (iso : Uᴴ * U = 1) (M N : Matrix Y Y ℂ) :
    unitaryConj U (M * N) = unitaryConj U M * unitaryConj U N := by
  simp only [unitaryConj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, iso, Matrix.one_mul]

/-- Unitary conjugation sends the identity to the identity. -/
theorem unitaryConj_one (coiso : U * Uᴴ = 1) : unitaryConj U 1 = 1 := by
  rw [unitaryConj, Matrix.mul_one, coiso]

/-- Unitary conjugation sends zero to zero. -/
theorem unitaryConj_zero : unitaryConj U 0 = 0 := by simp [unitaryConj]

/-- Unitary conjugation commutes with finite sums. -/
theorem unitaryConj_sum {ι : Type} (s : Finset ι) (f : ι → Matrix Y Y ℂ) :
    unitaryConj U (∑ i ∈ s, f i) = ∑ i ∈ s, unitaryConj U (f i) := by
  simp only [unitaryConj, Matrix.mul_sum, Matrix.sum_mul]

/-- Unitary conjugation commutes with scalar multiplication. -/
theorem unitaryConj_smul (c : ℂ) (M : Matrix Y Y ℂ) : unitaryConj U (c • M) = c • unitaryConj U M := by
  simp only [unitaryConj, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitary conjugation commutes with the conjugate transpose. -/
theorem unitaryConj_conjTranspose (M : Matrix Y Y ℂ) : (unitaryConj U M)ᴴ = unitaryConj U Mᴴ := by
  simp only [unitaryConj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The transpose of a unitary conjugate is the conjugate by the entrywise conjugate. -/
theorem unitaryConj_transpose (M : Matrix Y Y ℂ) :
    (unitaryConj U M)ᵀ = unitaryConj (U.map star) Mᵀ := by
  ext a b
  simp only [unitaryConj, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Unitary conjugation keeps the rank. -/
theorem unitaryConj_rank (iso : Uᴴ * U = 1) (M : Matrix Y Y ℂ) : (unitaryConj U M).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have back : M = Uᴴ * unitaryConj U M * U := by
      simp only [unitaryConj, ← Matrix.mul_assoc, iso, Matrix.one_mul]
      rw [Matrix.mul_assoc, iso, Matrix.mul_one]
    calc M.rank = (Uᴴ * unitaryConj U M * U).rank := by rw [← back]
      _ ≤ (unitaryConj U M).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- The entrywise conjugate is the transpose of the conjugate transpose. -/
theorem map_star_eq (U : Matrix Y' Y ℂ) : U.map star = (Uᴴ)ᵀ := by
  ext; rfl

/-- The conjugate transpose of the entrywise conjugate is the transpose. -/
theorem map_star_conjTranspose (U : Matrix Y' Y ℂ) : (U.map star)ᴴ = Uᵀ := by
  ext; simp

/-- The entrywise conjugate of a unitary is an isometry. -/
theorem map_star_iso (iso : Uᴴ * U = 1) : (U.map star)ᴴ * U.map star = 1 := by
  rw [map_star_conjTranspose, map_star_eq, ← Matrix.transpose_mul, iso, Matrix.transpose_one]

/-- The entrywise conjugate of a unitary is a coisometry. -/
theorem map_star_coiso (coiso : U * Uᴴ = 1) : U.map star * (U.map star)ᴴ = 1 := by
  rw [map_star_conjTranspose, map_star_eq, ← Matrix.transpose_mul, coiso, Matrix.transpose_one]

/-- The blocks of a transported code passage are the unitary conjugates of the blocks. -/
theorem transportCodePassage_block' {D : Type} [Fintype D] [DecidableEq D] (U : Matrix Y' Y ℂ)
    (p : Matrix (Y × D) (D × Y) ℂ) (j i : D) :
    passageBlock (transportCodePassage U p) j i = unitaryConj U (passageBlock p j i) :=
  transportCodePassage_block U p j i

/-- A transported code passage keeps checkerboard block projections. -/
theorem transportCodePassage_magic {D : Type} [Fintype D] [DecidableEq D] (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    {p : Matrix (Y × D) (D × Y) ℂ} (h : CheckerboardBlockProjections p) :
    CheckerboardBlockProjections (transportCodePassage U p) where
  hermitian a x := by
    rw [transportCodePassage_block', Matrix.IsHermitian, unitaryConj_conjTranspose, (h.hermitian a x).eq]
  rowProduct a x z := by
    simp only [transportCodePassage_block']
    refine (unitaryConj_mul iso _ _).symm.trans ?_
    rw [h.rowProduct]
    split_ifs <;> simp [unitaryConj_zero]
  columnProduct x a c := by
    simp only [transportCodePassage_block']
    refine (unitaryConj_mul iso _ _).symm.trans ?_
    rw [h.columnProduct]
    split_ifs <;> simp [unitaryConj_zero]
  rowSum a := by
    simp only [transportCodePassage_block', ← unitaryConj_sum, h.rowSum, unitaryConj_one coiso]
  columnSum x := by
    simp only [transportCodePassage_block', ← unitaryConj_sum, h.columnSum, unitaryConj_one coiso]

/-- Taking the entrywise conjugate twice gives the matrix back. -/
theorem map_star_map_star (U : Matrix Y' Y ℂ) : (U.map star).map star = U := by
  ext; simp

/-- The cup law survives a change of coordinates: conjugation by `U` on the first orientation and by
`Ū` on the second. -/
theorem CupLawRaw.conj {X : Type} {ρ : X → Matrix Y Y ℂ} {Q : X → X → Matrix Y Y ℂ} {ρ' : X → Matrix Y Y ℂ}
    (h : CupLawRaw ρ Q ρ') (iso : Uᴴ * U = 1) :
    CupLawRaw (fun x => unitaryConj U (ρ x)) (fun y y' => unitaryConj U (Q y y'))
      (fun y => unitaryConj (U.map star) (ρ' y)) := by
  intro x y y' hx
  rw [unitaryConj_transpose, map_star_map_star, ← unitaryConj_mul iso, ← unitaryConj_mul iso, h x y y' hx,
    unitaryConj_zero]

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- **A carrier moved along a unitary `U` of its coordinates** (Theorem 14.1): blocks `U B Uᴴ`. -/
def Carrier.conj (P : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) : F.Carrier Y' where
  pass s := transportCodePassage U (P.pass s)
  unitary s := (transportCodePassage_magic iso coiso (P.magic s)).unitary
  magic s := transportCodePassage_magic iso coiso (P.magic s)
  braid s t := SymPlGH.Record.Direct.ProbeHalfBraid.transport (P.braid s t) U iso coiso

/-- The blocks of a conjugated carrier are the unitary conjugates of the blocks. -/
theorem Carrier.conj_block (P : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (s : σ) (a b : F.X s) :
    passageBlock ((P.conj U iso coiso).pass s) a b = unitaryConj U (passageBlock (P.pass s) a b) :=
  transportCodePassage_block' U _ a b

/-- **A reader moved along a unitary `U`**: projections `U ρ_x Uᴴ`. -/
def Reader.conj {P : F.Carrier Y} {s : σ} (ρ : F.Reader P s) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1)
    (coiso : U * Uᴴ = 1) : F.Reader (P.conj U iso coiso) s where
  proj x := unitaryConj U (ρ.proj x)
  herm x := by rw [Matrix.IsHermitian, unitaryConj_conjTranspose, (ρ.herm x).eq]
  orth x x' := by
    rw [← unitaryConj_mul iso, ρ.orth]
    split_ifs <;> simp [unitaryConj_zero]
  sum := by rw [← unitaryConj_sum, ρ.sum, unitaryConj_one coiso]
  natural t a c x := by
    rw [Carrier.conj_block, ← unitaryConj_mul iso, ρ.natural t a c x, unitaryConj_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [unitaryConj_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [unitaryConj_smul, unitaryConj_mul iso, Carrier.conj_block]

/-- **The constant reader at a point passed literally** (Lemma 13.19): `ρ_x = [x = p] I`. It is
natural for every carrier once every code crosses `s` literally at `p` (`PointFlips`). -/
def Carrier.constReader (P : F.Carrier Y) (s : σ) (p : F.X s) (flips : F.PointFlips s p) : F.Reader P s where
  proj x := if x = p then 1 else 0
  herm x := by split_ifs <;> simp [Matrix.IsHermitian]
  orth x x' := by
    by_cases hx : x = p <;> by_cases hx' : x' = p
    · subst hx hx'; simp
    · subst hx; simp [hx', Ne.symm hx']
    · subst hx'; simp [hx]
    · simp [hx, hx']
  sum := by rw [Finset.sum_ite_eq' Finset.univ p (fun _ => (1 : Matrix Y Y ℂ))]; simp
  natural t a c x := by
    have entry : ∀ b x', passageBlock (F.cross t s) b c x' x • ((if x' = p then (1 : Matrix Y Y ℂ) else 0) *
        passageBlock (P.pass t) a b) =
        if x' = p ∧ b = c ∧ x = p then passageBlock (P.pass t) a b else 0 := by
      intro b x'
      by_cases hx' : x' = p
      · subst hx'
        have hf := flips t b (c, x)
        change F.cross t s (x', b) (c, x) • _ = _
        rw [hf]
        simp only [Prod.mk.injEq, ↓reduceIte, Matrix.one_mul, true_and]
        by_cases hb : b = c
        · subst hb
          by_cases hxp : x = x' <;> simp [hxp]
        · have hb' : c ≠ b := Ne.symm hb
          simp [hb, hb']
      · simp [hx']
    simp only [entry]
    by_cases hx : x = p
    · subst hx
      simp only [ite_true, Matrix.mul_one, and_true]
      rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · simp [hx]

/-- The projections of the constant reader are the indicators of `p`. -/
theorem Carrier.constReader_proj (P : F.Carrier Y) (s : σ) (p : F.X s) (flips : F.PointFlips s p) (x : F.X s) :
    (P.constReader s p flips).proj x = if x = p then 1 else 0 := rfl

end SymPlGH.Evaluation.Frames.CodeFamily

namespace SymPlGH.Even.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- The carried fibre of a conjugated carrier is the unitary conjugate of the fibre. -/
theorem carriedFibre_conj (P : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (s : σ)
    (ρ : F.Reader P s) (x : F.X s) :
    ComplexRecordData.carriedFibre ((P.conj U iso coiso).pass s) (ρ.conj U iso coiso).proj x =
      unitaryConj U (ComplexRecordData.carriedFibre (P.pass s) ρ.proj x) := by
  simp only [ComplexRecordData.carriedFibre, unitaryConj_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [unitaryConj_mul iso]
  congr 1
  exact transportCodePassage_block' U _ x y

/-- **The letter facts survive a change of coordinates**: ranks and idempotents are invariant under
conjugation by a unitary. -/
theorem ReaderLineFacts.conj {P : F.Carrier Y} {s : σ} {ρ : F.Reader P s} (h : ReaderLineFacts P s ρ)
    (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) :
    ReaderLineFacts (P.conj U iso coiso) s (ρ.conj U iso coiso) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · change (unitaryConj U (ρ.proj x)).rank ≤ 1
    rw [unitaryConj_rank iso]
    exact h.1 x
  · rw [carriedFibre_conj, ← unitaryConj_mul iso, h.2.1 x]
  · rw [carriedFibre_conj, unitaryConj_rank iso]
    exact h.2.2 x

/-- **The mate of a moved carrier is the moved mate, along the conjugate unitary** (Theorem 14.1). -/
theorem conj_mate_block (P : F.Carrier Y) (U : Matrix Y' Y ℂ) (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1)
    (s : σ) (j l : F.X s) :
    passageBlock (((SymPlGH.Record.Direct.CodeFamily.Carrier.mate P).conj (U.map star) (map_star_iso iso)
        (map_star_coiso coiso)).pass s) j l =
      (passageBlock ((P.conj U iso coiso).pass s) l j)ᵀ := by
  rw [CodeFamily.Carrier.conj_block, CodeFamily.Carrier.conj_block, unitaryConj_transpose,
    SymPlGH.Record.Direct.CodeFamily.Carrier.mate_block]

/-- **The two orientations of a name** (Lemmas 13.23, 14.24 and 14.32): carriers on `Fin n`, the
dual orientation carrying the genuine mates, a natural reader of one code on each orientation whose
readers satisfy the cup law at the genuine cups of both orientations (`CupLawRaw`, the hypothesis of
Lemma 13.23 that the mate of the reader on the dual orientation makes the cups natural), and the orientations read as
lines with the letter facts of Lemma 13.23. -/
structure NameCarriers (F : CodeFamily σ) (n : ℕ) where
  carrier : Bool → F.Carrier (Fin n)
  mate : ∀ s j l, passageBlock ((carrier true).pass s) j l = (passageBlock ((carrier false).pass s) l j)ᵀ
  sort : Bool → σ
  reader : ∀ o, F.Reader (carrier o) (sort o)
  isLine : Bool → Prop
  facts : ∀ o, isLine o → ReaderLineFacts (carrier o) (sort o) (reader o)
  sameSort : sort true = sort false
  cupLaw : ∀ o, CupLawRaw (reader o).proj (passageBlock ((carrier o).pass (sort o)))
    (fun y => (reader (!o)).proj (cast (congrArg F.X (sortFlip_eq sort sameSort o)) y))

open SymPlGH.Record.Direct in
/-- **The orientations of a name from a carrier and its mate** (Theorem 14.1): the carrier `P` moved to the
letter coordinates `Fin n` by a unitary `U`, its mate carrier moved by `Ū`, with a reader of each by the
same code `s` and the cup laws of the two orientations. -/
def NameCarriers.ofCarrier {n : ℕ} (P : F.Carrier Y) (U : Matrix (Fin n) Y ℂ) (iso : Uᴴ * U = 1)
    (coiso : U * Uᴴ = 1) (s : σ) (ρ : F.Reader P s) (ρ' : F.Reader (CodeFamily.Carrier.mate P) s)
    (line line' : Prop) (facts : line → ReaderLineFacts P s ρ)
    (facts' : line' → ReaderLineFacts (CodeFamily.Carrier.mate P) s ρ')
    (law : CupLawRaw ρ.proj (passageBlock (P.pass s)) ρ'.proj)
    (law' : CupLawRaw ρ'.proj (passageBlock ((CodeFamily.Carrier.mate P).pass s)) ρ.proj) : NameCarriers F n where
  carrier o := match o with
    | true => (CodeFamily.Carrier.mate P).conj (U.map star) (map_star_iso iso) (map_star_coiso coiso)
    | false => P.conj U iso coiso
  mate t j l := conj_mate_block P U iso coiso t j l
  sort _ := s
  reader o := match o with
    | true => ρ'.conj (U.map star) (map_star_iso iso) (map_star_coiso coiso)
    | false => ρ.conj U iso coiso
  isLine o := match o with
    | true => line'
    | false => line
  facts o := match o with
    | true => fun h => (facts' h).conj (U.map star) (map_star_iso iso) (map_star_coiso coiso)
    | false => fun h => (facts h).conj U iso coiso
  sameSort := rfl
  cupLaw o := match o with
    | true => by
        intro x y y' h
        simp only [cast_eq]
        rw [CodeFamily.Carrier.conj_block]
        have hl := (law'.conj (U := U.map star) (map_star_iso iso)) x y y' h
        rwa [map_star_map_star] at hl
    | false => by
        intro x y y' h
        simp only [cast_eq]
        rw [CodeFamily.Carrier.conj_block]
        exact (law.conj (U := U) iso) x y y' h

end SymPlGH.Even.Record
