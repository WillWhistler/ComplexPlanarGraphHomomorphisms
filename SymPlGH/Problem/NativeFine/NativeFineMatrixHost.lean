module

public import SymPlGH.Problem.Marked.MarkedSupportedCup
public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Problem.Marked.MarkedCheckerboardPacketEnds
public import SymPlGH.Problem.Native.NativeSaturatedReader

/-!
# Paid matrix multiplication on the fine site

Bending a supported identity gives its own cup with the same
field price. Closing the two adjacent middle ports implements
matrix multiplication in the occupied chart.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH SymPlGH.CopyPartition Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding
local notation "Id" => (1 : Matrix I I ℂ)

/-- Bend the supplied paid identity into an unnormalized cup.
Its field multiplier is the multiplier of the original wire. -/
theorem currentCodeMapBank_bendIdentity {word : Fin n → Bool} {p : Fin n → R.PortCurrent}
    (J : Matrix (Fin n → Colour) I ℂ)
    (wire : Id ∈ R.currentCodeMapBank word word p p J J) :
    coordinateCupColumn ∈ R.currentCodeMapBank Fin.elim0 (Fin.append word (word ∘ Fin.rev))
      Fin.elim0 (Fin.append p (fun i => -p i.rev)) emptyPacketChart (bentCupInclusion J) := by
  obtain ⟨G,s,live,read⟩ := wire
  refine ⟨G.bendInput,s,live,?_⟩
  ext pins void
  have value := G.table_bendInput_supported emb J (emb s)
    (by simpa only [Matrix.mul_one] using read) pins
  have sameCup : @coordinateCupColumn I (Classical.decEq I) = @coordinateCupColumn I ‹DecidableEq I› :=
    congrArg (@coordinateCupColumn I) (Subsingleton.elim _ _)
  rw [sameCup] at value
  let m := balancedCopyScale (Fintype.card I)
  have mLive := balancedCopyScale_ne_zero (Fintype.card I) (Fintype.card_pos : 0 < Fintype.card I)
  change emb (G.bendInput.table pins Fin.elim0) =
    (emb s * m) * (bentCupInclusion J * (m⁻¹ • (coordinateCupColumn : Matrix (I × I) Unit ℂ))) pins () at value
  have empty : void = Fin.elim0 := Subsingleton.elim _ _
  subst void
  change emb (G.bendInput.table pins Fin.elim0) = _
  rw [value,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← mul_assoc,
    mul_assoc (emb s) m,mul_inv_cancel₀ mLive,mul_one]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_unique,emptyPacketChart,Matrix.of_apply,star_one,mul_one]

variable {side : Bool}

local notation "site" => (fun _ : Fin 1 => side)
local notation "word" => neutralChannelWord side

private theorem zeroAppend (a b : ℕ) :
    Fin.append (0 : Fin a → R.PortCurrent) (0 : Fin b → R.PortCurrent) = 0 := by
  funext i
  exact Fin.addCases (fun j => Fin.append_left _ _ j) (fun j => Fin.append_right _ _ j) i

omit [Fintype I] [DecidableEq I] [Nonempty I] in
private theorem real_one_site_cup_chart (J : Matrix (Fin 1 → Colour) I ℂ)
    (real : ∀ x i, star (J x i) = J x i) :
    bentCupInclusion J = orderedProductChart J J := by
  ext pins ⟨a,b⟩
  let cut := (Fin.appendEquiv 1 1).symm pins
  have flip : cut.2 ∘ Fin.rev = cut.2 := by
    funext i
    exact congrArg cut.2 (Subsingleton.elim i.rev i)
  have split : Fin.append cut.1 (cut.2 ∘ Fin.rev) = pins := by
    rw [flip]
    exact (Fin.appendEquiv 1 1).apply_symm_apply pins
  calc
    _ = J cut.1 a * star (J cut.2 b) :=
      (congrArg (fun p => bentCupInclusion J p (a,b)) split).symm.trans
        (bentCupInclusion_apply J cut.1 cut.2 a b)
    _ = _ := by rw [real]; rfl

/-- The fine cup uses the same real occupied chart at each end. -/
theorem currentCodeMapBank_fineCup (J : Matrix (Fin 1 → Colour) I ℂ)
    (real : ∀ x i, star (J x i) = J x i)
    (wire : Id ∈ R.currentCodeMapBank site site 0 0 J J) :
    coordinateCupColumn ∈ R.currentCodeMapBank Fin.elim0 word 0 0 emptyPacketChart
      (orderedProductChart J J) := by
  have bent := R.currentCodeMapBank_bendIdentity J wire
  have empty : (fun i : Fin 1 => -(0 : Fin 1 → R.PortCurrent) i.rev) = 0 := by
    funext i
    simp only [Pi.zero_apply,neg_zero]
  have zeroInput : (Fin.elim0 : Fin 0 → R.PortCurrent) = 0 := funext fun i => i.elim0
  have reverse : site ∘ Fin.rev = site := rfl
  simpa only [empty,zeroInput,reverse,zeroAppend,real_one_site_cup_chart J real] using bent

/-- Use the original fine equality strand twice through and once
as a cap to multiply two physical matrix hosts. -/
theorem currentCodeMapBank_fineMatrixProduct
    (J : Matrix (Fin 1 → Colour) I ℂ)
    (real : ∀ x i, star (J x i) = J x i)
    (wire : Id ∈ R.currentCodeMapBank site site 0 0 J J)
    (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
    (keep : ∀ t, emb (conj t) = star (emb t))
    (edge : ∀ a b, emb (P.block a b ^ (M.period - 1)) = star (emb (P.block a b)))
    (left : ∀ j a, emb (P.leftFields.get (M.leftLabel j) a) = star (emb (P.leftFields.get j a)))
    (right : ∀ j b, emb (P.rightFields.get (M.rightLabel j) b) = star (emb (P.rightFields.get j b))) :
    let K := orderedProductChart J J
    matrixHostProductMatrix ∈ R.currentCodeMapBank (Fin.append word word) word 0 0
      (orderedProductChart K K) K := by
  intro K
  let cup : Matrix (I × I) Unit ℂ := coordinateCupColumn
  have cap := R.currentCodeMapBank_adjoint M edge left right conj keep (R.currentCodeMapBank_fineCup J real wire)
  have placed := R.currentCodeMapBank_parallel wire (R.currentCodeMapBank_parallel cap wire)
  let source : (I × I) × (I × I) ≃ I × ((I × I) × I) :=
    ⟨fun p => (p.1.1,((p.1.2,p.2.1),p.2.2)),
      fun p => ((p.1,p.2.1.1),(p.2.1.2,p.2.2)),fun _ => rfl,fun _ => rfl⟩
  let target : I × I ≃ I × (Unit × I) :=
    ⟨fun p => (p.1,((),p.2)),fun p => (p.1,p.2.2),fun _ => rfl,by
      rintro ⟨a,⟨⟩,b⟩
      rfl⟩
  have inWord : Fin.append site (Fin.append word site) = Fin.append word word := by
    funext i
    fin_cases i <;> rfl
  have outWord : Fin.append site (Fin.append (Fin.elim0 : Fin 0 → Bool) site) = word := by
    funext i
    fin_cases i <;> rfl
  have inChart : (orderedProductChart J (orderedProductChart K J)).submatrix id source =
      orderedProductChart K K := by
    ext pins ⟨⟨a,b⟩,⟨c,d⟩⟩
    simp only [K,orderedProductChart,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,id_eq,source,
      Equiv.coe_fn_mk]
    let tail := (Fin.appendEquiv 1 3).symm pins
    let middle := (Fin.appendEquiv 2 1).symm tail.2
    let inner := (Fin.appendEquiv 1 1).symm middle.1
    let pairs := (Fin.appendEquiv 2 2).symm pins
    let first := (Fin.appendEquiv 1 1).symm pairs.1
    let last := (Fin.appendEquiv 1 1).symm pairs.2
    let one := Equiv.funUnique (Fin 1) Colour
    have aRead : tail.1 = first.1 := one.injective rfl
    have bRead : inner.1 = first.2 := one.injective rfl
    have cRead : inner.2 = last.1 := one.injective rfl
    have dRead : middle.2 = last.2 := one.injective rfl
    change J tail.1 a * ((J inner.1 b * J inner.2 c) * J middle.2 d) =
      (J first.1 a * J first.2 b) * (J last.1 c * J last.2 d)
    rw [aRead,bRead,cRead,dRead]
    ring
  have outChart : (orderedProductChart J (orderedProductChart emptyPacketChart J)).submatrix id target = K := by
    ext pins ⟨a,b⟩
    simp only [K,orderedProductChart,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,id_eq,target,
      Equiv.coe_fn_mk,emptyPacketChart,Matrix.of_apply,one_mul]
    let pair := (Fin.appendEquiv 1 1).symm pins
    change J pair.1 a * J ((Fin.appendEquiv 0 1).symm pair.2).2 b = J pair.1 a * J pair.2 b
    have endRead : ((Fin.appendEquiv 0 1).symm pair.2).2 = pair.2 :=
      (Equiv.funUnique (Fin 1) Colour).injective rfl
    rw [endRead]
  have keepPins (a : ℕ) : (fun pins : Fin a → Colour => pins ∘ Fin.cast (rfl : a = a)) = id := by
    funext pins
    simp only [Fin.cast_refl,Function.comp_id,id_eq]
  have result := R.currentCodeMapBank_recastCuts
    (u' := Fin.append word word) (v' := word) (p' := (0 : Fin 4 → R.PortCurrent))
    (q' := (0 : Fin 2 → R.PortCurrent)) (A' := orderedProductChart K K) (B' := K) placed rfl rfl
    (by simpa only [Fin.cast_refl,Function.comp_id] using inWord)
    (by simpa only [Fin.cast_refl,Function.comp_id] using outWord)
    (by simp only [Fin.cast_refl,Function.comp_id,zeroAppend])
    (by simp only [Fin.cast_refl,Function.comp_id,zeroAppend])
    source target
    (by rwa [keepPins])
    (by rwa [keepPins])
  have product : ((Id ⊗ₖ (cupᴴ ⊗ₖ Id)).submatrix target source) = matrixHostProductMatrix := by
    ext ⟨a,b⟩ ⟨⟨x,y⟩,⟨z,w⟩⟩
    change Id a x * (star (cup (y,z) ()) * Id b w) =
      if a = x ∧ y = z ∧ b = w then 1 else 0
    simp only [cup,coordinateCupColumn,Matrix.of_apply,Matrix.one_apply,apply_ite star,star_one,star_zero]
    by_cases first : a = x <;> by_cases middle : y = z <;> by_cases last : b = w <;>
      simp [first,middle,last]
  rwa [product] at result

end SymPlGH.TwoSorted.ResiduePalette
