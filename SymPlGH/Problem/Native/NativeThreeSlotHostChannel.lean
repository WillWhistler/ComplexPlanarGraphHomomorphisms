module

public import SymPlGH.Problem.Native.NativeNeutralOrderedLibrary
public import SymPlGH.Problem.CurrentCodeMapBank
public import SymPlGH.Problem.Marked.MarkedChannelRotation
public import SymPlGH.Problem.Ordinary.OrdinaryLeftHostChannelPlacement
public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotOperators
public import SymPlGH.Core.SupportedUnitaryHostChannel

/-!
# Paid host coefficients of a native three-slot operator

Close the ancillary interval on the marked shore and contract
its occupied charts. Both host ends stay on the original fine
carrier. The scalar uses the occupied ancillary cardinality.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH Matrix SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I Z : Type}

local notation "Colour" => Fin l ⊕ Fin r
local notation "emb" => P.field.complexEmbedding

private theorem reindex_sandwich {A B U : Type} [Fintype U]
    (V : Matrix A U ℂ) (T : Matrix U U ℂ) (e : B ≃ A) :
    (V * T * Vᴴ).submatrix e e = V.submatrix e id * T * (V.submatrix e id)ᴴ := by
  rw [Matrix.conjTranspose_submatrix]
  change _ = V.submatrix e (Equiv.refl U) *
    T.submatrix (Equiv.refl U) (Equiv.refl U) * Vᴴ.submatrix (Equiv.refl U) e
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

private abbrev singleChart (J : Matrix (Fin 1 → Colour) I ℂ) : Matrix Colour I ℂ :=
  J.submatrix (Equiv.funUnique (Fin 1) Colour).symm id

private theorem pairChart_read (J : Matrix (Fin 1 → Colour) I ℂ) :
    (singleChart J ⊗ₖ singleChart J).submatrix (finTwoArrowEquiv Colour) id =
      orderedProductChart J J := by
  ext a i
  let cut := (Fin.appendEquiv 1 1).symm a
  let one := Equiv.funUnique (Fin 1) Colour
  change J (one.symm (one cut.1)) i.1 * J (one.symm (one cut.2)) i.2 = J cut.1 i.1 * J cut.2 i.2
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

private theorem tripleChart_read (J : Matrix (Fin 1 → Colour) I ℂ)
    (K : Matrix (Colour × Colour) Z ℂ) :
    (singleChart J ⊗ₖ K).submatrix (ordinaryHeadPairEquiv Colour) id =
      orderedProductChart J (K.submatrix (finTwoArrowEquiv Colour) id) := by
  ext a i
  let cut := (Fin.appendEquiv 1 2).symm a
  let one := Equiv.funUnique (Fin 1) Colour
  change J (one.symm (one cut.1)) i.1 * K (finTwoArrowEquiv Colour cut.2) i.2 =
    J cut.1 i.1 * K (finTwoArrowEquiv Colour cut.2) i.2
  rw [Equiv.symm_apply_apply]

/-- A native operator and its placed adjoint give the normalized
channel of the first site by a contour join on the other two. -/
theorem currentCodeMapBank_threeSlotHostChannel
    [Fintype I] [Fintype Z] [Nonempty Z] [Nonempty Colour] (side : Bool)
    (J : Matrix (Fin 1 → Colour) I ℂ) (K : Matrix (Fin 2 → Colour) Z ℂ)
    (real : ∀ a i, star (J a i) = J a i) (iso : Kᴴ * K = 1)
    {T : Matrix (I × Z) (I × Z) ℂ}
    (actual : T ∈ R.currentCodeMapBank (fun _ : Fin 3 => side) (fun _ : Fin 3 => side)
      0 0 (orderedProductChart J K) (orderedProductChart J K))
    (mate : Tᴴ ∈ R.currentCodeMapBank (fun _ : Fin 3 => side) (fun _ : Fin 3 => side)
      0 0 (orderedProductChart J K) (orderedProductChart J K)) :
    unitaryHostChannel T ∈ R.currentCodeMapBank (neutralChannelWord side)
      (neutralChannelWord side) 0 0 (orderedProductChart J J) (orderedProductChart J J) := by
  have word : neutralChannelWord side = (fun _ : Fin 2 => side) := by
    funext i
    fin_cases i <;> rfl
  rw [word]
  obtain ⟨G,s,sLive,gRead⟩ := actual
  obtain ⟨H,t,tLive,hRead⟩ := mate
  let j := singleChart J
  let k := K.submatrix (finTwoArrowEquiv Colour).symm id
  let triple := j ⊗ₖ k
  let pair := j ⊗ₖ j
  let head := ordinaryHeadPairEquiv Colour
  let two := finTwoArrowEquiv Colour
  let A := triple * T * tripleᴴ
  have tripleCut : triple.submatrix head id = orderedProductChart J K := by
    have kCut : k.submatrix two id = K := by
      ext a z
      exact congrArg (fun x => K x z) (two.symm_apply_apply a)
    exact (tripleChart_read J k).trans (congrArg (orderedProductChart J) kCut)
  have pairCut : pair.submatrix two id = orderedProductChart J J := pairChart_read J
  have kIso : kᴴ * k = 1 := by
    unfold k
    rw [Matrix.conjTranspose_submatrix]
    change Kᴴ.submatrix (Equiv.refl Z) (finTwoArrowEquiv Colour).symm *
      K.submatrix (finTwoArrowEquiv Colour).symm (Equiv.refl Z) = _
    rw [Matrix.submatrix_mul_equiv,iso,Matrix.submatrix_one_equiv]
  have aRead : A.submatrix head head = orderedProductChart J K * T * (orderedProductChart J K)ᴴ :=
    (reindex_sandwich triple T head).trans (congrArg (fun V => V * T * Vᴴ) tripleCut)
  have aMate : (A.submatrix head head)ᴴ =
      orderedProductChart J K * Tᴴ * (orderedProductChart J K)ᴴ := by
    rw [aRead,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  let L := R.neutralOrderedLibrary side
  let F : PlacedRectangular L emb (A.submatrix head head) :=
    ⟨G.table,G.neutralOrdered_actual,emb s,(map_ne_zero emb).mpr sLive,
      gRead.trans (congrArg (emb s • ·) aRead.symm)⟩
  let Fstar : PlacedRectangular L emb (A.submatrix head head)ᴴ :=
    ⟨H.table,H.neutralOrdered_actual,emb t,(map_ne_zero emb).mpr tLive,
      hRead.trans (congrArg (emb t • ·) aMate.symm)⟩
  let Q := PlacedRectangular.leftHostChannelOfAdjoint A F Fstar
  have scale : Q.scale = emb s * emb t * (Fintype.card (Colour × Colour) : ℂ) := rfl
  have normalized := congrArg
    (fun M : Matrix (Colour × Colour) (Colour × Colour) ℂ => M.submatrix two two)
    (unitaryHostChannel_supported j k (fun _ _ => real _ _) kIso T)
  change (Fintype.card (Colour × Colour) : ℂ) • (unitaryHostChannel A).submatrix two two =
    (Fintype.card Z : ℂ) • (pair * unitaryHostChannel T * pairᴴ).submatrix two two at normalized
  rw [reindex_sandwich pair (unitaryHostChannel T) two,pairCut] at normalized
  obtain ⟨W,wRead⟩ := R.exists_neutralMarkedRectangular Q.actual
  let _ : CharZero P.field.K := P.field.charZero
  refine ⟨W,s * t * (Fintype.card Z : P.field.K),
    mul_ne_zero (mul_ne_zero sLive tLive) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),?_⟩
  first | rw [wRead,Q.read,scale,← smul_smul,normalized,smul_smul,map_mul,map_mul,map_natCast] | (rw [wRead, Q.read, scale]; dsimp only; rw [← smul_smul, normalized, smul_smul, map_mul, map_mul, map_natCast])

/-- Reflect three consecutive copies of one native site,
preserving the original exact multiplier. -/
theorem currentCodeMapBank_mirrorThree [Fintype I] (side : Bool)
    (J : Matrix (Fin 1 → Colour) I ℂ)
    {T : Matrix (I × (I × I)) (I × (I × I)) ℂ}
    (actual : T ∈ R.currentCodeMapBank (fun _ : Fin 3 => side) (fun _ : Fin 3 => side)
      0 0 (orderedProductChart J (orderedProductChart J J))
      (orderedProductChart J (orderedProductChart J J))) :
    T.submatrix (ordinaryReverseThree I) (ordinaryReverseThree I) ∈
      R.currentCodeMapBank (fun _ : Fin 3 => side) (fun _ : Fin 3 => side)
        0 0 (orderedProductChart J (orderedProductChart J J))
        (orderedProductChart J (orderedProductChart J J)) := by
  obtain ⟨G,s,live,read⟩ := actual
  let V := singleChart J ⊗ₖ (singleChart J ⊗ₖ singleChart J)
  let head := ordinaryHeadPairEquiv Colour
  let v := ordinaryReverseThree Colour
  let w := ordinaryReverseThree I
  let U := orderedProductChart J (orderedProductChart J J)
  have physicalCut : V.submatrix head id = U :=
    (tripleChart_read J (singleChart J ⊗ₖ singleChart J)).trans
      (congrArg (orderedProductChart J) (pairChart_read J))
  have mirror : V.submatrix v w = V := by
    ext ⟨a,b,c⟩ ⟨x,y,z⟩
    change singleChart J c z * (singleChart J b y * singleChart J a x) =
      singleChart J a x * (singleChart J b y * singleChart J c z)
    ring
  let A := V * T * Vᴴ
  have aRead : A.submatrix head head = U * T * Uᴴ :=
    (reindex_sandwich V T head).trans (congrArg (fun B => B * T * Bᴴ) physicalCut)
  let L := R.neutralOrderedLibrary side
  let F : PlacedRectangular L emb (A.submatrix head head) :=
    ⟨G.table,G.neutralOrdered_actual,emb s,(map_ne_zero emb).mpr live,
      read.trans (congrArg (emb s • ·) aRead.symm)⟩
  have reversed : A.submatrix v v = V * T.submatrix w w * Vᴴ := by
    calc
      _ = V.submatrix v w * T.submatrix w w * (V.submatrix v w)ᴴ := by
        rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      _ = _ := by rw [mirror]
  let F' := PlacedRectangular.mirrorThree F
  obtain ⟨H,readH⟩ := R.exists_neutralMarkedRectangular F'.actual
  refine ⟨H,s,live,?_⟩
  rw [readH,F'.read]
  change emb s • (A.submatrix v v).submatrix head head = _
  rw [reversed,reindex_sandwich V (T.submatrix w w) head,physicalCut]

end SymPlGH.TwoSorted.ResiduePalette
