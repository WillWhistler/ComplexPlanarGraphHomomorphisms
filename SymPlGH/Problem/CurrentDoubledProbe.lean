module

public import SymPlGH.Problem.CurrentCodeMapBankAssociator
public import SymPlGH.Problem.Marked.MarkedSuccessiveProbeRead
public import SymPlGH.Core.Checkerboard.CheckerboardReverseEndAction

/-!
# The doubled passage on opposite marked rails

The dual turn transposes the actual table on the reversed cuts.
On a one-site probe the real coordinate chart is self-dual. Its
other rail uses the conjugate carrier chart and the opposite current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Matrix Classical

/-- Coordinate conjugation preserves an occupied isometric chart. -/
theorem conjugateChart_isometry {A X : Type} [Fintype A] [DecidableEq X]
    (H : Matrix A X ℂ) (iso : Hᴴ * H = 1) : (H.map star)ᴴ * H.map star = 1 := by
  have mate : (H.map star)ᴴ = Hᵀ := by
    ext i j
    exact star_star (H j i)
  rw [mate]
  simpa only [Matrix.transpose_mul,Matrix.conjTranspose_transpose,Matrix.transpose_one] using
    congrArg Matrix.transpose iso

end SymPlGH.CopyPartition

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical Kronecker

variable {l r a b : ℕ} {P : Presentation l r}
  (R : ResiduePalette P)
  {X Y : Type} [Fintype X] [Fintype Y]

local notation "read" => P.field.complexEmbedding
local notation "Colour" => Fin l ⊕ Fin r
local notation "Current" => R.PortCurrent

/-- The table of the turned operator is the transpose in the
conjugate chart, with the same original field multiplier. -/
theorem currentCodeMapBank_dualTranspose
    {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → Current} {q : Fin b → Current}
    {A : Matrix (Fin a → Colour) X ℂ} {B : Matrix (Fin b → Colour) Y ℂ}
    {M : Matrix Y X ℂ} (actual : M ∈ R.currentCodeMapBank u v p q A B) :
    Mᵀ ∈ R.currentCodeMapBank (v ∘ Fin.rev) (u ∘ Fin.rev)
      (fun i => -q i.rev) (fun i => -p i.rev) (reverseDualProbeChart B) (reverseDualProbeChart A) := by
  obtain ⟨G,s,live,table⟩ := actual
  refine ⟨G.dualTranspose,s,live,?_⟩
  let revPins (n : ℕ) (pins : Fin n → Colour) := pins ∘ Fin.rev
  have twice (n : ℕ) (pins : Fin n → Colour) : revPins n (revPins n pins) = pins := by
    funext i
    simp only [revPins,Function.comp_apply,Fin.rev_rev]
  have turned : G.dualTranspose.table.map read =
      ((G.table.map read)ᵀ).submatrix (revPins a) (revPins b) := by
    ext x y
    have h := G.table_dualTranspose (revPins a x) (revPins b y)
    change read (G.dualTranspose.table x y) = read (G.table (revPins b y) (revPins a x))
    change G.dualTranspose.table (revPins a (revPins a x)) (revPins b (revPins b y)) = _ at h
    rw [twice,twice] at h
    rw [h]
  have dualA : (A.map star).submatrix (revPins a) id = reverseDualProbeChart A := rfl
  have dualB : (Bᵀ).submatrix id (revPins b) = (reverseDualProbeChart B)ᴴ := by
    ext i pins
    change B (revPins b pins) i = star (star (B (revPins b pins) i))
    rw [star_star]
  have comparison : (A.map star * (Mᵀ * Bᵀ)).submatrix (revPins a) (revPins b) =
      reverseDualProbeChart A * Mᵀ * (reverseDualProbeChart B)ᴴ := by
    rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl X) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl Y) _]
    change (A.map star).submatrix (revPins a) id * (Mᵀ.submatrix id id * Bᵀ.submatrix id (revPins b)) = _
    rw [dualA,dualB,Matrix.submatrix_id_id,Matrix.mul_assoc]
  rw [turned,table,Matrix.transpose_smul,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.conjTranspose_transpose]
  exact congrArg (fun T : Matrix (Fin a → Colour) (Fin b → Colour) ℂ => read s • T) comparison

omit [Fintype X] in
private theorem oneSite_dualChart (A : Matrix (Fin 1 → Colour) X ℂ) :
    reverseDualProbeChart A = A.map star := by
  ext pins i
  change star (A (pins ∘ Fin.rev) i) = star (A pins i)
  have same : pins ∘ Fin.rev = pins := by
    funext k
    fin_cases k
    rfl
  rw [same]

omit [Fintype X] [Fintype Y] in
private theorem oneSite_dualPairChart
    (A : Matrix (Fin 1 → Colour) X ℂ) (B : Matrix (Fin 1 → Colour) Y ℂ) :
    (reverseDualProbeChart (orderedProductChart A B)).submatrix id (Equiv.prodComm Y X) =
      orderedProductChart (B.map star) (A.map star) := by
  ext pins ⟨i,j⟩
  obtain ⟨⟨p,q⟩,rfl⟩ := (Fin.appendEquiv 1 1).surjective pins
  have reverse : Fin.append p q ∘ Fin.rev = Fin.append q p := by
    funext k
    fin_cases k <;> rfl
  change star (orderedProductChart A B (Fin.append p q ∘ Fin.rev) (j,i)) =
    orderedProductChart (B.map star) (A.map star) (Fin.append p q) (i,j)
  rw [reverse]
  have entry {I J : Type} (S : Matrix (Fin 1 → Colour) I ℂ) (T : Matrix (Fin 1 → Colour) J ℂ)
      (x y : Fin 1 → Colour) (s : I) (t : J) :
      orderedProductChart S T (Fin.append x y) (s,t) = S x s * T y t := by
    change ((S ⊗ₖ T).submatrix (Fin.appendEquiv 1 1).symm id) (Fin.appendEquiv 1 1 (x,y)) (s,t) = _
    rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.kronecker_apply]
    rfl
  rw [entry,entry,star_mul]
  simp only [Matrix.map_apply,mul_comm]

variable {p x : Fin 1 → Bool}
  {J : Matrix (Fin 1 → Fin l ⊕ Fin r) Y ℂ} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) X ℂ}
  {xCur : Fin 1 → R.PortCurrent}

local notation "zeroCur" => (0 : Fin 1 → R.PortCurrent)
local notation "Id[" T "]" => (1 : Matrix T T ℂ)

/-- The second rail is the literal dual turn of the original
charged passage through the same real probe. -/
theorem currentCodeMapBank_oppositeOneSiteProbe {B : Matrix (X×Y) (Y×X) ℂ}
    (probeReal : J.map star = J)
    (actual : B ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append zeroCur xCur) (Fin.append xCur zeroCur) (orderedProductChart J H) (orderedProductChart H J)) :
    oppositeProbePassage B ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append zeroCur (-xCur)) (Fin.append (-xCur) zeroCur)
      (orderedProductChart J (H.map star)) (orderedProductChart (H.map star) J) := by
  have dual := R.currentCodeMapBank_dualTranspose actual
  exact R.currentCodeMapBank_recastCuts dual rfl rfl (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)
    (by
      funext i
      fin_cases i
      · change -(0 : Current) = 0
        exact neg_zero
      · rfl)
    (by
      funext i
      fin_cases i
      · rfl
      · change -(0 : Current) = 0
        exact neg_zero)
    (Equiv.prodComm Y X) (Equiv.prodComm X Y)
    (by
      change (reverseDualProbeChart (orderedProductChart H J)).submatrix id (Equiv.prodComm Y X) = _
      rw [oneSite_dualPairChart,probeReal])
    (by
      change (reverseDualProbeChart (orderedProductChart J H)).submatrix id (Equiv.prodComm X Y) = _
      rw [oneSite_dualPairChart,probeReal])

/-- The occupied identity of the second rail comes from the
same physical projector at the reversed current. -/
theorem currentCodeMapBank_oneSiteDualWire [DecidableEq X]
    (wire : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H) :
    Id[X] ∈ R.currentCodeMapBank x x (-xCur) (-xCur) (H.map star) (H.map star) := by
  have dual := R.currentCodeMapBank_dualTranspose wire
  have order : (x ∘ Fin.rev) ∘ Fin.cast rfl = x := by
    funext i
    fin_cases i
    rfl
  have current : (fun i => -xCur i.rev) ∘ Fin.cast rfl = -xCur := by
    funext i
    fin_cases i
    rfl
  have chart : (reverseDualProbeChart H).submatrix (fun pins => pins ∘ Fin.cast rfl) (Equiv.refl X) =
      H.map star := oneSite_dualChart H
  have actual := R.currentCodeMapBank_recastCuts dual rfl rfl order order current current
    (Equiv.refl X) (Equiv.refl X) chart chart
  rw [Matrix.transpose_one] at actual
  exact actual

variable [DecidableEq X] [DecidableEq Y]

local notation "host" => Fin.append x x
local notation "hostCur" => Fin.append xCur (-xCur)
local notation "hostChart" => orderedProductChart H (H.map star)

/-- Both physical host sites are kept when cabling the same
one-site probe passage. Their currents are opposite and their
occupied projectors are the original one and its dual. -/
theorem currentCodeMapBank_doubledOneSiteProbe (hi : Hᴴ * H = 1) (ji : Jᴴ * J = 1)
    {B : Matrix (X×Y) (Y×X) ℂ} (probeReal : J.map star = J)
    (actual : B ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append zeroCur xCur) (Fin.append xCur zeroCur) (orderedProductChart J H) (orderedProductChart H J))
    (wire : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H) :
    mixedProbePassage B B ∈ R.currentCodeMapBank (Fin.append p host) (Fin.append host p)
      (Fin.append zeroCur hostCur) (Fin.append hostCur zeroCur)
      (orderedProductChart J hostChart) (orderedProductChart hostChart J) := by
  have opposite := R.currentCodeMapBank_oppositeOneSiteProbe probeReal actual
  have dualWire := R.currentCodeMapBank_oneSiteDualWire wire
  have first := R.currentCodeMapBank_assocOutputRight
    (R.currentCodeMapBank_assocInputRight (R.currentCodeMapBank_parallel actual dualWire))
  have second := R.currentCodeMapBank_assocOutputLeft (R.currentCodeMapBank_parallel wire opposite)
  have seam := orderedProductChart_isometry H _ hi
    (orderedProductChart_isometry J _ ji (conjugateChart_isometry H hi))
  rw [mixedProbePassage_eq_successive]
  exact R.currentCodeMapBank_series (by convert seam) first second

/-- The ordered endomorphism cable crosses the dual host first.
Each occupied wire is the original marked projector or its dual. -/
theorem currentCodeMapBank_reverseEndOneSiteProbe (hi : Hᴴ * H = 1) (ji : Jᴴ * J = 1)
    {B : Matrix (X×Y) (Y×X) ℂ} (probeReal : J.map star = J)
    (actual : B ∈ R.currentCodeMapBank (Fin.append p x) (Fin.append x p)
      (Fin.append zeroCur xCur) (Fin.append xCur zeroCur) (orderedProductChart J H) (orderedProductChart H J))
    (wire : Id[X] ∈ R.currentCodeMapBank x x xCur xCur H H) :
    let endChart := orderedProductChart (H.map star) H
    let endCurrent := Fin.append (-xCur) xCur
    reverseEndPassage B ∈ R.currentCodeMapBank (Fin.append p host) (Fin.append host p)
      (Fin.append zeroCur endCurrent) (Fin.append endCurrent zeroCur)
      (orderedProductChart J endChart) (orderedProductChart endChart J) := by
  have mate := R.currentCodeMapBank_oppositeOneSiteProbe probeReal actual
  have dualWire := R.currentCodeMapBank_oneSiteDualWire wire
  have pair := R.currentCodeMapBank_doubledOneSiteProbe (conjugateChart_isometry H hi) ji probeReal mate dualWire
  have chart : (H.map star).map star = H := by
    ext a b
    exact star_star (H a b)
  have agree : oppositeProbePassage B = checkerboardMatePassage B := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  rw [reverseEndPassage_eq_mixed]
  simpa only [agree,neg_neg,chart] using pair

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.TwoSorted.FramedProductData

@[inherit_doc ResiduePalette.currentCodeMapBank_dualTranspose]
abbrev currentCodeMapBank_dualTranspose
    {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {X Y : Type} [Fintype X] [Fintype Y] :=
  @ResiduePalette.currentCodeMapBank_dualTranspose l r a b D.presentation D.residuePalette X Y _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_oppositeOneSiteProbe]
abbrev currentCodeMapBank_oppositeOneSiteProbe
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {X Y : Type} [Fintype X] [Fintype Y] :=
  @ResiduePalette.currentCodeMapBank_oppositeOneSiteProbe l r D.presentation D.residuePalette X Y _ _

@[inherit_doc ResiduePalette.currentCodeMapBank_oneSiteDualWire]
abbrev currentCodeMapBank_oneSiteDualWire
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {X : Type} [Fintype X] :=
  @ResiduePalette.currentCodeMapBank_oneSiteDualWire l r D.presentation D.residuePalette X _

@[inherit_doc ResiduePalette.currentCodeMapBank_doubledOneSiteProbe]
abbrev currentCodeMapBank_doubledOneSiteProbe
    {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)
    {X Y : Type} [Fintype X] [Fintype Y] :=
  @ResiduePalette.currentCodeMapBank_doubledOneSiteProbe l r D.presentation D.residuePalette X Y _ _

end SymPlGH.TwoSorted.FramedProductData
