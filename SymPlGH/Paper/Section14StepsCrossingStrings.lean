module

public import SymPlGH.Paper.Section14StepsCarriedThrough
public import SymPlGH.Paper.Section14StepsBothLegs
public import SymPlGH.Paper.Section14StepsWireSystem
public import SymPlGH.Core.OpenReferenceCarrierWord
public import SymPlGH.Core.OpenReferenceTypedNaturality
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# A crossing commutes with the passages of the labels: strings and duals (Lemma 14.42)

Let a label wire `𝔻` (labels `Λ`) and the colour wire `B` (labels `ι`) pass a wire `X` by `f` and `g`, and let
`S, T` be passages of `𝔻` through `B`. The relation (14.ybfactor) with the colour wire in the place of the second
wire of the family is `F_{B𝔻} (S ⊗ 1) = (1 ⊗ T) F_{𝔻B}` (`TypedReferenceNatural` of the successive passages):
`𝔻` read under `S` on the one side of `X` is `𝔻` read under `T` on the other.

* `trn_string` (**a string, by composition**): if the relation holds for `X₁` from `S` to `T` and for `X₂` from
  `T` to `U`, it holds for the string `X₁ X₂` from `S` to `U`, both passages of the string being the composites
  (`StepsBothLegs.stringPass`, the passage of `X₁` first).
* `trn_dual` (**a dual, Lemma 13.10**): for the dual wire, whose passages have the transposed arrays (`transposedPass`),
  the relation holds from `T` to `S`.

A wire with these passages is bundled as `CrossingWire`: its carrier, the passages `gL`, `gR` of the two colours
and a set `runs` of triples `(c, d, f)`, `f` a passage of `𝔻` through the wire, `𝔻` being read under `c` on the
one side and under `d` on the other. `CrossingWire.Crosses c'` says that (14.ybfactor) holds for the left colour
from `c` to `d` and for the right colour from `c'` to `c'`, for every triple. It is kept by strings and duals
(`holds_string`, `holds_dual`), hence by every wire built from factors (`WireExpr`, `holds_eval`). The colour
passages of a built wire are those of the wire type `WireType.join`, `WireType.dual` (`toWireType_string`,
`toWireType_dual`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsCrossingStrings

open Matrix SymPlGH.CopyPartition SymPlGH.Paper.CarriedPassage SymPlGH.Paper.StepsBothLegs
open scoped Matrix Kronecker

section Algebra

variable {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- **The passage through the dual wire**: the transposed arrays, `(f^∨)_{a'a} = (f_{aa'})ᵀ`. -/
def transposedPass {K : Type} (f : Matrix (X × K) (K × X) ℂ) : Matrix (X × K) (K × X) ℂ :=
  Matrix.of fun p q => f (q.2, q.1) (p.2, p.1)

theorem passageBlock_transposedPass {K : Type} (f : Matrix (X × K) (K × X) ℂ) (a' a : K) :
    passageBlock (transposedPass f) a' a = (passageBlock f a a')ᵀ := by
  ext y z; rfl

/-- The array of a wire type as a passage matrix, `passageBlock (ofArray L) z x = L z x`. -/
def ofArray {K : Type} (L : K → K → Matrix X X ℂ) : Matrix (X × K) (K × X) ℂ :=
  fun p q => L p.2 q.1 p.1 q.2

theorem passageBlock_ofArray {K : Type} (L : K → K → Matrix X X ℂ) (z x : K) :
    passageBlock (ofArray L) z x = L z x := rfl

theorem star_of_herm {K : Type} {f : Matrix (X × K) (K × X) ℂ} (hf : ∀ a a', (passageBlock f a a').IsHermitian)
    (a a' : K) (i j : X) : star (f (i, a) (a', j)) = f (j, a) (a', i) := by
  have h := congrFun (congrFun (hf a a').eq j) i
  rw [conjTranspose_apply] at h
  exact h

/-- **The successive passages through the dual wire are the conjugates of those through the wire.** -/
theorem scp_dual_apply {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    (hf : ∀ a a', (passageBlock f a a').IsHermitian) (hg : ∀ b b', (passageBlock g b b').IsHermitian)
    (x' : X) (a' : A) (b' : B) (a₁ : A) (b₁ : B) (x : X) :
    successiveCablePassage (transposedPass f) (transposedPass g) (x', (a', b')) ((a₁, b₁), x) =
      star (successiveCablePassage f g (x', (a₁, b₁)) ((a', b'), x)) := by
  simp only [successiveCablePassage, passageBlock, Matrix.mul_apply, transposedPass, Matrix.of_apply, star_sum,
    star_mul']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_of_herm hf, star_of_herm hg]

theorem mul_kron_one_entry_crossing {I J K : Type} [Fintype J] (M : Matrix I (J × X) ℂ) (N : Matrix J K ℂ) (i : I) (k : K)
    (x : X) : (M * (N ⊗ₖ (1 : Matrix X X ℂ))) i (k, x) = ∑ j, M i (j, x) * N j k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

theorem one_kron_mul_entry_crossing {I J K : Type} [Fintype J] (N : Matrix I J ℂ) (M : Matrix (X × J) K ℂ) (x : X) (i : I)
    (k : K) : (((1 : Matrix X X ℂ) ⊗ₖ N) * M) (x, i) k = ∑ j, N i j * M (x, j) k := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun y _ hy => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy])
    (by simp)]
  simp

/-- **The relation for the dual wire (Lemma 13.10, with the renaming).** If `F_{B𝔻} (S ⊗ 1) = (1 ⊗ T) F_{𝔻B}`
for passages `f`, `g` through `X` with Hermitian entries and unitary `S`, `T`, then for the dual wire, with the
transposed arrays, `F^∨_{B𝔻} (T ⊗ 1) = (1 ⊗ S) F^∨_{𝔻B}`. -/
theorem trn_dual {f : Matrix (X × A) (A × X) ℂ} {g : Matrix (X × B) (B × X) ℂ}
    (hf : ∀ a a', (passageBlock f a a').IsHermitian) (hg : ∀ b b', (passageBlock g b b').IsHermitian)
    {S T : Matrix (B × A) (A × B) ℂ} (hS : S * Sᴴ = 1) (hT : Tᴴ * T = 1)
    (h : TypedReferenceNatural (successiveCablePassage f g) (successiveCablePassage g f) S T) :
    TypedReferenceNatural (successiveCablePassage (transposedPass f) (transposedPass g))
      (successiveCablePassage (transposedPass g) (transposedPass f)) T S := by
  unfold TypedReferenceNatural at h ⊢
  have inv : ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f = successiveCablePassage f g * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
    calc ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f
        = ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * successiveCablePassage g f * ((S ⊗ₖ (1 : Matrix X X ℂ)) * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ))) := by
          rw [← mul_kronecker_mul, hS, Matrix.mul_one, one_kronecker_one, Matrix.mul_one]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * (successiveCablePassage g f * (S ⊗ₖ (1 : Matrix X X ℂ))) * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = ((1 : Matrix X X ℂ) ⊗ₖ Tᴴ) * (((1 : Matrix X X ℂ) ⊗ₖ T) * successiveCablePassage f g) * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [h]
      _ = successiveCablePassage f g * (Sᴴ ⊗ₖ (1 : Matrix X X ℂ)) := by
          rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hT, one_kronecker_one, Matrix.one_mul]
  ext ⟨x', b', a'⟩ ⟨⟨a, b⟩, x⟩
  have e := congrFun (congrFun inv (x', (a, b))) ((b', a'), x)
  rw [one_kron_mul_entry_crossing, mul_kron_one_entry_crossing] at e
  rw [mul_kron_one_entry_crossing, one_kron_mul_entry_crossing]
  have lhs : ∑ j : B × A, successiveCablePassage (transposedPass g) (transposedPass f) (x', (b', a')) (j, x) * T j (a, b) =
      star (∑ j : B × A, Tᴴ (a, b) j * successiveCablePassage g f (x', j) ((b', a'), x)) := by
    simp only [star_sum, star_mul', conjTranspose_apply, star_star]
    refine Finset.sum_congr rfl fun ⟨b₁, a₁⟩ _ => ?_
    rw [scp_dual_apply hg hf, mul_comm]
  have rhs : ∑ j : A × B, S (b', a') j * successiveCablePassage (transposedPass f) (transposedPass g) (x', j) ((a, b), x) =
      star (∑ j : A × B, successiveCablePassage f g (x', (a, b)) (j, x) * Sᴴ j (b', a')) := by
    simp only [star_sum, star_mul', conjTranspose_apply, star_star]
    refine Finset.sum_congr rfl fun ⟨a₁, b₁⟩ _ => ?_
    rw [scp_dual_apply hf hg, mul_comm]
  rw [lhs, rhs, e]

/-- The successive passages through a string are the word of the successive passages through its wires. -/
theorem scp_stringPass {f₁ : Matrix (X × A) (A × X) ℂ} {g₁ : Matrix (X × B) (B × X) ℂ}
    {f₂ : Matrix (Y × A) (A × Y) ℂ} {g₂ : Matrix (Y × B) (B × Y) ℂ} :
    successiveCablePassage (stringPass f₁ f₂) (stringPass g₁ g₂) =
      referenceCarrierWordPass (successiveCablePassage f₁ g₁) (successiveCablePassage f₂ g₂) := by
  rw [referenceCarrierWordPass_eq]
  ext ⟨⟨x₁, y₁⟩, a', b'⟩ ⟨⟨a, b⟩, x₀, y₀⟩
  rw [successiveCarrierPassage_apply]
  simp only [successiveCablePassage, stringPass, passageBlock, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, k]; rw [Finset.sum_comm]
  conv_rhs => enter [2, k, 2, i₂]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i₂]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

/-- **The relation for a string, by composition.** If (14.ybfactor) holds for `X₁` from `S` to `T` and for `X₂`
from `T` to `U`, then it holds for the string `X₁ X₂` from `S` to `U`. -/
theorem trn_string {f₁ : Matrix (X × A) (A × X) ℂ} {g₁ : Matrix (X × B) (B × X) ℂ}
    {f₂ : Matrix (Y × A) (A × Y) ℂ} {g₂ : Matrix (Y × B) (B × Y) ℂ} {S T U : Matrix (B × A) (A × B) ℂ}
    (h₁ : TypedReferenceNatural (successiveCablePassage f₁ g₁) (successiveCablePassage g₁ f₁) S T)
    (h₂ : TypedReferenceNatural (successiveCablePassage f₂ g₂) (successiveCablePassage g₂ f₂) T U) :
    TypedReferenceNatural (successiveCablePassage (stringPass f₁ f₂) (stringPass g₁ g₂))
      (successiveCablePassage (stringPass g₁ g₂) (stringPass f₁ f₂)) S U := by
  rw [scp_stringPass, scp_stringPass]
  exact TypedReferenceNatural.pair h₁ h₂

theorem herm_stringPass {K : Type} [Fintype K] [DecidableEq K] {f₁ : Matrix (X × K) (K × X) ℂ} {f₂ : Matrix (Y × K) (K × Y) ℂ}
    (h₁ : ∀ a a', (passageBlock f₁ a a').IsHermitian) (h₂ : ∀ a a', (passageBlock f₂ a a').IsHermitian)
    (a a' : K) : (passageBlock (stringPass f₁ f₂) a a').IsHermitian := by
  rw [passageBlock_stringPass]
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_kronecker, (h₁ k a').eq, (h₂ a k).eq]

theorem herm_transposedPass {K : Type} {f : Matrix (X × K) (K × X) ℂ} (h : ∀ a a', (passageBlock f a a').IsHermitian)
    (a a' : K) : (passageBlock (transposedPass f) a a').IsHermitian := by
  rw [passageBlock_transposedPass]
  exact (h a' a).transpose

end Algebra

section Wires

variable (ι Λ : Type) [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- **A wire with its crossings**: a carrier `X`, the passages `gL`, `gR` of the left and the right colour, and the
triples `(c, d, f)`: `𝔻` read under `c` passes `X` by `f` and is read under `d` on the other side. -/
structure CrossingWire where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]
  gL : Matrix (X × ι) (ι × X) ℂ
  gR : Matrix (X × ι) (ι × X) ℂ
  runs : Set (Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (X × Λ) (Λ × X) ℂ)

attribute [instance] CrossingWire.fin CrossingWire.dec

variable {ι Λ}

namespace CrossingWire

/-- **(14.ybfactor) for every crossing of the wire**: the colour passages have Hermitian entries; for every
triple `(c, d, f)`, `f` has Hermitian entries, `c` and `d` are passages between label wires, and
`F_{B𝔻} (c ⊗ 1) = (1 ⊗ d) F_{𝔻B}` for the left colour, `F_{B𝔻} (c' ⊗ 1) = (1 ⊗ c') F_{𝔻B}` for the right colour. -/
def Crosses (c' : Matrix (ι × Λ) (Λ × ι) ℂ) (K : CrossingWire ι Λ) : Prop :=
  (∀ a a', (passageBlock K.gL a a').IsHermitian) ∧ (∀ a a', (passageBlock K.gR a a').IsHermitian) ∧
    ∀ t ∈ K.runs, (∀ a a', (passageBlock t.2.2 a a').IsHermitian) ∧ IsLabelPassage t.1 ∧ IsLabelPassage t.2.1 ∧
      TypedReferenceNatural (successiveCablePassage t.2.2 K.gL) (successiveCablePassage K.gL t.2.2) t.1 t.2.1 ∧
      TypedReferenceNatural (successiveCablePassage t.2.2 K.gR) (successiveCablePassage K.gR t.2.2) c' c'

/-- **The dual wire**: the transposed arrays; `𝔻` read under `d` on the one side is read under `c` on the other. -/
def dualCrossing (K : CrossingWire ι Λ) : CrossingWire ι Λ where
  X := K.X
  gL := transposedPass K.gL
  gR := transposedPass K.gR
  runs := {t | ∃ c d f, (c, d, f) ∈ K.runs ∧ t = (d, c, transposedPass f)}

/-- **The string of two wires**: the composite passages, `𝔻` read under `d` between the two wires. -/
def stringCrossing (K₁ K₂ : CrossingWire ι Λ) : CrossingWire ι Λ where
  X := K₁.X × K₂.X
  gL := stringPass K₁.gL K₂.gL
  gR := stringPass K₁.gR K₂.gR
  runs := {t | ∃ c d e f₁ f₂, (c, d, f₁) ∈ K₁.runs ∧ (d, e, f₂) ∈ K₂.runs ∧ t = (c, e, stringPass f₁ f₂)}

/-- The wire type of the wire: its carrier with the arrays of the two colours. -/
def toWireType (K : CrossingWire ι Λ) : StepsWireSystem.WireType ι where
  X := K.X
  L := passageBlock K.gL
  R := passageBlock K.gR

theorem toWireType_string (K₁ K₂ : CrossingWire ι Λ) :
    (stringCrossing K₁ K₂).toWireType = StepsWireSystem.WireType.join K₁.toWireType K₂.toWireType := rfl

theorem toWireType_dual (K : CrossingWire ι Λ) :
    (dualCrossing K).toWireType = StepsWireSystem.WireType.dual K.toWireType := rfl

variable {c' : Matrix (ι × Λ) (Λ × ι) ℂ}

/-- **The relation is kept by duals.** -/
theorem holds_dual (hc' : IsLabelPassage c') {K : CrossingWire ι Λ} (h : K.Crosses c') : K.dualCrossing.Crosses c' := by
  obtain ⟨hL, hR, hr⟩ := h
  refine ⟨herm_transposedPass hL, herm_transposedPass hR, ?_⟩
  rintro t ⟨c, d, f, mem, rfl⟩
  obtain ⟨hf, hc, hd, tL, tR⟩ := hr _ mem
  dsimp only at hf hc hd tL tR ⊢
  exact ⟨herm_transposedPass hf, hd, hc, trn_dual hf hL hc.coiso hd.iso tL, trn_dual hf hR hc'.coiso hc'.iso tR⟩

/-- **The relation is kept by strings.** -/
theorem holds_string {K₁ K₂ : CrossingWire ι Λ} (h₁ : K₁.Crosses c') (h₂ : K₂.Crosses c') :
    (K₁.stringCrossing K₂).Crosses c' := by
  obtain ⟨hL₁, hR₁, hr₁⟩ := h₁
  obtain ⟨hL₂, hR₂, hr₂⟩ := h₂
  refine ⟨herm_stringPass hL₁ hL₂, herm_stringPass hR₁ hR₂, ?_⟩
  rintro t ⟨c, d, e, f₁, f₂, m₁, m₂, rfl⟩
  obtain ⟨hf₁, hc, -, tL₁, tR₁⟩ := hr₁ _ m₁
  obtain ⟨hf₂, -, he, tL₂, tR₂⟩ := hr₂ _ m₂
  dsimp only at hf₁ hc tL₁ tR₁ hf₂ he tL₂ tR₂ ⊢
  exact ⟨herm_stringPass hf₁ hf₂, hc, he, trn_string tL₁ tL₂, trn_string tR₁ tR₂⟩

/-- The wire with a smaller set of crossings. -/
def withRuns (K : CrossingWire ι Λ)
    (runs : Set (Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (K.X × Λ) (Λ × K.X) ℂ)) :
    CrossingWire ι Λ where
  X := K.X
  gL := K.gL
  gR := K.gR
  runs := runs

theorem holds_withRuns {K : CrossingWire ι Λ} (h : K.Crosses c')
    {runs : Set (Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (ι × Λ) (Λ × ι) ℂ × Matrix (K.X × Λ) (Λ × K.X) ℂ)}
    (sub : runs ⊆ K.runs) : (K.withRuns runs).Crosses c' :=
  ⟨h.1, h.2.1, fun t ht => h.2.2 t (sub ht)⟩

end CrossingWire

/-- **Wires built from factors**: a factor, the dual of a wire, or a string of two wires. -/
inductive WireExpr (κ : Type*) where
  | factor : κ → WireExpr κ
  | dual : WireExpr κ → WireExpr κ
  | string : WireExpr κ → WireExpr κ → WireExpr κ

/-- The wire built from the factors `F`. -/
def WireExpr.eval {κ : Type*} (F : κ → CrossingWire ι Λ) : WireExpr κ → CrossingWire ι Λ
  | .factor k => F k
  | .dual e => (e.eval F).dualCrossing
  | .string e₁ e₂ => (e₁.eval F).stringCrossing (e₂.eval F)

/-- The wire of a list of factors and duals of factors (`true` for the dual), as in a wire system. -/
def WireExpr.ofList {κ : Type*} : List (κ × Bool) → Option (WireExpr κ)
  | [] => none
  | [p] => some (if p.2 then .dual (.factor p.1) else .factor p.1)
  | p :: q :: ps => (WireExpr.ofList (q :: ps)).map
      fun e => .string (if p.2 then .dual (.factor p.1) else .factor p.1) e

/-- **Every wire built from factors for which the relation holds satisfies it.** -/
theorem holds_eval {κ : Type*} {c' : Matrix (ι × Λ) (Λ × ι) ℂ} (hc' : IsLabelPassage c')
    {F : κ → CrossingWire ι Λ} (hF : ∀ k, (F k).Crosses c') : ∀ e : WireExpr κ, (e.eval F).Crosses c'
  | .factor k => hF k
  | .dual e => CrossingWire.holds_dual hc' (holds_eval hc' hF e)
  | .string e₁ e₂ => CrossingWire.holds_string (holds_eval hc' hF e₁) (holds_eval hc' hF e₂)

end Wires

end SymPlGH.Paper.StepsCrossingStrings
