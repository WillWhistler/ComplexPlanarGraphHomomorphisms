module

public import SymPlGH.Problem.Original.OriginalProportionalUniformity
public import SymPlGH.Problem.Paid.PaidNormalizedOriginalGram
public import SymPlGH.Problem.NormalizedProportionalQuotient
public import SymPlGH.Problem.Paid.PaidCoefficientLabel
public import SymPlGH.Problem.Paid.PaidReturnSeries
public import SymPlGH.Statement.QbarNormPhase

/-!
# Paid weighted caps for a zero-free Gram

One normalized Gram modulus edge followed by one original
squared-modulus edge gives the weighted cap. The cap is
invariant across proportional rows even with unequal norms.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.TypedPendant
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexNorm qbarComplexNorm_embed)
open scoped Classical Matrix

/-- The real kernel after undoing the weighted row gauge. -/
def weightedNormalizedGramKernel {X Y : Type} [Fintype Y] (A : Matrix X Y ℂ) : Matrix X X ℝ :=
  fun x y => ‖unitNormalizedRowGram A x y‖ * rowSquaredNorm A y

set_option backward.isDefEq.respectTransparency false in
/-- Every row of the weighted Gram kernel has the same positive cap
under public nonhardness. Its unary is paid by a two-edge path with
a free endpoint, with both intermediate and final domains prescribed. -/
theorem weightedNormalizedRowGramCaps_constant
    {q b u dt hostColours : ℕ} (host : SymPlGH.GHStatement.Presentation hostColours)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (old : Fin b) (rowTag colTag : Fin dt) (placed : B old rowTag colTag)
    [Nonempty (D rowTag)] [Nonempty (D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M old i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
    ∃ cap : ℝ, 0 < cap ∧ ∀ x, (∑ y, weightedNormalizedGramKernel A x y) = cap := by
  let A : Matrix (D rowTag) (D colTag) ℂ := fun i j => F.complexEmbedding (M old i.val j.val)
  let kernel := weightedNormalizedGramKernel A
  let w (x : D rowTag) := ∑ y, kernel x y
  have live (x : D rowTag) : ∃ j, A x j ≠ 0 := by
    let j : D colTag := Classical.choice inferInstance
    exact ⟨j, (map_ne_zero F.complexEmbedding).mpr (zeroFree x j)⟩
  have positive (x : D rowTag) : 0 < w x := by
    apply Finset.sum_pos'
    · intro y _
      exact mul_nonneg (norm_nonneg _) (rowSquaredNorm_nonnegative A y)
    · refine ⟨x,Finset.mem_univ _,?_⟩
      change 0 < ‖unitNormalizedRowGram A x x‖ * rowSquaredNorm A x
      rw [unitNormalizedRowGram_diagonal A x (live x),norm_one,one_mul]
      exact rowSquaredNorm_positive A x (live x)
  have neutral (x y : D rowTag) (proportional : FlatRowsProportional A x y) : w x = w y := by
    have same : proportionalRowClassOf A x = proportionalRowClassOf A y := Quotient.eq.mpr proportional
    apply Finset.sum_congr rfl
    intro z _
    change ‖unitNormalizedRowGram A x z‖ * rowSquaredNorm A z =
      ‖unitNormalizedRowGram A y z‖ * rowSquaredNorm A z
    rw [unitNormalizedRowGram_norm_eq_classNorm A live, unitNormalizedRowGram_norm_eq_classNorm A live, same]
  obtain ⟨G,FG,H,FGexact,readH,⟨gPaid⟩⟩ :=
    exists_paidNormalizedHermitianRowGram F M U D B T old rowTag colTag placed available
  let MG := appendOne (fun l i j => FG (M l i j)) H
  let UG := fun l x => FG (U l x)
  let same : Fin dt → Fin dt → Prop := fun x y => x = rowTag ∧ y = rowTag
  let BG := appendOne B same
  let gram := Fin.last b
  have gramRead : MG gram = H := appendOne_aux _ _
  obtain ⟨E,GE,V,GEexact,Vexact,⟨vPaid⟩⟩ :=
    exists_fixedFieldCoefficientLabelQuery G MG UG D BG T gram qbarComplexNorm gPaid
  let ME := appendOne (fun l i j => GE (MG l i j)) V
  let UE := fun l x => GE (UG l x)
  let BE := appendOne BG (BG gram)
  let oldE := Fin.castAdd 1 (Fin.castAdd 1 old)
  let norm_square : Qbar →*₀ Qbar := (powMonoidWithZeroHom (by decide : 2 ≠ 0)).comp qbarComplexNorm
  obtain ⟨L,EL,W,ELexact,Wexact,⟨wPaid⟩⟩ :=
    exists_fixedFieldCoefficientLabelQuery E ME UE D BE T oldE norm_square vPaid
  let ML := appendOne (fun l i j => EL (ME l i j)) W
  let UL := fun l x => EL (UE l x)
  let BL := appendOne BE (BE oldE)
  let oldL := Fin.castAdd 1 oldE
  let modulus := Fin.castAdd 1 (Fin.last (b + 1))
  let square := Fin.last (b + 2)
  have readOldE (i j : Fin q) : ME oldE i j = GE (FG (M old i j)) := by
    simp only [ME,MG,oldE,appendOne_old]
  have embedOldE (i j : Fin q) : E.intoQbar (ME oldE i j) = F.intoQbar (M old i j) := by
    rw [readOldE,GEexact,FGexact]
  have embedOldL (i j : Fin q) : L.complexEmbedding (ML oldL i j) = F.complexEmbedding (M old i j) := by
    change qbarComplexEmbedding (L.intoQbar (ML oldL i j)) = _
    rw [show ML oldL = (fun i j => EL (ME oldE i j)) from appendOne_old _ _ _,
      ELexact,embedOldE]
    rfl
  have basePlaced : BL oldL rowTag colTag := by
    simpa only [BL,BE,BG,oldL,oldE,appendOne_old] using placed
  have modPlaced : BL modulus rowTag rowTag := by
    simp only [BL,BE,BG,modulus,gram,appendOne_old,appendOne_aux,same,and_self]
  have squarePlaced : BL square rowTag colTag := by
    simpa only [BL,BE,BG,square,oldE,appendOne_aux,appendOne_old] using placed
  have readMod (x y : D rowTag) : L.complexEmbedding (ML modulus x.val y.val) =
      (‖unitNormalizedRowGram A x y‖ : ℂ) := by
    change qbarComplexEmbedding (L.intoQbar (ML modulus x.val y.val)) = _
    simp only [ML,ME,modulus,appendOne_old,appendOne_aux,ELexact,Vexact,gramRead,qbarComplexNorm_embed]
    rw [show qbarComplexEmbedding (G.intoQbar (H x.val y.val)) = G.complexEmbedding (H x.val y.val) from rfl,
      readH]
    rfl
  have readSquare (x : D rowTag) (y : D colTag) : L.complexEmbedding (ML square x.val y.val) =
      ((‖A x y‖ ^ 2 : ℝ) : ℂ) := by
    change qbarComplexEmbedding (L.intoQbar (ML square x.val y.val)) = _
    rw [show ML square = W from appendOne_aux _ _, Wexact,embedOldE]
    change qbarComplexEmbedding (qbarComplexNorm (F.intoQbar (M old x.val y.val)) ^ 2) = _
    rw [map_pow,qbarComplexNorm_embed,Complex.ofReal_pow]
    rfl
  let S := restrictedSeriesTable (ML modulus) (ML square) (D rowTag)
  let N := appendOne ML S
  let NB := appendOne BL (fun x y => x = rowTag ∧ y = colTag)
  let path := Fin.last (b + 3)
  let original := Fin.castAdd 1 oldL
  have pathPlaced : NB path rowTag colTag := by simp only [NB,path,appendOne_aux,and_self]
  have originalPlaced : NB original rowTag colTag := by simpa only [NB,original,appendOne_old] using basePlaced
  have originalRead (i j : Fin q) : L.complexEmbedding (N original i j) =
      F.complexEmbedding (M old i j) := by
    rw [show N original = ML oldL from appendOne_old _ _ _,embedOldL]
  have originalLive (x : D rowTag) (y : D colTag) : N original x.val y.val ≠ 0 := by
    apply (map_ne_zero L.complexEmbedding).mp
    rw [originalRead]
    exact (map_ne_zero F.complexEmbedding).mpr (zeroFree x y)
  have seriesQuery := restrictedSeriesAppendStructuredFiniteQuery L.planarHomBasis ML UL D BL T
    modulus square rowTag rowTag colTag modPlaced squarePlaced
  let cap := unaryTable N D path colTag
  let V' := appendOne UL cap
  let T' := appendOne T (· = rowTag)
  let mark := Fin.last u
  have markPlaced : T' mark rowTag := by simp only [T',mark,appendOne_aux]
  let capQuery := SymPlGH.TypedPendant.structuredFiniteQuery L.planarHomBasis
    N UL D NB T path rowTag colTag pathPlaced
  have readCap (x : D rowTag) : L.complexEmbedding (V' mark x.val) = (w x : ℂ) := by
    rw [show V' mark = cap from appendOne_aux _ _]
    unfold cap
    rw [unaryTable_eq_domain_sum,map_sum]
    simp only [N,path,appendOne_aux,S,restrictedSeriesTable_apply,map_sum,map_mul,readMod,readSquare]
    change (∑ z : D colTag, ∑ y : D rowTag, (‖unitNormalizedRowGram A x y‖ : ℂ) *
      ((‖A y z‖ ^ 2 : ℝ) : ℂ)) = _
    rw [Finset.sum_comm]
    simp only [w,kernel,weightedNormalizedGramKernel,rowSquaredNorm,Complex.ofReal_sum,
      Complex.ofReal_mul,Finset.mul_sum]
  have markLive (x : D rowTag) : V' mark x.val ≠ 0 := by
    apply (map_ne_zero L.complexEmbedding).mp
    rw [readCap]
    exact Complex.ofReal_ne_zero.mpr (positive x).ne'
  let num := (Fintype.equivFin (D rowTag)).symm
  let e := num.trans
    ({ toFun := fun x : D rowTag => ⟨x.val,x.property,markLive x⟩
       invFun := fun x => ⟨x.val,x.property.1⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl } :
      D rowTag ≃ {x : Fin q // x ∈ D rowTag ∧ V' mark x ≠ 0})
  have neutral' (i j : Fin (Fintype.card (D rowTag)))
      (proportional : ∃ a : ℂ, a ≠ 0 ∧ ∀ y : D colTag,
        L.complexEmbedding (N original (e i).val y.val) =
          a * L.complexEmbedding (N original (e j).val y.val)) :
        w (num i) = w (num j) := by
    obtain ⟨a,nonzero,read⟩ := proportional
    apply neutral
    refine ⟨a,nonzero,fun y => ?_⟩
    have atY := read y
    rw [originalRead, originalRead] at atY
    exact atY
  have constant := paidZeroFreeBlock_uniformProportionalRowUnary host L N V' D NB T'
    original mark rowTag colTag originalPlaced markPlaced originalLive e
    (fun i => w (num i)) (fun i => readCap (num i)) (fun i => (positive (num i)).le)
    neutral' (wPaid.comp (seriesQuery.comp capQuery)) notHard
  let seed : D rowTag := Classical.choice inferInstance
  refine ⟨w seed, positive seed, fun x => ?_⟩
  simpa only [Equiv.apply_symm_apply] using constant (num.symm x) (num.symm seed)

end SymPlGH.TwoSorted
