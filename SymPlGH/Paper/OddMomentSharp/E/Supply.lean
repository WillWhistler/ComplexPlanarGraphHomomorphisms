module

public import SymPlGH.Decision.Compile.Bal.OrdPal.OrdinarySkel
public import SymPlGH.Paper.OddMomentSharp.A.Realization

/-!
# The listed data of Theorem 43.9 at the one-dimensional frame

Theorem 43.9, Steps 2 and 3, at the realization of Step 1 with no numbering (`pointInput`): the literal table of the
representatives, read on the colour wire, gives the listed data of the ordinary rows at every central unit component
of `Tc`, at any integers that bound the generators, the declared slots, the leaves of the table and the extension.

* **The read-back needs only the alphabet of the frame** (`replica_read_mem_alph`, `replica_hnat_alph`): the decoded
  values of a realized table lie in the native span at every frame input whose alphabet is the frame alphabet of the
  mixed replica, whatever its number of frame letters.
* **The listed data at a range of the corner, at given integers** (`frame_ordSupply_gen`).
* **The listed data at the one-dimensional frame** (`pointSkelSupply_of_table`): `PointSkelSupply` from a literal
  table and natural generated matrices for its rows, the cup of `A` and `J J^†`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMomentSharp

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Replica
open SymPlGH.Decision.Compile.Bal.OrdPal
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.FrameCat SymPlGH.Evaluation.Structural
open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Assembly SymPlGH.Decision.Branch
open SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open PlanarHom SymPlGH SymPlGH.GHStatement
open SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Arithmetic (mixedExp)
open scoped Matrix Kronecker

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- The product of matrices, with the instance of `Matrix`. -/
local notation:70 A:70 " ⬝ " B:71 =>
  @HMul.hMul _ _ _ (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid _ _ _ _ _ _ _) A B

section TowerWord

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

/-- The square of the summand under `L` at the frame. -/
local notation "twoEq" => towerWordSum_two_eq (C := FrameCat _) (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA)

/-- **A flat matrix of a generated column of `L L` lies in the native span** at every frame input whose alphabet is
the frame alphabet of the mixed replica: the read at the class tuples of a generated column of `L L` is a state of
the frame ambient (`frameState_word_mem_span_replica`). -/
theorem replica_read_mem_alphAt {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : Presentation q) (c : SheetCode)
    [NeZero (nCls c)] (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (J : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ()) {qA : ℕ}
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ))) (cA : ℕ)
    {x : FM} (hx : ∃ ψ ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) 2),
      x = matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 2).trans (finCongr (repSz_two qA cA))) finOneEquiv.symm ψ) :
    x ∈ Submodule.span ℂ (mixedReads (ordLAt pf c) (mixedExp (ordLAt pf c)) (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)) := by
  exact frame_read_mem_mixedReads L idxL (d := ordDegAt pf c) (Nat.succ_pos _) e1 J₁ hJ cA
    (fun ψ hψ => frameState_word_mem_span_replicaAt pf (Lf.replicaMat R) P c (Lf.replicaMat_core_diag R hdiag)
      (Lf.replicaMat_scale R scale) (R.frt frt) hr₀ hrh₀ hc₀ hW₀ hσ hroot e J hMr hπ₀ hπ₀s hπr hF hA J₁ hJ₁
      (castCol_mem twoEq hψ)) hx

/-- `replica_read_mem_alphAt` at the period of the procedure. -/
theorem replica_read_mem_alph {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)} {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)] (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι) {κ : Type} [Fintype κ] {iA : κ} {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : Presentation q) (c : SheetCode)
    [NeZero (nCls c)] (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordL c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDeg c) → Fin q))
    (J : Fin (Lf.replicaMat R).order ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExp c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ()) {qA : ℕ}
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDeg c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ))) (cA : ℕ)
    {x : FM} (hx : ∃ ψ ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) 2),
      x = matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 2).trans (finCongr (repSz_two qA cA))) finOneEquiv.symm ψ) :
    x ∈ Submodule.span ℂ (mixedReads (ordL c) (mixedExp (ordL c)) (posRep (ordDeg c) (nCls c)) (ordNative P c)) :=
  replica_read_mem_alphAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (U := U) (S := S) (Ξ := Ξ) (Xs := Xs) (gens := gens) (o := o) (L := L) (idxL := idxL) (κ := κ) (iA := iA) (q := q) (K := K) (ι := ι) (Ms := Ms) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (R := R) (r₀ := r₀) (c₀ := c₀) (hF := hF) (P := P) (c := c) (hr₀ := hr₀) (hrh₀ := hrh₀) (hc₀ := hc₀) (hW₀ := hW₀) (σ := σ) (hσ := hσ) (hroot := hroot) (e := e) (J := J) (hMr := hMr) (π₀ := π₀) (hπ₀ := hπ₀) (hπ₀s := hπ₀s) (hπr := hπr) (hA := hA) (qA := qA) (e1 := e1) (J₁ := J₁) (hJ₁ := hJ₁) (hJ := hJ) (cA := cA) (x := x) (hx := hx)

end TowerWord

section Tower

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)

/-- **The decoded values of a realized table at the frame of the mixed replica lie in the native span**, at
any frame input with the frame alphabet of the mixed replica: when the realized table reads `A` by the code of the letter `L`, encodes it by the encoder of the frame
and decodes `A A` by the decoder of the frame, and every leaf of the literal table is the flat matrix of a generated
column of its word `A^n`, the decoded value of every reading from the word of a leaf to `A A` lies in the span of the
mixed replica readings of the field representatives of the native class tables (`replica_frame_decode_mem`). -/
theorem replica_hnat_alphAt {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : Presentation q) (c : SheetCode)
    [NeZero (nCls c)] (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (J : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    (ho : o ≠ 0) {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    {Lv : List ℝ} {T : OrdLitTableAt pf c Lv}
    {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)}
    (RT : OrdRealTableAt pf (cornerFunctor Fo hl).ranges Rm D hz T Gs)
    (hcode : RT.codeA = lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
    (hjA : RT.jA = towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
      (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
      (fun X => FrameCat.frameEncoder X) hz)
    (hdec : RT.dec = towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
      (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
      (fun X => FrameCat.frameEncoder X) hz ((FrameCat.refFrobenius U).τ (Supported.pA hp)))
    (hleaf : ∀ b < T.nl, ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (T.len b)),
      leafValAt pf c Lv (T.len b) (T.lit b) =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit)
          (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 (T.len b)).trans
          (finCongr (repSz_pow (qOfAt pf c) (T.len b) _))) finOneEquiv.symm v) :
    ∀ b < T.nl, ∀ M, CornerRd (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) RT.codeA))
        [RT.codeA, RT.codeA] M →
      fmul (qOfAt pf c * qOfAt pf c) (fsz (cornerFunctor Fo hl).ranges Rm D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz [RT.codeA, RT.codeA])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRinAt pf RT b)) ∈
        Submodule.span ℂ (mixedReads (ordLAt pf c) (mixedExp (ordLAt pf c)) (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)) := by
  intro b hb M hM
  have h1 := hleaf b hb
  obtain ⟨v, hv, hlv⟩ := h1
  have keyM : ∀ x : ℕ, x = RT.codeA → CornerRd (cornerFunctor Fo hl).ranges Rm D hz
      (olc (List.replicate (T.len b) x)) [x, x] M := by
    rintro _ rfl
    exact hM
  have hM' := keyM _ hcode.symm
  have key : ∀ (cA : ℕ) (dec jA lv : FM), cA = lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1 →
      dec = towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
        (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
        (fun X => FrameCat.frameEncoder X) hz ((FrameCat.refFrobenius U).τ (Supported.pA hp)) →
      jA = towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
        (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
        (fun X => FrameCat.frameEncoder X) hz →
      lv = matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit)
          (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 (T.len b)).trans
          (finCongr (repSz_pow (qOfAt pf c) (T.len b) _))) finOneEquiv.symm v →
      fmul (qOfAt pf c * qOfAt pf c) (fsz (cornerFunctor Fo hl).ranges Rm D hz [cA, cA]) 1 dec
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz [cA, cA])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) cA))) 1 M
          (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) cA))) (qOfAt pf c ^ T.len b) 1
            (encV (cornerFunctor Fo hl).ranges Rm D hz (fun _ => jA) (fun _ => qOfAt pf c) (List.replicate (T.len b) cA))
            lv)) ∈
        Submodule.span ℂ (mixedReads (ordLAt pf c) (mixedExp (ordLAt pf c)) (posRep (ordDegAt pf c) (nCls c)) (ordNative P c)) := by
    rintro _ _ _ _ rfl rfl rfl rfl
    exact replica_read_mem_alphAt pf (hdiag := hdiag) (scale := scale) (frt := frt) L idxL hF P c hr₀ hrh₀ hc₀ hW₀ hσ hroot e J hMr hπ₀ hπ₀s hπr hA e1 J₁ hJ₁ hJ _
      (FrameCat.frame_decode Fo hl L idxL D w e1 ho hz (T.len b) hv hM')
  exact key _ _ _ _ hcode hdec hjA hlv

/-- `replica_hnat_alphAt` at the period of the procedure. -/
theorem replica_hnat_alph {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)} {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)] {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp) (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι) {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA) {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : Presentation q) (c : SheetCode)
    [NeZero (nCls c)] (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordL c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDeg c) → Fin q))
    (J : Fin (Lf.replicaMat R).order ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExp c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOf c))
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDeg c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    (ho : o ≠ 0) {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    {Lv : List ℝ} {T : OrdLitTable c Lv}
    {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl Rm D) X ⟶ real (gl Rm D) Y)}
    (RT : OrdRealTable (cornerFunctor Fo hl).ranges Rm D hz T Gs)
    (hcode : RT.codeA = lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1)
    (hjA : RT.jA = towerWordJ (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
      (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
      (fun X => FrameCat.frameEncoder X) hz)
    (hdec : RT.dec = towerWordDec (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
      (FrameCat.realization U) Fo hl L idxL D w (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1
      (fun X => FrameCat.frameEncoder X) hz ((FrameCat.refFrobenius U).τ (Supported.pA hp)))
    (hleaf : ∀ b < T.nl, ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (T.len b)),
      leafVal c Lv (T.len b) (T.lit b) =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit)
          (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) e1 (T.len b)).trans
          (finCongr (repSz_pow (qOf c) (T.len b) _))) finOneEquiv.symm v) :
    ∀ b < T.nl, ∀ M, CornerRd (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) RT.codeA))
        [RT.codeA, RT.codeA] M →
      fmul (qOf c * qOf c) (fsz (cornerFunctor Fo hl).ranges Rm D hz [RT.codeA, RT.codeA]) 1 RT.dec
        (fmul (fsz (cornerFunctor Fo hl).ranges Rm D hz [RT.codeA, RT.codeA])
          (fsz (cornerFunctor Fo hl).ranges Rm D hz (olc (List.replicate (T.len b) RT.codeA))) 1 M
          (ordRin RT b)) ∈
        Submodule.span ℂ (mixedReads (ordL c) (mixedExp (ordL c)) (posRep (ordDeg c) (nCls c)) (ordNative P c)) :=
  replica_hnat_alphAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (U := U) (S := S) (Ξ := Ξ) (Xs := Xs) (gens := gens) (o := o) (r := r) (V := V) (hV := hV) (hp := hp) (Fo := Fo) (hl := hl) (L := L) (idxL := idxL) (κ := κ) (Rm := Rm) (D := D) (iA := iA) (w := w) (q := q) (K := K) (ι := ι) (Ms := Ms) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (R := R) (r₀ := r₀) (c₀ := c₀) (hF := hF) (P := P) (c := c) (hr₀ := hr₀) (hrh₀ := hrh₀) (hc₀ := hc₀) (hW₀ := hW₀) (σ := σ) (hσ := hσ) (hroot := hroot) (e := e) (J := J) (hMr := hMr) (π₀ := π₀) (hπ₀ := hπ₀) (hπ₀s := hπ₀s) (hπr := hπr) (hA := hA) (e1 := e1) (J₁ := J₁) (hJ₁ := hJ₁) (hJ := hJ) (ho := ho) (z := z) (hz := hz) (Lv := Lv) (T := T) (Gs := Gs) (RT := RT) (hcode := hcode) (hjA := hjA) (hdec := hdec) (hleaf := hleaf)

end Tower

section TableSupply

variable {U : FrameCat.Input} {S : Word Unit} {Ξ : Type}
  {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V}
  {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV))
  (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp)
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))}
  (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA)
  {Pc : Word.Mat U.F₁.dim S S}

open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType in
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates) in
/-- **The listed data of the ordinary branch at a range of the corner over one summand, at given integers**: as
`frame_ordSupply`, at any frame input whose alphabet is the frame alphabet of the mixed replica (no condition on the
frame letters), and at integers `prm` and an index bound `bnd` that bound the generators, the declared slots, the
leaves and the extension: the realized layer of a literal table (`exists_ordRealTable`) whose leaves are the
flat matrices of generated columns of the words `A^n` (`frame_leaf_cols`) reads into the native span
(`replica_hnat`), so the ordinary rows have their listed data at every skeleton within the integers of the branch
(`skelSupply_ordRows_sps`). -/
theorem frame_ordSupply_genAt (hcn : CutNatural Xs gens Pc) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] (T : OrdLitTableAt pf c Lv)
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palValAt pf c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    {J : FM} {pv : ∀ k, Word.Mat U.alph.dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ U.alph.homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
      leafPrimAt pf c Lv J k)
    (hcupv : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ X Y : Word (Bool ⊕ κ), (∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c Lv T.J).length + ((oRowsAt pf c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hFa : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, SymPlGH.Evaluation.Parity.liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (Jc : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ Jc)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    {sps : Branch → BranchSpec} (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) :
    SkelSupply (cornerFunctor Fo hl).ranges Rm D hz prm bnd ((sps .ordinaryOdd).valid c)
      ((sps .ordinaryOdd).tests c) (· = Lv) := by
  refine (exists_ordRealTableAt pf Fo hl L idxL D w hcn hc hLB hA hLp hLq hw hLπ hLR T e1 hz hrow hcup hpj).elim
    fun Gs h => h.elim fun RT hRT => ?_
  have hleaf := frame_leaf_colsAt pf L idxL hA e1 (lcode (bimE (cornerFunctor Fo hl).ranges Rm D z) (.inr iA) + 1) hpvm
    hcupm hpv hcupv hTleaf
  have hnat := replica_hnat_alphAt pf (hdiag := hdiag) (scale := scale) (frt := frt) Fo hl L idxL D w hFa P c hr₀ hrh₀ hc₀ hW₀ hσ hroot e Jc hMr hπ₀ hπ₀s hπr hA e1 J₁ hJ₁ hJ
    hc.ne_zero hz RT hRT.1 hRT.2.1 hRT.2.2.1 hleaf
  exact skelSupply_ordRows_spsAt pf hsps RT (refFrobenius_k_pos (pos_of_cornerLink hl hc.ne_zero) Fo)
    (fun g hg => hgen _ _ (hRT.2.2.2.2 g hg))
    (by rw [hRT.2.2.2.1]; exact hcnt) hW hlen h2
    (NL := NL) (LT := LT) hnl hTlit hext hpal P hS hF hd hnat

open SymPlGH.Decision.Replica SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType in
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates) in
/-- `frame_ordSupply_genAt` at the period of the procedure. -/
theorem frame_ordSupply_gen {U : FrameCat.Input} {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))} {gens : Set (NaturalCat Xs)} {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)] {r : ℕ} {V : Matrix (Fin U.N) (Fin r) ℂ} {hV : CornerData (cornerAlg (U.B.frame_corner U.D U.m)) V} {hp : V * Vᴴ ∈ cornerAlg (U.B.frame_corner U.D U.m)} (Fo : RefFrobenius (cornerAlg hV)) (hl : CornerLink (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens) o hp) (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι) {κ : Type} [Fintype κ] {Rm : κ → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (D : Bool → TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) {iA : κ} (w : L ⟶ Rm iA) {Pc : Word.Mat U.F₁.dim S S} (hcn : CutNatural Xs gens Pc) (hc : CentralUnit (tcDagger Xs gens) o)
    [Subsingleton (towerSum Xs gens o L).ι] (hLB : (tcUnder (cornerUnder L)).obj.p = 𝟙 _)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (hLp : ∀ W : Word (Bool ⊕ κ), (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.X) hp hV)
    (hLq : ∀ W : Word (Bool ⊕ κ),
      cornerProjT (real (fun _ : Bool ⊕ κ => L) W) = (cornerUnder (real (fun _ : Bool ⊕ κ => L) W)).obj.p)
    (hw : w ≫ (DaggerKaroubi.monoidalDagger (Corner.dagger (d := tcDagger Xs gens) (o := o))).adjoint w = 𝟙 L)
    (hLπ : (towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).map (cornerUnderHom (𝟙 L)).hom.f =
      CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV)
    (hLR : mat (CornerBim.leftP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV) =
      mat (CornerBim.rightP ((towerR (FrameCat.realization U) (FrameCat.envDetector U S) Xs gens).obj
        (cornerUnder L).obj.X) hp hV))
    {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] (T : OrdLitTable c Lv)
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOf c))
    {z : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))} (hz : 𝟙 z = 0)
    (hrow : ∀ ρ ∈ oRows c T.nl, ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
        (canonL (List.replicate (rowLen T.len ρ) ())), f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate (rowLen T.len ρ) ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate (T.len (T.leaf ρ)) ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate (T.len (T.leaf ρ)) ()))
            (canonL (List.replicate (T.len (T.leaf ρ)) ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (T.len (T.leaf ρ)) ()))) f = T.coef ρ)
    (hcup : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 0 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 0 ())) (canonL (List.replicate 0 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))) f = palVal c Lv 12)
    (hpj : ∃ f : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())),
      f ∈ U.alph.homSpan _ _ ∧
      U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝ (Pc ⊗ₖ f) =
        (f ⊗ₖ (1 : Word.Mat U.F₁.dim S S)) ⬝ U.Φ.passage.c S (canonL (List.replicate 2 ())) ⬝
          (Pc ⊗ₖ (1 : Word.Mat U.F₁.dim (canonL (List.replicate 2 ())) (canonL (List.replicate 2 ())))) ∧
      matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ())))
        (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 2 ()))) f =
          fmul (qOf c * qOf c) (qOf c) (qOf c * qOf c) T.J (fadj (qOf c * qOf c) (qOf c) T.J))
    {J : FM} {pv : ∀ k, Word.Mat U.alph.dim .empty (palLeafWord c k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ U.alph.homSpan .empty (palLeafWord c k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (palLeafWord c k)) finOneEquiv.symm (pv k) =
      leafPrim c Lv J k)
    (hcupv : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palVal c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : LeafExpr) (μ : ℂ), μ ≠ 0 ∧ T.len b = wlen (x.word (palLeafWord c)) ∧
      leafVal c Lv (T.len b) (T.lit b) = μ • ordLeafVal c Lv J (palLeafWord c) x)
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ X Y : Word (Bool ⊕ κ), (∃ n m : ℕ, X = lwA (.inr iA) n ∧ Y = lwA (.inr iA) m ∧
      (n + m ≤ 4 ∨ ∃ ρ ∈ oRows c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDecl c Lv T.J).length + ((oRows c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDecl c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtE c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataB c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {r₀ : ℕ} {c₀ : ℂ}
    (hFa : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀) (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT) (hd : Denotes c (.ordinary P))
    (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lf.replicaMat R).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, SymPlGH.Evaluation.Parity.liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordL c = 1)
    (e : Fin (q ^ R.d) ≃ (Fin (ordDeg c) → Fin q))
    (Jc : Fin (Lf.replicaMat R).order ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam Ms X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExp c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lf.replicaMat R).rowClass X) = π₀ ∘ e X)
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDeg c) → Fin (nCls c))) (hJ₁ : HEq J₁ Jc)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    {sps : Branch → BranchSpec} (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable)) :
    SkelSupply (cornerFunctor Fo hl).ranges Rm D hz prm bnd ((sps .ordinaryOdd).valid c)
      ((sps .ordinaryOdd).tests c) (· = Lv) :=
  frame_ordSupply_genAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (U := U) (S := S) (Ξ := Ξ) (Xs := Xs) (gens := gens) (o := o) (r := r) (V := V) (hV := hV) (hp := hp) (Fo := Fo) (hl := hl) (L := L) (idxL := idxL) (κ := κ) (Rm := Rm) (D := D) (iA := iA) (w := w) (Pc := Pc) (hcn := hcn) (hc := hc) (hLB := hLB) (hA := hA) (hLp := hLp) (hLq := hLq) (hw := hw) (hLπ := hLπ) (hLR := hLR) (c := c) (Lv := Lv) (T := T) (e1 := e1) (z := z) (hz := hz) (hrow := hrow) (hcup := hcup) (hpj := hpj) (J := J) (pv := pv) (cup := cup) (hpvm := hpvm) (hcupm := hcupm) (hpv := hpv) (hcupv := hcupv) (hTleaf := hTleaf) (prm := prm) (bnd := bnd) (NL := NL) (LT := LT) (hnl := hnl) (hTlit := hTlit) (hgen := hgen) (hcnt := hcnt) (hW := hW) (hlen := hlen) (h2 := h2) (hext := hext) (hpal := hpal) (q := q) (K := K) (ι := ι) (Ms := Ms) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (R := R) (r₀ := r₀) (c₀ := c₀) (hFa := hFa) (P := P) (hS := hS) (hF := hF) (hd := hd) (hr₀ := hr₀) (hrh₀ := hrh₀) (hc₀ := hc₀) (hW₀ := hW₀) (σ := σ) (hσ := hσ) (hroot := hroot) (e := e) (Jc := Jc) (hMr := hMr) (π₀ := π₀) (hπ₀ := hπ₀) (hπ₀s := hπ₀s) (hπr := hπr) (J₁ := J₁) (hJ₁ := hJ₁) (hJ := hJ) (sps := sps) (hsps := hsps)

end TableSupply
section Point

open SymPlGH.Decision.ReplicaDatum SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.GHStatement
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1)
  (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
  (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ)

/-- The detector of grade zero at the one-dimensional frame. -/
local notation "Zr" => zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
  (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)

/-- The generator of the family: the colour wire. -/
local notation "Sr" => pointGens Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The frame input with no frame letters. -/
local notation "Ur" => pointInput Lf hdiag scale frt R Dr hlin r₀ c₀

/-- The colour wire as an object of `Tc`. -/
local notation "Yr" => frameStrandTc _ _ _ Sr (pointStrand_mem Lf hdiag scale frt R Dr hlin r₀ c₀)

set_option hygiene false in
/-- The compressed strand as a range of the corner of `o`. -/
local notation "Lc" => incl (Corner.dagger (d := tcDagger Zr Sr) (o := o)) (Pair.cmp o (incl (tcDagger Zr Sr) Yr))

/-- The replica lift. -/
local notation "Lr" => Lf.replicaMat R

/-- The frame alphabet of the replica. -/
local notation "Fr" => frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀

/-- The range of the envelope under the compressed colour wire has the identity projection. -/
theorem point_strand_under_p (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] :
    (tcUnder (cornerUnder (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr))))).obj.p = 𝟙 _ := rfl

/-- The compressed colour wire lies over a single summand. -/
theorem point_strand_single (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] :
    Subsingleton (towerSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr)))).ι :=
  show Subsingleton PUnit from inferInstance

/-- The summand under one copy of the compressed colour wire is the strand word. -/
theorem point_strand_word (o : 𝟙_ (NaturalComponent Zr Sr) ⟶ 𝟙_ (NaturalComponent Zr Sr))
    [Fact (UnitProj (tcDagger Zr Sr) o)] (idxL : (towerSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr)))).ι) {κ : Type} (iA : κ) :
    word (towerWordSum Zr Sr o (incl (Corner.dagger (d := tcDagger Zr Sr) (o := o))
      (Pair.cmp o (incl (tcDagger Zr Sr) Yr))) idxL (.inr iA) 1) = .letter () := rfl

/-- **The listed data of the ordinary branch at the one-dimensional frame from a literal table** (Theorem 43.9,
Steps 2 and 3): as `replicaSkelSupply_of_table`, at the frame input with no frame letters and at integers `prm` and an
index bound `bnd` that bound the generators, the declared slots, the leaves and the extension:
for a literal table whose leaves are multiples of the literal values of leaf expressions on the palette states,
generated matrices natural for the aggregate detector of the replica lift that read, in the numbering `e` of the
letter, as the coefficients of the rows, the cup of `A` and `J J^†`, the bounds of the leaves, and the native reading
data of the replica (the entries `hMr`, the classes `π₀` of the rows, the class chart `Jc`), the ordinary rows have
their listed data at every central unit component of `Tc` at the frame ambient of the replica (`frame_ordSupply` at
the compressed strand). -/
theorem pointSkelSupply_of_tableAt {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordDataAt pf (ordMoreAt pf) (ordMore_computableAt pf))) (T : OrdLitTableAt pf c Lv)
    (e : Fin ((scalarAlphabet (Lr).order).dim ()) ≃ Fin (qOfAt pf c)) {J : FM}
    {pv : ∀ k, Word.Mat (scalarAlphabet (Lr).order).dim .empty (palLeafWordAt pf c k)}
    {cup : Word.Mat (scalarAlphabet (Lr).order).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ (Fr).homSpan .empty (palLeafWordAt pf c k))
    (hcupm : cup ∈ (Fr).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : SymPlGH.Decision.Spaces.LeafExpr) (μ : ℂ), μ ≠ 0 ∧
      T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (x.word (palLeafWordAt pf c)) ∧
      leafValAt pf c Lv (T.len b) (T.lit b) = μ • ordLeafValAt pf c Lv J (palLeafWordAt pf c) x)
    (hrow : ∀ ρ ∈ oRowsAt pf c T.nl, ∃ Mρ : Word.Mat (scalarAlphabet (Lr).order).dim
        (canonL (List.replicate (T.len (T.leaf ρ)) ())) (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mρ) ∧ Mρ ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum e (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ)
    (hcupM : ∃ Mc : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 0 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mc) ∧ Mc ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc = palValAt pf c Lv 12)
    (hpjM : ∃ Mp : Word.Mat (scalarAlphabet (Lr).order).dim (canonL (List.replicate 2 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector Lr (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mp) ∧ Mp ∈ (Fr).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOfAt pf c * qOfAt pf c) (qOfAt pf c) (qOfAt pf c * qOfAt pf c) T.J (fadj (qOfAt pf c * qOfAt pf c) (qOfAt pf c) T.J))
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ {κ : Type} (iA : κ) (X Y : Word (Bool ⊕ κ)), (∃ n m : ℕ, X = lwA (.inr iA) n ∧
      Y = lwA (.inr iA) m ∧ (n + m ≤ 4 ∨ ∃ ρ ∈ oRowsAt pf c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDeclAt pf c Lv T.J).length + ((oRowsAt pf c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDeclAt pf c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtEAt pf c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataBAt pf c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPalAt pf c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P)) (hr₀ : Odd r₀) (hrh₀ : r₀ < (Lr).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0) {σ : ℂ} (hσ : σ ≠ 0)
    (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e' : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q)) (Jc : Fin (Lr).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam M X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e' X t) (e' Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc ((Lr).rowClass X) = π₀ ∘ e' X)
    (hJ : ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (Jc x t : ℕ))) :
    PointSkelSupply Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c Lv := by
  intro o _ hc r V hV hp hl D κ hκ Rm hunit
  refine (hunit ()).elim fun i hi => hi.elim fun w hw => ?_
  have := point_strand_single Lf hdiag scale frt R Dr hlin r₀ c₀ o
  have hA := point_strand_word Lf hdiag scale frt R Dr hlin r₀ c₀ o PUnit.unit i
  rw [← eqIdx_symm_trans_trans (Ur).F₁.dim hA e] at hrow hcupM hpjM hpv hcup
  exact frame_ordSupply_genAt pf (hdiag := hdiag) (scale := scale) (frt := frt) (cornerRefFrobenius hV) hl Lc PUnit.unit D w
    (cutNatural_zXs (pointProbe_mem Lf hdiag scale frt R Dr hlin r₀ c₀)
      (pointProbe_idem Lf hdiag scale frt R Dr hlin r₀ c₀) (pointProbe_sa Lf hdiag scale frt R Dr hlin r₀ c₀)
      (replicaProbe_code Lf hdiag scale frt R Dr hlin r₀ c₀) Sr) hc
    (point_strand_under_p Lf hdiag scale frt R Dr hlin r₀ c₀ o) hA
    (cmp_towerR_map_real hl Lc hc.central Yr rfl) (cmp_real_p Lc Yr rfl) hw.1
    (map_cornerUnder_cmp (realization Ur) hl hc.central Yr)
    (congrArg mat (leftP_eq_rightP_tc (realization Ur) hl hc.central Yr)) T.ketBra ((eqIdx (Ur).F₁.dim hA).trans e)
    id_zeroRangeOf (fun ρ hρ => replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ (hrow ρ hρ))
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hcupM)
    (replica_cutMat_of_natural Lf hdiag scale frt R Dr hlin r₀ c₀ _ _ hpjM) hpvm hcupm hpv hcup hTleaf hnl
    hTlit (hgen i) hcnt hW hlen h2 hext hpal rfl P hS hF hd hr₀ hrh₀ hc₀ hW₀ hσ hroot e' Jc hMr hπ₀ hπ₀s hπr ((eqIdx (Ur).F₁.dim hA).trans Jc)
    (heq_eqIdx_trans (Ur).F₁.dim hA Jc) (fun x => hJ _) hsps

/-- `pointSkelSupply_of_tableAt` at the period of the procedure. -/
theorem pointSkelSupply_of_table {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K} (Lf : OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, Lf.core a a = 1) (scale : Lf.scale = 1) (frt : OrdinaryFRT M) (R : Lf.ReplicaDigits) {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k} (Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀) (hlin : Dr.IsLinear) (r₀ : ℕ) (c₀ : ℂ) {c : SheetCode} {Lv : List ℝ} [NeZero (nCls c)] {sps : Branch → BranchSpec}
    (hsps : sps .ordinaryOdd = rowsSpec (ordData ordMore ordMore_computable)) (T : OrdLitTable c Lv)
    (e : Fin ((scalarAlphabet ((Lf.replicaMat R)).order).dim ()) ≃ Fin (qOf c)) {J : FM}
    {pv : ∀ k, Word.Mat (scalarAlphabet ((Lf.replicaMat R)).order).dim .empty (palLeafWord c k)}
    {cup : Word.Mat (scalarAlphabet ((Lf.replicaMat R)).order).dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpvm : ∀ k, pv k ∈ ((frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀)).homSpan .empty (palLeafWord c k))
    (hcupm : cup ∈ ((frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀)).homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum e (palLeafWord c k)) finOneEquiv.symm (pv k) = leafPrim c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palVal c Lv 12)
    (hTleaf : ∀ b < T.nl, ∃ (x : SymPlGH.Decision.Spaces.LeafExpr) (μ : ℂ), μ ≠ 0 ∧
      T.len b = SymPlGH.Decision.Spaces.Fibres.wlen (x.word (palLeafWord c)) ∧
      leafVal c Lv (T.len b) (T.lit b) = μ • ordLeafVal c Lv J (palLeafWord c) x)
    (hrow : ∀ ρ ∈ oRows c T.nl, ∃ Mρ : Word.Mat (scalarAlphabet ((Lf.replicaMat R)).order).dim
        (canonL (List.replicate (T.len (T.leaf ρ)) ())) (canonL (List.replicate (rowLen T.len ρ) ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mρ) ∧ Mρ ∈ ((frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate (rowLen T.len ρ) ())))
        (treeNum e (canonL (List.replicate (T.len (T.leaf ρ)) ()))) Mρ = T.ketBra.coef ρ)
    (hcupM : ∃ Mc : Word.Mat (scalarAlphabet ((Lf.replicaMat R)).order).dim (canonL (List.replicate 0 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mc) ∧ Mc ∈ ((frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 0 ()))) Mc = palVal c Lv 12)
    (hpjM : ∃ Mp : Word.Mat (scalarAlphabet ((Lf.replicaMat R)).order).dim (canonL (List.replicate 2 ()))
        (canonL (List.replicate 2 ())),
      (liftAggDetector (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (Lf.replicaMat_scale R scale) (R.frt frt)).Natural
        (ofSflat Mp) ∧ Mp ∈ ((frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀)).homSpan _ _ ∧
      matE (treeNum e (canonL (List.replicate 2 ()))) (treeNum e (canonL (List.replicate 2 ()))) Mp =
        fmul (qOf c * qOf c) (qOf c) (qOf c * qOf c) T.J (fadj (qOf c * qOf c) (qOf c) T.J))
    {prm : PairInts} {bnd : SkelInts → ℕ} {NL LT : ℕ} (hnl : T.nl ≤ NL)
    (hTlit : ∀ b < T.nl, tyNorm (.list (.list Prog.numT)) (T.lit b) ≤ LT)
    (hgen : ∀ {κ : Type} (iA : κ) (X Y : Word (Bool ⊕ κ)), (∃ n m : ℕ, X = lwA (.inr iA) n ∧
      Y = lwA (.inr iA) m ∧ (n + m ≤ 4 ∨ ∃ ρ ∈ oRows c T.nl, n = T.len (T.leaf ρ) ∧ m = rowLen T.len ρ)) →
        (leaves X).length + (leaves Y).length ≤ prm.2.2.2.1)
    (hcnt : (ordDecl c Lv T.J).length + ((oRows c T.nl).length + 2) ≤ prm.2.2.2.2.1)
    (hW : ∀ h ∈ ordDecl c Lv T.J, h.Within prm.2.2.2.1 prm.2.2.2.2.2.1)
    (hlen : ∀ b < T.nl, T.len b ≤ prm.2.2.2.1) (h2 : 2 ≤ prm.2.2.2.1)
    (hext : extBound ordDataT (ordExtE c) (bnd prm.skel) prm.2.2.2.2.2.1
      (ordDataB c (bnd prm.skel) prm.2.2.2.1 NL LT) ≤ prm.2.2.2.2.2.2)
    (hpal : ∀ x ∈ ordPal c, ∀ i < x.1, ∀ j < x.2.1, NumC.Good (envOf Lv) (Shape.lnum x.2.2 i j))
    (P : Presentation q) (hS : (EdgeProblem.ordinary P).IsSheet) (hF : (EdgeProblem.ordinary P).FRT)
    (hd : Denotes c (.ordinary P)) (hr₀ : Odd r₀) (hrh₀ : r₀ < ((Lf.replicaMat R)).period) (hc₀ : c₀ ≠ 0)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0) {σ : ℂ} (hσ : σ ≠ 0)
    (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordL c = 1)
    (e' : Fin (q ^ R.d) ≃ (Fin (ordDeg c) → Fin q)) (Jc : Fin ((Lf.replicaMat R)).order ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (replicaMatrix R.d R.lam M X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e' X t) (e' Y t))) ^ ordExp c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, Jc (((Lf.replicaMat R)).rowClass X) = π₀ ∘ e' X)
    (hJ : ∀ x, (e x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (Jc x t : ℕ))) :
    PointSkelSupply Lf hdiag scale frt R Dr hlin r₀ c₀ sps bnd prm c Lv :=
  pointSkelSupply_of_tableAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod (q := q) (K := K) (ι := ι) (M := M) (Lf := Lf) (hdiag := hdiag) (scale := scale) (frt := frt) (R := R) (x₀ := x₀) (Dr := Dr) (hlin := hlin) (r₀ := r₀) (c₀ := c₀) (c := c) (Lv := Lv) (sps := sps) (hsps := hsps) (T := T) (e := e) (J := J) (pv := pv) (cup := cup) (hpvm := hpvm) (hcupm := hcupm) (hpv := hpv) (hcup := hcup) (hTleaf := hTleaf) (hrow := hrow) (hcupM := hcupM) (hpjM := hpjM) (prm := prm) (bnd := bnd) (NL := NL) (LT := LT) (hnl := hnl) (hTlit := hTlit) (hgen := hgen) (hcnt := hcnt) (hW := hW) (hlen := hlen) (h2 := h2) (hext := hext) (hpal := hpal) (P := P) (hS := hS) (hF := hF) (hd := hd) (hr₀ := hr₀) (hrh₀ := hrh₀) (hc₀ := hc₀) (hW₀ := hW₀) (σ := σ) (hσ := hσ) (hroot := hroot) (e' := e') (Jc := Jc) (hMr := hMr) (π₀ := π₀) (hπ₀ := hπ₀) (hπ₀s := hπ₀s) (hπr := hπr) (hJ := hJ)

end Point
end SymPlGH.Paper.OddMomentSharp
