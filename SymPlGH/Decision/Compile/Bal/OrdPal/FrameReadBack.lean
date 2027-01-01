module

public import SymPlGH.Evaluation.Frames.FrameWordDecode
public import SymPlGH.Decision.Compile.Bal.OrdPal.FrameNative
public import SymPlGH.Decision.Compile.Bal.OrdinaryFrame
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowSupply

/-!
# The read-back at the frame of the mixed replica

Section 43, the read-back, where every vector returned at the tested `A` boundaries belongs to
the native span, with Lemma 41.2.

At the frame category, the decoding after a reading `M` of a map from the word `L^n` to the tested word `L L`, after
the encoding of a generated column `v` of `A^n`, is the flat matrix of a generated column `ψ` of `L L`
(`frame_decode`). The summand under `L L` is the square of the summand under `L` (`towerWordSum_two_eq`), and a
generated column carried to an equal object is generated (`castCol`, `castCol_mem`). For a numbering of the
coordinates of the letter by the flat numbers of digit tuples, the read at the replica tuples of the flat matrix of
`ψ` is the entry of the carried column at the coordinates of the two tuples (`frame_posRead_two`). So such a flat
matrix lies in the span of the mixed replica readings of a family of tables when every carried generated column, read
at the class tuples, lies in the span of the mixed replicas of the field representatives of the family
(`frame_read_mem_mixedReads`).

At the frame input of the mixed replica of a normal lift, with `A` the summand of `L`, the carried generated columns
are states of the frame ambient at `A A`, so they have this property for the native class tables
(`frameState_word_mem_span_replica`, `replica_read_mem`). For a realized table whose code, encoding and decoding of
`A` are those of the frame, and whose leaves are the flat matrices of generated columns of their words, this gives the
hypothesis of the linear tests of the ordinary rows (`replica_hnat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Replica
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Frames SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open PlanarHom SymPlGH SymPlGH.GHStatement
open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Arithmetic (mixedExp)
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-- **A generated state of an alphabet equal to the alphabet of the frame ambient, at the square of a word equal to
`A`**, read at the classes of the replica tuples, lies in the span of the mixed replicas of the field representatives
of the native class tables (`frameState_mem_span_replica`). -/
theorem frameState_word_mem_span_replicaAt {q Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
    {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (P : Presentation q)
    (c : SheetCode) [NeZero (nCls c)] (hdiag : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordLAt pf c = 1)
    (e : Fin Q ≃ (Fin (ordDegAt pf c) → Fin q)) (J : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (Mq X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExpAt pf c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J (Lr.rowClass X) = π₀ ∘ e X) {F : Alphabet Unit} (hF : F = frameAlph Lr hdiag frt r₀ c₀)
    {T₀ : Word Unit} (hT : T₀ = .letter ()) (J₁ : Word.Index F.dim T₀ ≃ (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hJ₁ : HEq J₁ J) {ψ : Word.Mat F.dim .empty (.tensor T₀ T₀)} (hψ : ψ ∈ F.homSpan .empty (.tensor T₀ T₀)) :
    (fun W : Fin (ordDegAt pf c) → Fin (nCls c) × Fin (nCls c) =>
        ψ (J₁.symm fun t => (W t).1, J₁.symm fun t => (W t).2) ()) ∈
      Submodule.span ℂ ((mixedReplica (ordLAt pf c) (mixedExp (ordLAt pf c)) ·) '' fieldReps (ordLAt pf c) (ordNative P c)) := by
  subst hF hT
  obtain rfl : J₁ = J := eq_of_heq hJ₁
  exact frameState_mem_span_replicaAt pf Lr P c hdiag scale frt hr₀ hrh₀ hc₀ hW₀ hσ hroot e _ hMr hπ₀ hπ₀s hπr hψ

/-- `frameState_word_mem_span_replicaAt` at the period of the procedure. -/
theorem frameState_word_mem_span_replica {q Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
    {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (P : Presentation q)
    (c : SheetCode) [NeZero (nCls c)] (hdiag : ∀ a, Lr.core a a = 1) (scale : Lr.scale = 1) (frt : OrdinaryFRT Mq)
    {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < Lr.period) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {σ : ℂ} (hσ : σ ≠ 0) (hroot : ∀ x y, (σ * P.field.complexEmbedding (P.interaction.table x y)) ^ ordL c = 1)
    (e : Fin Q ≃ (Fin (ordDeg c) → Fin q)) (J : Fin Lr.order ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hMr : ∀ X Y, ι (Mq X Y) =
      ∏ t, (σ * P.field.complexEmbedding (P.interaction.table (e X t) (e Y t))) ^ ordExp c t)
    {π₀ : Fin q → Fin (nCls c)} (hπ₀ : ∀ x, (π₀ x : ℕ) = clsN c x) (hπ₀s : Function.Surjective π₀)
    (hπr : ∀ X, J (Lr.rowClass X) = π₀ ∘ e X) {F : Alphabet Unit} (hF : F = frameAlph Lr hdiag frt r₀ c₀)
    {T₀ : Word Unit} (hT : T₀ = .letter ()) (J₁ : Word.Index F.dim T₀ ≃ (Fin (ordDeg c) → Fin (nCls c)))
    (hJ₁ : HEq J₁ J) {ψ : Word.Mat F.dim .empty (.tensor T₀ T₀)} (hψ : ψ ∈ F.homSpan .empty (.tensor T₀ T₀)) :
    (fun W : Fin (ordDeg c) → Fin (nCls c) × Fin (nCls c) =>
        ψ (J₁.symm fun t => (W t).1, J₁.symm fun t => (W t).2) ()) ∈
      Submodule.span ℂ ((mixedReplica (ordL c) (mixedExp (ordL c)) ·) '' fieldReps (ordL c) (ordNative P c)) :=
  frameState_word_mem_span_replicaAt codePeriod (q := q) (Q := Q) (Kf := Kf) (ι := ι) (Mq := Mq) (Lr := Lr) (P := P) (c := c) (hdiag := hdiag) (scale := scale) (frt := frt) (r₀ := r₀) (hr₀ := hr₀) (hrh₀ := hrh₀) (c₀ := c₀) (hc₀ := hc₀) (hW₀ := hW₀) (σ := σ) (hσ := hσ) (hroot := hroot) (e := e) (J := J) (hMr := hMr) (π₀ := π₀) (hπ₀ := hπ₀) (hπ₀s := hπ₀s) (hπr := hπr) (F := F) (hF := hF) (T₀ := T₀) (hT := hT) (J₁ := J₁) (hJ₁ := hJ₁) (ψ := ψ) (hψ := hψ)

/-! ### The square of the summand under `L` -/

section Square

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

omit [Fintype κ] in
/-- **The summand under the word `L L` is the square of the summand under `L`.** -/
theorem towerWordSum_two_eq :
    towerWordSum Xs gens o L idxL (.inr iA) 2 =
      towerWordSum Xs gens o L idxL (.inr iA) 1 ⊗ towerWordSum Xs gens o L idxL (.inr iA) 1 :=
  rfl

variable {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)] (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y)
  (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ} (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- **The flat matrix of a column of `L L` read at the number of two digit tuples** is its entry at the coordinates
of the two tuples, carried along the square of the summand (`matE_towerWordNum_two`). -/
theorem matE_towerWordNum_two_cast {d' k : ℕ} (J : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ (Fin d' → Fin k))
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (c : ℕ)
    (ψ : Matrix (β (towerWordSum Xs gens o L idxL (.inr iA) 2)) Unit ℂ) (W : Fin d' → Fin k × Fin k) :
    matE ((towerWordNum L idxL eβ e0 c e1 2).trans (finCongr (repSz_two q c))) finOneEquiv.symm ψ
        (tupleIdx k ((List.ofFn fun t => ((W t).1 : ℕ)) ++ List.ofFn fun t => ((W t).2 : ℕ))) 0 =
      ψ ((Equiv.cast (congrArg β (towerWordSum_two_eq (Xs := Xs) (gens := gens) (o := o) L idxL
        (iA := iA)))).symm
        ((eβ _ _).symm (J.symm fun t => (W t).1, J.symm fun t => (W t).2))) () :=
  matE_towerWordNum_two L idxL eβ e0 e1 J hJ c ψ W

end Square

section Cast

variable {U : FrameCat.Input}

/-- **A column of an object of the frame category carried to an equal object**, by the permutation matrix of the
cast of its coordinates. -/
def castCol {Y Y' : FrameCat U} (h : Y = Y') (ψ : Word.Mat U.alph.dim .empty (FrameCat.word Y)) :
    Word.Mat U.alph.dim .empty (FrameCat.word Y') :=
  ofEquiv (Equiv.cast (congrArg (fun Y : FrameCat U => Word.Index U.alph.dim (FrameCat.word Y)) h)) * ψ

/-- A generated column carried to an equal object is generated. -/
theorem castCol_mem {Y Y' : FrameCat U} (h : Y = Y') {ψ : Word.Mat U.alph.dim .empty (FrameCat.word Y)}
    (hψ : ψ ∈ FrameCat.genCols Y) : castCol h ψ ∈ FrameCat.genCols Y' := by
  subst h
  rw [castCol, show Equiv.cast (congrArg (fun Y : FrameCat U => Word.Index U.alph.dim (FrameCat.word Y))
    (rfl : Y = Y)) = Equiv.refl _ from rfl, ofEquiv_refl, Matrix.one_mul]
  exact hψ

/-- The entries of a carried column: the entries of the column at the cast coordinates. -/
theorem castCol_apply {Y Y' : FrameCat U} (h : Y = Y') (ψ : Word.Mat U.alph.dim .empty (FrameCat.word Y))
    (p : Word.Index U.alph.dim (FrameCat.word Y')) :
    castCol h ψ p () =
      ψ ((Equiv.cast (congrArg (fun Y : FrameCat U => Word.Index U.alph.dim (FrameCat.word Y)) h)).symm p) () := by
  rw [castCol, ofEquiv_mul]
  rfl

end Cast

section TowerWord

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

/-- The square of the summand under `L` at the frame. -/
local notation "twoEq" => towerWordSum_two_eq (C := FrameCat _) (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA)

/-- **The read at the replica tuples of the flat matrix of a column of `A A`** at the frame
(Section 43, the read-back): for
a numbering of the coordinates of the letter by the flat numbers of tuples of `d` digits, the flat matrix of a column
of `L L`, read at a tuple of pairs of digits, is the entry of the column, carried to the square of the summand, at the
coordinates of the two tuples. -/
theorem frame_posRead_two {qA d k : ℕ} [NeZero k]
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (J : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ (Fin d → Fin k))
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (cA : ℕ)
    (ψ : Word.Mat U.alph.dim .empty (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 2)))
    (W : Fin d → Fin k × Fin k) :
    posReadAt (posRep d k) (matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
        L idxL (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 2).trans (finCongr (repSz_two qA cA)))
        finOneEquiv.symm ψ) W =
      castCol twoEq ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) () := by
  rw [posReadAt_apply, castCol_apply]
  simp only [posRep]
  rw [idx_two]
  exact matE_towerWordNum_two_cast (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
    (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 J hJ cA ψ W

/-- **A flat matrix of a generated column of `L L` lies in the span of the mixed replica readings of a family of
tables** (Section 43) when the cast of every generated column of `L L`, read at the class tuples, lies in the span of
the mixed replicas of the field representatives of the family (`frame_posRead_two`,
`mem_span_mixedReads_of_posRead`). -/
theorem frame_read_mem_mixedReads {qA d k Nr : ℕ} [NeZero k] (hd : 0 < d) {lam : Fin d → ℕ}
    {Sn : Set (Fin k × Fin k → ℂ)}
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (J : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ (Fin d → Fin k))
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx k (List.ofFn fun t => (J x t : ℕ))) (cA : ℕ)
    (hst : ∀ ψ ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) 2),
      (fun W : Fin d → Fin k × Fin k => castCol twoEq ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) ()) ∈
        Submodule.span ℂ ((mixedReplica Nr lam ·) '' fieldReps Nr Sn))
    {x : FM} (hx : ∃ ψ ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) 2),
      x = matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
        (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 2).trans (finCongr (repSz_two qA cA))) finOneEquiv.symm ψ) :
    x ∈ Submodule.span ℂ (mixedReads Nr lam (posRep d k) Sn) := by
  obtain ⟨ψ, hψ, rfl⟩ := hx
  refine mem_span_mixedReads_of_posRead hd ?_
  have hfun : posReadAt (posRep d k) (matE ((towerWordNum (β := fun X : FrameCat U =>
      Word.Index U.F₁.dim (FrameCat.word X)) L idxL (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 2).trans
      (finCongr (repSz_two qA cA))) finOneEquiv.symm ψ) =
      fun W => castCol twoEq ψ (J.symm fun t => (W t).1, J.symm fun t => (W t).2) () :=
    funext fun W => frame_posRead_two L idxL e1 J hJ cA ψ W
  rw [hfun]
  exact hst ψ hψ

/-- **A flat matrix of a generated column of `L L` at the frame of the mixed replica lies in the native span**
(for Theorem 43.9): at the frame input of the mixed replica of a normal lift, with `A` the summand of `L`
and the coordinates of `A` numbered by the flat numbers of their class tuples, the read at the class tuples of a
generated column of `L L` is a state of the frame ambient (`frameState_word_mem_span_replica`). -/
theorem replica_read_memAt {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
    {Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀} {hlin : Dr.IsLinear} {r₀ : ℕ} {c₀ : ℂ}
    (hU : U = replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀) (P : Presentation q) (c : SheetCode)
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
  have hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀ c₀ := by
    subst hU
    rfl
  exact frame_read_mem_mixedReads L idxL (d := ordDegAt pf c) (Nat.succ_pos _) e1 J₁ hJ cA
    (fun ψ hψ => frameState_word_mem_span_replicaAt pf (Lf.replicaMat R) P c (Lf.replicaMat_core_diag R hdiag)
      (Lf.replicaMat_scale R scale) (R.frt frt) hr₀ hrh₀ hc₀ hW₀ hσ hroot e J hMr hπ₀ hπ₀s hπr hF hA J₁ hJ₁
      (castCol_mem twoEq hψ)) hx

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

/-- **The decoded values of a realized table at the frame of the mixed replica lie in the native span** (for
Theorem 43.9): when the realized table reads `A` by the code of the letter `L`, encodes it by the encoder of the frame
and decodes `A A` by the decoder of the frame, and every leaf of the literal table is the flat matrix of a generated
column of its word `A^n`, the decoded value of every reading from the word of a leaf to `A A` lies in the span of the
mixed replica readings of the field representatives of the native class tables (`replica_frame_decode_mem`). -/
theorem replica_hnatAt {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
    {Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀} {hlin : Dr.IsLinear} {r₀ : ℕ} {c₀ : ℂ}
    (hU : U = replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ c₀) (P : Presentation q) (c : SheetCode)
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
    exact replica_read_memAt pf L idxL hU P c hr₀ hrh₀ hc₀ hW₀ hσ hroot e J hMr hπ₀ hπ₀s hπr hA e1 J₁ hJ₁ hJ _
      (FrameCat.frame_decode Fo hl L idxL D w e1 ho hz (T.len b) hv hM')
  exact key _ _ _ _ hcode hdec hjA hlv

end Tower

end SymPlGH.Decision.Compile.Bal.OrdPal
