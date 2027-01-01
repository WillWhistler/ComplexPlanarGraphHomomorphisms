module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBundles
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamilySum
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Two families of codes of Theorem 13.16 and Lemma 13.19 placed by ranges, as one family

Lemmas 15.8, 15.16 and 15.17 (a supported actual map is the
restriction of an actual map to the ranges of actual projections at its two ends), Lemma 13.28.

Two families of codes of Theorem 13.16 and Lemma 13.19 placed by ranges (`CodeRanges`), with the
passages of the codes of the first family
through the codes of the second as compressions of members between their ambient words, place the codes of both as
one family (`CodeRanges.sumOn`, at `FrobCodeFamily.sum`, for carriers of the sum that pass the codes of each family at
the letters of charge `±1` as those of that family): every code keeps its ambient word, chart and isometry; the
crossing of a code of the second family through a code of the first is the adjoint of the mixed passage, a member
since the palette is closed under adjoints. With the carriers `FrobCodeFamily.Carrier.sum` this is `CodeRanges.sum`:
the carriers of the charged letters of the sum pass the codes of each family as those of that family
(`chargedSel_sum_pass_inl`, `chargedSel_sum_pass_inr`). This is the placement by ranges of the sum of
`ChargedCodePlacement.sum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

section Sum

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily σ}
  {G : FrobCodeFamily τ} (M : FrobMixedCrossing F G) {V W : ℕ → F.Carrier (Fin q)} {V₂ W₂ : ℕ → G.Carrier (Fin q)}
  (bVon : ∀ m s t, ProbeHalfBraid (M.mix s t) ((V m).pass s) ((V₂ m).pass t))
  (bVno : ∀ m s t, ProbeHalfBraid (M.mix s t)ᴴ ((V₂ m).pass t) ((V m).pass s))
  (bWon : ∀ m s t, ProbeHalfBraid (M.mix s t) ((W m).pass s) ((W₂ m).pass t))
  (bWno : ∀ m s t, ProbeHalfBraid (M.mix s t)ᴴ ((W₂ m).pass t) ((W m).pass s))

/-- The carrier of a charged letter of the sum passes a code of the first family as the carrier of the first. -/
theorem chargedSel_sum_pass_inl (x : Fin (2 * period)) (s : σ) :
    (chargedSel period (fun m => FrobCodeFamily.Carrier.sum M (V m) (V₂ m) (bVon m) (bVno m))
      (fun m => FrobCodeFamily.Carrier.sum M (W m) (W₂ m) (bWon m) (bWno m)) x).pass (Sum.inl s) =
      (chargedSel period V W x).pass s := by
  unfold chargedSel
  split <;> rfl

/-- The carrier of a charged letter of the sum passes a code of the second family as the carrier of the second. -/
theorem chargedSel_sum_pass_inr (x : Fin (2 * period)) (t : τ) :
    (chargedSel period (fun m => FrobCodeFamily.Carrier.sum M (V m) (V₂ m) (bVon m) (bVno m))
      (fun m => FrobCodeFamily.Carrier.sum M (W m) (W₂ m) (bWon m) (bWno m)) x).pass (Sum.inr t) =
      (chargedSel period V₂ W₂ x).pass t := by
  unfold chargedSel
  split <;> rfl

variable (Co : CodeRanges D period F V W) (Cn : CodeRanges D period G V₂ W₂)

/-- The ambient coordinates of the codes of both families. -/
abbrev sumI : σ ⊕ τ → Type := Sum.elim Co.I Cn.I

/-- The index types of the joined family are finite. -/
instance sumI_fintype : ∀ x, Fintype (sumI Co Cn x)
  | .inl s => Co.fin s
  | .inr t => Cn.fin t

/-- The index types of the joined family have decidable equality. -/
instance sumI_decEq : ∀ x, DecidableEq (sumI Co Cn x)
  | .inl s => Co.dec s
  | .inr t => Cn.dec t

/-- The ambient words of the codes of both families. -/
abbrev sumAmb : σ ⊕ τ → Word (Letter (Lp)) := Sum.elim Co.amb Cn.amb

/-- The ambient charts of the codes of both families. -/
def sumAmbChart : ∀ x, Matrix (Fin (len (sumAmb Co Cn x)) → Fin q ⊕ Fin q) (sumI Co Cn x) ℂ
  | .inl s => Co.ambChart s
  | .inr t => Cn.ambChart t

/-- The isometries of the codes of both families into their ambient coordinates. -/
def sumEmb : ∀ x, Matrix (sumI Co Cn x) ((F.sum G M).code x).H ℂ
  | .inl s => Co.emb s
  | .inr t => Cn.emb t

/-- The units of the codes of both families at their ambient words. -/
def sumUnitW : ∀ x, Matrix (sumI Co Cn x) Unit ℂ
  | .inl s => Co.unitW s
  | .inr t => Cn.unitW t

/-- The products of the codes of both families at their ambient words. -/
def sumMulW : ∀ x, Matrix (sumI Co Cn x) (sumI Co Cn x × sumI Co Cn x) ℂ
  | .inl s => Co.mulW s
  | .inr t => Cn.mulW t

variable (mixW : ∀ s t, Matrix (Cn.I t × Co.I s) (Co.I s × Cn.I t) ℂ)

/-- The crossings of the codes of both families at their ambient words: the mixed members and their adjoints. -/
def sumCrossW : ∀ x y, Matrix (sumI Co Cn y × sumI Co Cn x) (sumI Co Cn x × sumI Co Cn y) ℂ
  | .inl s, .inl s' => Co.crossW s s'
  | .inl s, .inr t => mixW s t
  | .inr t, .inl s => (mixW s t)ᴴ
  | .inr t, .inr t' => Cn.crossW t t'

/-- The half-passages of the codes of both families through the letters of charge `±1` at their ambient words. -/
def sumPassW (a : Fin (Charged.dLetters period)) (ha : Charged.IsKeptD period a) :
    ∀ x, Matrix (Fin q × sumI Co Cn x) (sumI Co Cn x × Fin q) ℂ
  | .inl s => Co.passW a ha s
  | .inr t => Cn.passW a ha t

variable (mixMem : ∀ s t, mixW s t ∈ (Lp).currentCodeMapBank
    (Fin.append (shores (Co.amb s)) (shores (Cn.amb t))) (Fin.append (shores (Cn.amb t)) (shores (Co.amb s)))
    (Fin.append (currents (Co.amb s)) (currents (Cn.amb t))) (Fin.append (currents (Cn.amb t)) (currents (Co.amb s)))
    (orderedProductChart (Co.ambChart s) (Cn.ambChart t)) (orderedProductChart (Cn.ambChart t) (Co.ambChart s)))
  (mixEq : ∀ s t, (Cn.emb t ⊗ₖ Co.emb s)ᴴ * mixW s t * (Co.emb s ⊗ₖ Cn.emb t) = M.mix s t)
  (adj : (Lp).AdjointClosed)

/-- **Two families of codes placed by ranges, with the passages of the codes of the first through the codes of the
second as compressions of members, place their sum** (Lemmas 15.17 and 17.24), for carriers of the sum passing the
codes of each family at the letters of charge `±1` as those of that family: every code keeps its ambient word, chart
and isometry, and the crossing of a code of the second family through a code of the first is the adjoint of the mixed
passage. -/
def CodeRanges.sumOn (V' W' : ℕ → (F.sum G M).Carrier (Fin q))
    (hinl : ∀ a, Charged.IsKeptD period a → ∀ s,
      (chargedSel period V' W' (Charged.chargeOf period a)).pass (Sum.inl s) =
        (chargedSel period V W (Charged.chargeOf period a)).pass s)
    (hinr : ∀ a, Charged.IsKeptD period a → ∀ t,
      (chargedSel period V' W' (Charged.chargeOf period a)).pass (Sum.inr t) =
      (chargedSel period V₂ W₂ (Charged.chargeOf period a)).pass t) :
    CodeRanges D period (F.sum G M) V' W' where
  amb := sumAmb Co Cn
  I := sumI Co Cn
  ambChart := sumAmbChart Co Cn
  ambIso
    | .inl s => Co.ambIso s
    | .inr t => Cn.ambIso t
  ambTyped
    | .inl s => Co.ambTyped s
    | .inr t => Cn.ambTyped t
  ambAlgebraic
    | .inl s => Co.ambAlgebraic s
    | .inr t => Cn.ambAlgebraic t
  ambWire
    | .inl s => Co.ambWire s
    | .inr t => Cn.ambWire t
  emb := sumEmb M Co Cn
  embIso
    | .inl s => Co.embIso s
    | .inr t => Cn.embIso t
  embAlgebraic
    | .inl s => Co.embAlgebraic s
    | .inr t => Cn.embAlgebraic t
  proj
    | .inl s => Co.proj s
    | .inr t => Cn.proj t
  unitW := sumUnitW Co Cn
  unitMem
    | .inl s => Co.unitMem s
    | .inr t => Cn.unitMem t
  unitEq
    | .inl s => Co.unitEq s
    | .inr t => Cn.unitEq t
  mulW := sumMulW Co Cn
  mulMem
    | .inl s => Co.mulMem s
    | .inr t => Cn.mulMem t
  mulEq
    | .inl s => Co.mulEq s
    | .inr t => Cn.mulEq t
  crossW := sumCrossW Co Cn mixW
  crossMem
    | .inl s, .inl s' => Co.crossMem s s'
    | .inl s, .inr t => mixMem s t
    | .inr t, .inl s => adj (mixMem s t)
    | .inr t, .inr t' => Cn.crossMem t t'
  crossEq
    | .inl s, .inl s' => Co.crossEq s s'
    | .inl s, .inr t => mixEq s t
    | .inr t, .inl s => by
      have h := congrArg Matrix.conjTranspose (mixEq s t)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc] at h
      exact h
    | .inr t, .inr t' => Cn.crossEq t t'
  passW := sumPassW Co Cn
  passMem a ha
    | .inl s => Co.passMem a ha s
    | .inr t => Cn.passMem a ha t
  passEq a ha
    | .inl s => (Co.passEq a ha s).trans (hinl a ha s).symm
    | .inr t => (Cn.passEq a ha t).trans (hinr a ha t).symm

/-- **Two families of codes placed by ranges place their sum** with the carriers `FrobCodeFamily.Carrier.sum`
Lemmas 15.17 and 17.24. -/
def CodeRanges.sum : CodeRanges D period (F.sum G M)
    (fun m => FrobCodeFamily.Carrier.sum M (V m) (V₂ m) (bVon m) (bVno m))
    (fun m => FrobCodeFamily.Carrier.sum M (W m) (W₂ m) (bWon m) (bWno m)) :=
  CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj _ _
    (fun _ _ s => chargedSel_sum_pass_inl M bVon bVno bWon bWno _ s)
    (fun _ _ t => chargedSel_sum_pass_inr M bVon bVno bWon bWno _ t)

/-- **The identities of the ranges of the codes of the sum are members** when those of both families are. -/
theorem CodeRanges.sumOn_full (V' W' : ℕ → (F.sum G M).Carrier (Fin q)) (hinl hinr)
    (fullo : ∀ s, Co.emb s * (Co.emb s)ᴴ ∈ (Lp).currentCodeMapBank (shores (Co.amb s)) (shores (Co.amb s))
      (currents (Co.amb s)) (currents (Co.amb s)) (Co.ambChart s) (Co.ambChart s))
    (fulln : ∀ t, Cn.emb t * (Cn.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cn.amb t)) (shores (Cn.amb t))
      (currents (Cn.amb t)) (currents (Cn.amb t)) (Cn.ambChart t) (Cn.ambChart t)) :
    ∀ x, (CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).emb x *
        ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).emb x)ᴴ ∈ (Lp).currentCodeMapBank
      (shores ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).amb x))
      (shores ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).amb x))
      (currents ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).amb x))
      (currents ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).amb x))
      ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).ambChart x)
      ((CodeRanges.sumOn M Co Cn mixW mixMem mixEq adj V' W' hinl hinr).ambChart x)
  | .inl s => fullo s
  | .inr t => fulln t

end Sum

end SymPlGH.Evaluation.Odd.Record
