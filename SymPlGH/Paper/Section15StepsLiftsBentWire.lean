module

public import SymPlGH.Paper.Section15StepsLiftsRuleStrings
public import SymPlGH.Paper.Section15StepsReader
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Paper.Section13MagicUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.41 (Step 8): the wire `𝒯 ⊗ 𝒯̄` is a wire that the fine classes pass

The proof of Step 8 bends a realisable map `f` of a wire `𝒯` that the fine classes pass into the
vector `t_f = ∑ᵢ f tᵢ ⊗ t̄ᵢ` of `𝒯 ⊗ 𝒯̄` and applies Lemma 15.31 there (paragraph *A map between two
wires*). This file makes `𝒯 ⊗ 𝒯̄` a `FinePassedWire`.

* `FinePassedWire.pass_isPassage`, `mate_magic`: the passages of a fine wire and their mates are
  passages in the sense of Section 13 (magic arrays).
* `FinePassedWire.bent W`: the wire `𝒯 ⊗ 𝒯̄` on the word `x (x reversed)`, the fine classes passing
  `𝒯` and then `𝒯̄` (`successiveCarrierPassage (W.pass b) (W.mate b)`), with the mate of that passage
  as the passage through the dual wire.
* `objectPassPair_eq`: the passage `R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)` is the successive passage.
* `bent_stringPass`: a string passes `𝒯 ⊗ 𝒯̄` by `R_X`.
* `bentVec_mem`: the bent vector `t_E` of a realisable map `E` is realisable.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Fine MarkedRectangularOperator
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {T T' D U S : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype D]
  [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype S] [DecidableEq S]

/-- A passage matrix is determined by its entries. -/
theorem passage_ext {c c' : Matrix (T × D) (D × T) ℂ} (h : ∀ a b, passageBlock c a b = passageBlock c' a b) :
    c = c' := by
  ext ⟨y, a⟩ ⟨b, y'⟩
  exact congrFun (congrFun (h a b) y) y'

/-- **`R_X = (1 ⊗ c̄_X)(c_X ⊗ 1)` is the successive passage** through `𝒯₂` and then `𝒯̄₁`. -/
theorem objectPassPair_eq (c : Matrix (T × D) (D × T) ℂ) (cb : Matrix (T' × D) (D × T') ℂ) :
    objectPassPair c cb = successiveCarrierPassage c cb := by
  refine passage_ext fun a b => ?_
  rw [passageBlock_successiveCarrierPassage]
  ext ⟨t₁, t₂⟩ ⟨s₁, s₂⟩
  simp [objectPassPair, passageBlock, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- **Cables and successive passages interchange**: a pair of objects passing two wires one after the
other is the two objects each passing the pair of wires. -/
theorem cable_successive_interchange (c₁ : Matrix (T × U) (U × T) ℂ) (m₁ : Matrix (T' × U) (U × T') ℂ)
    (c₂ : Matrix (T × S) (S × T) ℂ) (m₂ : Matrix (T' × S) (S × T') ℂ) :
    successiveCablePassage (successiveCarrierPassage c₁ m₁) (successiveCarrierPassage c₂ m₂) =
      successiveCarrierPassage (successiveCablePassage c₁ c₂) (successiveCablePassage m₁ m₂) := by
  refine passage_ext fun ⟨u, s⟩ ⟨u', s'⟩ => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCarrierPassage,
    passageBlock_successiveCarrierPassage, passageBlock_successiveCarrierPassage, Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, ← Matrix.mul_kronecker_mul]

/-- The entries of the mate of a passage with Hermitian entries, in coordinates. -/
theorem mate_successive_eq {c : Matrix (T × D) (D × T) ℂ} (hc : CheckerboardBlockProjections c) :
    SymPlGH.Paper.StepsDualYB.mate (successiveCarrierPassage c (SymPlGH.Paper.StepsDualYB.mate c)) =
      (successiveCarrierPassage c (SymPlGH.Paper.StepsDualYB.mate c)).submatrix
        (Equiv.prodCongr (Equiv.prodComm T T) (Equiv.refl D))
        (Equiv.prodCongr (Equiv.refl D) (Equiv.prodComm T T)) := by
  have hm := SymPlGH.Paper.StepsDualYB.passageBlock_mate_of_hermitian c hc.hermitian
  ext ⟨⟨x, y⟩, a'⟩ ⟨a, ⟨x', y'⟩⟩
  have e1 := congrFun (congrFun (passageBlock_successiveCarrierPassage c
    (SymPlGH.Paper.StepsDualYB.mate c) a a') (x, y)) (x', y')
  have e2 := congrFun (congrFun (passageBlock_successiveCarrierPassage c
    (SymPlGH.Paper.StepsDualYB.mate c) a' a) (y, x)) (y', x')
  simp only [passageBlock, Matrix.of_apply] at e1 e2
  show star (successiveCarrierPassage c (SymPlGH.Paper.StepsDualYB.mate c) ((x, y), a) (a', (x', y'))) =
    successiveCarrierPassage c (SymPlGH.Paper.StepsDualYB.mate c) ((y, x), a') (a, (y', x'))
  rw [e1, e2]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun h _ => ?_
  have k1 := congrFun (congrFun (hm a h) y) y'
  have k2 := congrFun (congrFun (hm a' h) x) x'
  have k3 := congrFun (congrFun (hc.hermitian h a').eq x') x
  have k4 := congrFun (congrFun (hc.hermitian h a).eq y) y'
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply] at k1 k2 k3 k4
  rw [k1, k2, k3, k4, mul_comm]

end General

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T}
  {CR : MaskedHadamardClassNumbering Hc S} {CL : MaskedHadamardClassNumbering Hcᵀ T}
  {d : FineCodeData X CR CL}

/-- The reversed word of `x (x reversed)` is the word itself. -/
theorem bentWord_rev {n : ℕ} (x : Fin n → Bool) :
    Fin.append x (x ∘ Fin.rev) ∘ Fin.rev = Fin.append x (x ∘ Fin.rev) := by
  funext i
  rw [Function.comp_apply, Fin.append_rev]
  have e : (x ∘ Fin.rev) ∘ Fin.rev = x := by funext j; simp
  rw [e]
  rfl

/-- The reversed dual of the chart of `𝒯 ⊗ 𝒯̄` is the same chart with the two factors exchanged. -/
theorem bentChart_rev {n : ℕ} {Y : Type} (A : Matrix (Fin n → Fin q ⊕ Fin q) Y ℂ) :
    reverseDualProbeChart (orderedProductChart A (reverseDualProbeChart A)) =
      (orderedProductChart A (reverseDualProbeChart A)).submatrix id (Equiv.prodComm Y Y) := by
  have h := reverseDualProbeChart_orderedProductChart A (reverseDualProbeChart A)
  rw [reverseDualProbeChart_reverseDualProbeChart] at h
  rw [← h]
  ext pins ⟨y, y'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, id]
  congr 1

namespace FinePassedWire

theorem stringPass_nil_block {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (c : ∀ b : Bool, Matrix (Tw × fineWire d b) (fineWire d b × Tw) ℂ) (a a' : stringWire d []) :
    passageBlock (stringPass d c []) a a' = 1 := by
  ext t t'
  simp [stringPass, passageBlock, Matrix.one_apply]

end FinePassedWire

namespace FineSidesWire

variable {B : Bool → Prop} (W : FineSidesWire d B)

theorem mate_magic (b : Bool) (hb : B b) : CheckerboardBlockProjections (W.mate b) := by
  rw [W.dualPass_eq_mate b hb]
  exact SymPlGH.Paper.StepsDualYB.blocks_of_isPassage
    (SymPlGH.Paper.StepsDualYB.mate_isPassage (W.pass_isPassage b hb))

theorem matPass_magic (b : Bool) (hb : B b) : CheckerboardBlockProjections (W.matPass b) :=
  (W.pass_blocks b hb).successiveCarrier (W.mate_magic b hb)

theorem matPass_isPassage (b : Bool) (hb : B b) : SymPlGH.Paper.StepsDualYB.IsPassage (W.matPass b) :=
  (SymPlGH.Paper.MagicUnitary.passage_iff_magicEntries _).2
    ⟨(W.matPass_magic b hb).hermitian, (W.matPass_magic b hb).idempotent, (W.matPass_magic b hb).rowSum,
      (W.matPass_magic b hb).columnSum⟩

/-- **The wire `𝒯 ⊗ 𝒯̄` is a wire that the fine classes of the sides `B` pass** (Lemma 15.41, *A map between two
wires*): the fine classes pass `𝒯` and then `𝒯̄`, and the dual wire by the mate. -/
def bent : FineSidesWire d B where
  len := W.len + W.len
  word := Fin.append W.word (W.word ∘ Fin.rev)
  Tw := W.Tw × W.Tw
  chart := orderedProductChart W.chart (reverseDualProbeChart W.chart)
  iso := orderedProductChart_isometry _ _ W.iso (reverseDualProbeChart_isometry W.chart W.iso)
  wire := by
    have dualWire := X.palette.currentCodeMapBank_dualWire W.wire
    rw [neg_rev_zero] at dualWire
    have h := X.palette.currentCodeMapBank_parallel W.wire dualWire
    rw [one_kronecker_one, append_zero_zero] at h
    exact h
  pass b := W.matPass b
  pass_actual b hb := W.matPass_actual b hb
  pass_unitary b hb := W.matPass_unitary b hb
  pass_unit b hb t := W.matPass_unit b hb t
  pass_mul b hb := (W.matPass_isPassage b hb).2.2.1
  mate b := SymPlGH.Paper.StepsDualYB.mate (W.matPass b)
  mate_actual b hb := by
    have h := X.palette.currentCodeMapBank_recastCuts (W.matPass_actual b hb) rfl rfl rfl rfl rfl rfl
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm W.Tw W.Tw))
      (Equiv.prodCongr (Equiv.prodComm W.Tw W.Tw) (Equiv.refl _)) rfl rfl
    have hm : SymPlGH.Paper.StepsDualYB.mate (W.matPass b) =
        (W.matPass b).submatrix (Equiv.prodCongr (Equiv.prodComm W.Tw W.Tw) (Equiv.refl _))
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm W.Tw W.Tw)) := by
      unfold matPass
      rw [W.dualPass_eq_mate b hb]
      exact mate_successive_eq (W.pass_blocks b hb)
    rw [hm]
    convert h using 2 <;>
      first
      | rfl
      | (rw [bentWord_rev]; rfl)
      | (rw [bentChart_rev]; ext pins ⟨x, y⟩; rfl)
  mate_cup b hb x := by
    have h := cup_transparent_mate_right (W.matPass_magic b hb)
    funext ⟨w, a⟩
    have hc : ∀ b', ∑ s : (W.Tw × W.Tw) × (W.Tw × W.Tw),
        successiveCarrierPassage (W.matPass b) (SymPlGH.Paper.StepsDualYB.mate (W.matPass b)) (w, a) (b', s) *
          (if s.1 = s.2 then 1 else 0) = if a = b' then (if w.1 = w.2 then 1 else 0) else 0 := by
      intro b'
      have := congrFun (h a b') w
      simp only [Matrix.mulVec, dotProduct, passageBlock, Matrix.of_apply,
        SymPlGH.Paper.StepsDualYB.mateCup] at this
      rw [this]
      split_ifs <;> simp [SymPlGH.Paper.StepsDualYB.mateCup, *]
    show ∑ r, successiveCarrierPassage (W.matPass b) (SymPlGH.Paper.StepsDualYB.mate (W.matPass b)) (w, a) r *
        (x r.1 * (if r.2.1 = r.2.2 then 1 else 0)) = (if w.1 = w.2 then 1 else 0) * x a
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun b' _ => ?_).trans (show ∑ b', x b' * (if a = b' then
      (if w.1 = w.2 then (1 : ℂ) else 0) else 0) = _ from ?_)
    · rw [← hc b', Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs <;> simp

/-- **A string of letters of the sides `B` passes `𝒯 ⊗ 𝒯̄` by `R_X`**: its passage through the bent wire is the
successive passage through `𝒯` and then `𝒯̄`. -/
theorem bent_stringPass : (L : List FineLetter) → (∀ l ∈ L, B l.1) →
    stringPass d W.bent.pass L = successiveCarrierPassage (stringPass d W.pass L) (stringPass d W.mate L)
  | [], _ => by
      refine passage_ext (T := W.Tw × W.Tw) (D := stringWire d []) fun a a' => ?_
      have h1 := FinePassedWire.stringPass_nil_block (Tw := W.Tw × W.Tw) (fun b => W.matPass b) a a'
      have h2 := passageBlock_successiveCarrierPassage (stringPass d W.pass []) (stringPass d W.mate []) a a'
      rw [Fintype.sum_unique, FinePassedWire.stringPass_nil_block, FinePassedWire.stringPass_nil_block,
        one_kronecker_one] at h2
      exact h1.trans h2.symm
  | l :: L, hL => by
      have hl := hL l List.mem_cons_self
      show successiveCablePassage (letterPass d W.bent.pass l) (stringPass d W.bent.pass L) =
        successiveCarrierPassage (successiveCablePassage (letterPass d W.pass l) (stringPass d W.pass L))
          (successiveCablePassage (letterPass d W.mate l) (stringPass d W.mate L))
      rw [W.bent.letterPass_pass l hl, W.letterPass_pass l hl, W.letterPass_mate l hl,
        bent_stringPass L fun l' h' => hL l' (List.mem_cons_of_mem _ h')]
      exact cable_successive_interchange _ _ _ _

/-- **The bent vector `t_E` of a realisable map `E` is realisable** on `𝒯 ⊗ 𝒯̄`. -/
theorem bentVec_mem {E : Matrix W.Tw W.Tw ℂ} (hE0 : E ≠ 0)
    (real : E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart) :
    (Matrix.of fun t (_ : Unit) => bentVec E t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.bent.word 0 0 emptyPacketChart W.bent.chart := by
  have : Nonempty W.Tw := by
    by_contra hh
    rw [not_nonempty_iff] at hh
    exact hE0 (Matrix.ext fun a _ => (IsEmpty.false a).elim)
  have dualWire := X.palette.currentCodeMapBank_dualWire W.wire
  rw [neg_rev_zero] at dualWire
  have cup := X.palette.currentCodeMapBank_dualCup dualWire
  have e1 : (W.word ∘ Fin.rev) ∘ Fin.rev = W.word := by funext i; simp
  rw [e1, reverseDualProbeChart_reverseDualProbeChart, neg_rev_zero, append_zero_zero] at cup
  have par := X.palette.currentCodeMapBank_parallel real dualWire
  rw [append_zero_zero] at par
  have ser := X.palette.currentCodeMapBank_series
    (by convert orderedProductChart_isometry _ _ W.iso (reverseDualProbeChart_isometry W.chart W.iso)) cup par
  have hz : (Fin.elim0 : Fin 0 → X.palette.PortCurrent) = 0 := funext fun i => i.elim0
  rw [hz] at ser
  have heq : (Matrix.of fun t (_ : Unit) => bentVec E t) =
      (E ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) * coordinateCupColumn := by
    ext ⟨t₁, t₂⟩ u
    simp [bentVec, Matrix.mul_apply, coordinateCupColumn, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
  rw [heq]
  exact ser

end FineSidesWire

namespace FinePassedWire

variable (W : FinePassedWire d)

theorem mate_magic (b : Bool) : CheckerboardBlockProjections (W.mate b) :=
  FineSidesWire.mate_magic W.toSides b trivial

theorem matPass_magic (b : Bool) : CheckerboardBlockProjections (W.matPass b) :=
  FineSidesWire.matPass_magic W.toSides b trivial

theorem matPass_isPassage (b : Bool) : SymPlGH.Paper.StepsDualYB.IsPassage (W.matPass b) :=
  FineSidesWire.matPass_isPassage W.toSides b trivial

/-- **The wire `𝒯 ⊗ 𝒯̄` is a wire that the fine classes pass** (Lemma 15.41, *A map between two
wires*): the fine classes pass `𝒯` and then `𝒯̄`, and the dual wire by the mate. -/
def bent : FinePassedWire d where
  len := W.len + W.len
  word := Fin.append W.word (W.word ∘ Fin.rev)
  Tw := W.Tw × W.Tw
  chart := orderedProductChart W.chart (reverseDualProbeChart W.chart)
  iso := W.toSides.bent.iso
  wire := W.toSides.bent.wire
  pass b := W.matPass b
  pass_actual b := W.toSides.bent.pass_actual b trivial
  pass_unitary b := W.toSides.bent.pass_unitary b trivial
  pass_unit b := W.toSides.bent.pass_unit b trivial
  pass_mul b := W.toSides.bent.pass_mul b trivial
  mate b := SymPlGH.Paper.StepsDualYB.mate (W.matPass b)
  mate_actual b := W.toSides.bent.mate_actual b trivial
  mate_cup b := W.toSides.bent.mate_cup b trivial

/-- **A string passes `𝒯 ⊗ 𝒯̄` by `R_X`**: its passage through the bent wire is the successive passage
through `𝒯` and then `𝒯̄`. -/
theorem bent_stringPass (L : List FineLetter) :
    stringPass d W.bent.pass L = successiveCarrierPassage (stringPass d W.pass L) (stringPass d W.mate L) :=
  FineSidesWire.bent_stringPass W.toSides L fun _ _ => trivial

/-- **The bent vector `t_E` of a realisable map `E` is realisable** on `𝒯 ⊗ 𝒯̄`. -/
theorem bentVec_mem {E : Matrix W.Tw W.Tw ℂ} (hE0 : E ≠ 0)
    (real : E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart) :
    (Matrix.of fun t (_ : Unit) => bentVec E t) ∈
      X.palette.currentCodeMapBank Fin.elim0 W.bent.word 0 0 emptyPacketChart W.bent.chart :=
  FineSidesWire.bentVec_mem W.toSides hE0 real

end FinePassedWire

/-- **Lemma 15.41 (Step 8), the projection rule (150)**: let `𝒯` be a wire that the fine classes
pass, `X` the part of grade zero of a string of fine classes of one side, and `E ≠ 0` a realisable
idempotent on `𝒯`. Given Lemma 15.31 (`FineNeutral`) for the wire `𝒯 ⊗ 𝒯̄`, the passage of `X`
satisfies `c_X (1 ⊗ E) = (E ⊗ 1) c_X` on `P_X X ⊗ 𝒯`. -/
theorem fine_projection_rule (step6 : ∀ (W' : FinePassedWire d) (v : W'.Tw → ℂ), FineNeutral d W' v)
    (W : FinePassedWire d) (b : Bool) (L : List FineLetter) (hL : ∀ l ∈ L, l.1 = b)
    (Pz : GradeZeroString d L) {E : Matrix W.Tw W.Tw ℂ} (hE : E * E = E) (hE0 : E ≠ 0)
    (real : E ∈ X.palette.currentCodeMapBank W.word W.word 0 0 W.chart W.chart) :
    stringPass d W.pass L * ((1 : Matrix (stringWire d L) (stringWire d L) ℂ) ⊗ₖ E) *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) =
      (E ⊗ₖ (1 : Matrix (stringWire d L) (stringWire d L) ℂ)) * stringPass d W.pass L *
        (Pz.P ⊗ₖ (1 : Matrix W.Tw W.Tw ℂ)) := by
  have hv : bentVec E ≠ 0 := by
    intro h
    apply hE0
    ext i j
    exact congrFun h (i, j)
  have neutral := ((step6 W.bent (bentVec E)) (W.bentVec_mem hE0 real) hv).1 b L hL Pz
  rw [W.bent_stringPass L, ← objectPassPair_eq] at neutral
  exact string_projection_rule W L Pz hE hE0 neutral

end SymPlGH.Paper.Section15Steps
